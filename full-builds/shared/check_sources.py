"""Проверка архива доказательства H2 по SHA-256 и сборка в закреплённом окружении Lean."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from graphlib import TopologicalSorter
import gzip
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE=Path(__file__).resolve().parent


def read(p):return json.loads(p.read_bytes())


def digest(p):
    with p.open("rb") as stream:return file_digest(stream,"sha256").hexdigest()


def write(p,value):
    tmp=p.with_suffix(".pending");tmp.write_text(json.dumps(value,ensure_ascii=False,indent=2)+"\n");tmp.replace(p)


def validate():
    package=read(BASE/"package.json");path=BASE/"modules.json.gz"
    if digest(path)!=package["manifest_sha256"]:raise ValueError("Контрольная сумма манифеста расходится")
    modules=json.loads(gzip.decompress(path.read_bytes()));sources=BASE/"src"
    if len(modules)!=package["source_modules"]:raise ValueError("Число модулей расходится")
    for name,entry in modules.items():
        rel=Path(entry["file"]);f=sources/rel
        if rel.is_absolute() or ".." in rel.parts or f.is_symlink() or digest(f)!=entry["sha256"]:
            raise ValueError("Неверный исходник "+name)
    if {f.relative_to(sources) for f in sources.rglob("*.lean")}!={Path(v["file"]) for v in modules.values()}:
        raise ValueError("Каталог источников отличается от манифеста")
    queue=[package["audit_module"]];seen=set()
    while queue:
        n=queue.pop()
        if n in seen:continue
        seen.add(n);queue.extend(modules[n]["local_imports"])
    if seen!=set(modules):raise ValueError("Нарушено покрытие графа импортов")
    if digest(BASE/"tools/lean.sh")!=package["wrapper_sha256"]:raise ValueError("Изменился штатный lean.sh")
    return package,modules


def shortcut(src,dst):
    if dst.is_symlink():
        if dst.resolve()!=src.resolve():raise ValueError("Другая внешняя библиотека "+str(dst))
    else:dst.symlink_to(src,target_is_directory=src.is_dir())


def build(args,package,modules):
    ws=args.workspace.resolve();fc=ws/"work/formal-conjectures";sdk=ws/"work/elan"
    for path,commit in [(fc,package["formal_conjectures"]), (fc/".lake/packages/mathlib",package["mathlib"])]:
        if subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()!=commit:
            raise ValueError("Отличается закрепление "+str(path))
    if digest(fc/"lake-manifest.json")!=package["lake_manifest_sha256"]:raise ValueError("Изменился список зависимостей")
    if digest(fc/"FormalConjectures/ErdosProblems/1052.lean")!=package["formal_source_sha256"]:
        raise ValueError("Изменилась постановка исходной задачи")
    area=args.build.resolve()/package["manifest_sha256"][:20];area.mkdir(parents=True,exist_ok=True)
    with (area/"build.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        work=area/"work";project=work/"formal-conjectures";stock=work/"1052";lib=project/".lake/build/lib/lean"
        obj=area/"objects";receipts=area/"receipts";logs=area/"logs";scratch=area/"pending"
        for p in (lib,stock,receipts,logs,scratch,obj/"OMAReductions"):p.mkdir(exist_ok=True,parents=True)
        for n in ("lakefile.toml","lake-manifest.json","lean-toolchain"):
            if digest(BASE/"environment"/n)!=package["environment"][n]:raise ValueError("Изменён "+n)
            (project/n).write_bytes((BASE/"environment"/n).read_bytes())
        wrapper=stock/"lean.sh";wrapper.write_bytes((BASE/"tools/lean.sh").read_bytes())
        shortcut(sdk,work/"elan");shortcut(fc/".lake/packages",project/".lake/packages")
        for p in (fc/".lake/build/lib/lean").iterdir():
            if not p.name.startswith("OMAReductions"):shortcut(p,lib/p.name)
        shortcut(obj/"OMAReductions",lib/"OMAReductions")
        env={**os.environ,"LEAN_PATH":str(obj),"LEAN_NUM_THREADS":"1"}
        banner=subprocess.check_output(["sh",str(wrapper),str(BASE/"src"/modules[package["audit_module"]]["file"]),"--version"],env=env,text=True)
        if "version 4.33.1," not in banner or package["lean_commit"] not in banner:raise ValueError("Другая версия Lean")
        finished={}

        def compile_one(name,direct):
            rec=modules[name];rel=Path(rec["file"]);source=BASE/"src"/rel
            dest=obj/rel.with_suffix(".olean");dest.parent.mkdir(exist_ok=True,parents=True)
            marker=receipts/(name+".json");log=logs/(name+".log")
            if marker.is_file():
                prior=read(marker)
                if prior["source"]==rec["sha256"] and prior["direct"]==direct and dest.is_file() and digest(dest)==prior["object"]:
                    if log.is_file() and digest(log)==prior["log"]:return prior["object"]
            cmd=["sh",str(wrapper),str(source),"-j1","-R",str(BASE/"src")]
            if args.memory_mb:cmd+=["-M",str(args.memory_mb)]
            for dep in rec["local_imports"]:
                if dep not in direct:raise ValueError(f"Не проверен импорт {dep} для {name}")
            options=rec.get("options")
            if options is not None:
                setup=receipts/(name+".setup.json")
                write(setup,dict(name=name,package="formal_conjectures",options=options,plugins=[],dynlibs=[],isModule=False,importArts={}))
                cmd+=["--setup",str(setup)]
            selected=subprocess.check_output([*cmd,"--deps"],env=env,text=True).splitlines()
            actual={Path(s).resolve() for s in selected}
            for dep in rec["local_imports"]:
                path=(obj/Path(modules[dep]["file"]).with_suffix(".olean")).resolve()
                if path not in actual:raise ValueError(f"Компилятор выбрал другой объект {dep} для {name}")
            with tempfile.TemporaryDirectory(dir=scratch) as tmp:
                candidate=Path(tmp)/dest.name
                with log.open("wb") as stream:
                    proc=subprocess.run([*cmd,"-o",str(candidate)],env=env,stdout=stream,stderr=subprocess.STDOUT)
                if proc.returncode:raise RuntimeError(f"Сборка {name} завершилась с кодом {proc.returncode}. Журнал {log}")
                content=log.read_text(errors="replace")
                if "declaration uses 'sorry'" in content:raise RuntimeError(f"Lean обнаружил sorry в {name}")
                for suffix in (".olean.server",".olean.private",".ir",".ir.sig",".olean"):
                    part=candidate.with_suffix(suffix)
                    if part.exists():part.replace(dest.with_suffix(suffix))
            sha=digest(dest);write(marker,dict(source=rec["sha256"],direct=direct,object=sha,log=digest(log)))
            return sha

        graph=TopologicalSorter({n:row["local_imports"] for n,row in modules.items()});graph.prepare()
        pending=[];running={}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while graph.is_active():
                pending.extend(reversed(graph.get_ready()))
                while pending and len(running)<args.jobs:
                    name=pending.pop()
                    direct={d:finished[d] for d in modules[name]["local_imports"]}
                    running[pool.submit(compile_one,name,direct)]=name
                complete,_=wait(running,return_when=FIRST_COMPLETED)
                for future in complete:
                    name=running.pop(future);finished[name]=future.result();graph.done(name)
                    if len(finished)%500==0:print(len(finished),"/",len(modules),flush=True)
        audit=(logs/(package["audit_module"]+".log")).read_text()
        found={n:sorted(x.strip() for x in group.split(",") if x.strip())
               for n,group in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",audit,re.M)}
        found.update({n:[] for n in re.findall(r"^'([^']+)' does not depend on any axioms$",audit,re.M)})
        if found!=package["axioms"]:raise ValueError("Расходится аудит: "+str(found))
        write(area/"verified.json",dict(module=package["root"],audit=package["audit_module"],axioms=found,
                                      modules=len(finished),lean=banner.strip(),manifest=package["manifest_sha256"]))
        print(audit.strip())
        print(area/"verified.json")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("--workspace",type=Path)
    parser.add_argument("--build",type=Path,default=BASE/"build");parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--memory-mb",type=int);parser.add_argument("--check-sources",action="store_true")
    args=parser.parse_args()
    if args.jobs<1 or args.memory_mb is not None and args.memory_mb<1:parser.error("Ожидаются положительные лимиты")
    pack,mods=validate();print("Приняты хеши",len(mods),"исходников",flush=True)
    if not args.check_sources:
        if not args.workspace:parser.error("Для полной сборки укажите --workspace с закреплённой средой")
        build(args,pack,mods)
