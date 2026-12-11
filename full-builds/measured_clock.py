"""Measured macOS code extracted from the archived H2 benchmark. See clock-provenance.json."""
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path
from types import SimpleNamespace

AXES = STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def read(path):
    return json.loads(path.read_bytes())



def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def store(path,value):
    path.parent.mkdir(exist_ok=True,parents=True)
    if not isinstance(value,bytes):
        value=(json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode()
    if path.exists():
        assert path.read_bytes()==value,path
        return
    temp=path.with_name(path.name+f".{os.getpid()}.pending")
    temp.write_bytes(value)
    temp.replace(path)


def axiom_names(group):
    return {name.strip() for name in group.strip("[]").split(",") if name.strip()}


check_mixed = SimpleNamespace(axiom_names=axiom_names)


def check_axioms(text, source, allowed):
    expected = set(re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M))
    reported = {
        term: sorted(check_mixed.axiom_names(group))
        for term, group in re.findall(r"^'([^']+)' depends on axioms:\s*(\[[^\]]*\])$", text, re.M)
    }
    reported.update({term: [] for term in
                     re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M)})
    assert set(reported) == expected, (source, reported.keys(), expected)
    assert all(set(names) <= allowed for names in reported.values()), (source, reported)
    assert "declaration uses 'sorry'" not in text, source
    return reported


def compile_module(path,output,logs,env,expected=()):
    name=path.stem
    receipt=logs/(name+".json")
    cmd=["sh",str(MATH/"lean.sh"),str(path),"-j1","-R",str(path.parent)]
    deps=subprocess.check_output([*cmd,"--deps"],env=env,text=True).splitlines()
    inputs=dict(source=sha(path),imports={f:sha(Path(f)) for f in deps})
    obj=output/(name+".olean")
    log=logs/(name+".log")
    if receipt.is_file():
        old=read(receipt)
        assert old["inputs"]==inputs and sha(obj)==old["object"] and sha(log)==old["log"]
        return old
    temp=obj.with_suffix(".pending.olean")
    st=time.monotonic()
    with log.open("w") as out:
        p=subprocess.run(["/usr/bin/time","-lp","-o",str(logs/(name+".time")),*cmd,"-o",str(temp)],
                         env=env,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{name}, Lean {p.returncode}: {log}\n"+log.read_text()[-700:])
    text=log.read_text()
    axes={n:set(s.split(", ")) for n,s in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)}
    axes.update({n:set() for n in re.findall(r"'([^']+)' does not depend on any axioms",text)})
    assert all(v<=AXES for v in axes.values()) and all(axes[n]==AXES for n in expected),axes
    temp.replace(obj)
    peak=int(re.search(r"^\s*(\d+)\s+maximum resident set size",(logs/(name+".time")).read_text(),re.M)[1])
    result=dict(inputs=inputs,object=sha(obj),log=sha(log),elapsed=time.monotonic()-st,peak_rss=peak,
                axioms={n:sorted(v) for n,v in axes.items()})
    store(receipt,result)
    return result


def measure(modules, lib, logs, env, tag, wrapper):
    global MATH, TAG
    MATH, TAG = wrapper.parent, tag
    started = time.monotonic()
    load = os.getloadavg()
    rows = {}
    for path in modules:
        expected = (TAG + ".invalid", TAG + ".original") if path.stem in (TAG, "Audit" + TAG) else ()
        rec = compile_module(path, lib, logs, env, expected)
        assert rec["axioms"] == check_axioms((logs / (path.stem + ".log")).read_text(), path, STANDARD_AXIOMS)
        rows[path.stem] = rec
    return time.monotonic()-started, rows
