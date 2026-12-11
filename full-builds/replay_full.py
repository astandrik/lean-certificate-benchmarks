"""Rebuild one layout sequence from the supplied source fixtures and verified common build."""

import argparse
import gzip
import hashlib
import json
import os
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


HERE = Path(__file__).resolve().parent
VARIANTS = {"A": "ordinary", "B": "packed"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PROOF = re.compile(r"^theorem e\d+ : [^\n]+\n  [^\n]+$", re.MULTILINE)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def verified_fixture(case):
    root = HERE/"fixtures"/case
    data = read(root/"manifest.json")
    for variant, spec in data["layouts"].items():
        sources = {}
        for rel, digest in spec["sources"].items():
            path = root / variant / rel
            if sha(path) != digest:
                raise ValueError(f"{case}/{variant}/{rel}: source digest mismatch")
            sources[path.stem] = path
        blocks = []
        for name in spec["timed_modules"][:spec["numeric_modules"]]:
            blocks.extend(PROOF.findall(sources[name].read_text()))
        fingerprint = hashlib.sha256("\n".join(blocks).encode()).hexdigest()
        if len(blocks) != data["coverage"]["tiles"] or fingerprint != data["coverage"]["numeric_sha256"]:
            raise ValueError(f"{case}/{variant}: the numerical proofs differ")
        for name, key in ((data["tag"],"semantic_sha256"), ("Audit"+data["tag"],"audit_sha256")):
            if sha(sources[name]) != data["coverage"][key]:
                raise ValueError(f"{case}/{variant}: changed final proposition or audit")
        spec["paths"] = sources
    return data


def call(args, env):
    start = time.monotonic()
    with tempfile.TemporaryFile() as out:
        with subprocess.Popen(args, env=env, stdout=out, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        log = out.read().decode()
    if proc.returncode:
        raise RuntimeError(f"Lean exited with {proc.returncode}\n{log[-1800:]}")
    scale = 1 if os.uname().sysname == "Darwin" else 1024
    return log.strip(), {"seconds":time.monotonic()-start, "peak_process_rss_bytes":usage.ru_maxrss*scale}


def audit_log(path, log, final, tag):
    declarations = set(re.findall(r"^#print axioms (\S+)$", path.read_text(), re.M))
    found = {name: set(axes.split(", ")) for name,axes in
             re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]", log, re.M)}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms", log, re.M):
        found[name] = set()
    if "declaration uses 'sorry'" in log or set(found) != declarations or any(v-ALLOWED for v in found.values()):
        raise ValueError(f"Axiom check failed in {path.name}")
    if final and found != {tag+".original":ALLOWED,tag+".invalid":ALLOWED}:
        raise ValueError(f"The final audit did not confirm both expected declarations in {path.name}")
    return {k:sorted(v) for k,v in found.items()}


def one_build(layout, data, area, shared_modules, core, temp):
    spec = data["layouts"][VARIANTS[layout]]
    objects = Path(temp)/"objects"
    objects.mkdir()
    shared = area/"objects"
    env = dict(os.environ, LEAN_NUM_THREADS="1", LC_ALL="C", LEAN_PATH=os.pathsep.join(map(str,(objects,shared))))
    wrapper = area/"work/1052/lean.sh"
    if os.uname().sysname == "Darwin":
        from measured_clock import measure
        logs = Path(temp)/"logs"
        logs.mkdir()
        ordered = [spec["paths"][n] for n in spec["timed_modules"]]
        seconds, checks = measure(ordered, objects, logs, env, data["tag"], wrapper)
        for name, rec in checks.items():
            path = spec["paths"][name]
            imports = set(re.findall(r"^import (\S+)$",path.read_text(),re.M)) | {"Init"}
            expected = {}
            for dep in imports:
                if dep in checks:
                    obj = objects/(dep+".olean")
                    digest = checks[dep]["object"]
                elif dep in shared_modules:
                    obj = shared/Path(shared_modules[dep]["file"]).with_suffix(".olean")
                    digest = read(area/"receipts"/(dep+".json"))["object"]
                else:
                    obj = core/Path(*dep.split(".")).with_suffix(".olean")
                    digest = sha(obj)
                expected[obj.resolve()] = digest
            actual = {Path(p).resolve():v for p,v in rec["inputs"]["imports"].items()}
            if expected != actual:
                raise ValueError(f"{name}: mismatch in selected source package or import closure")
        final_report = checks["Audit"+data["tag"]]["axioms"]
        return {"layout":layout,"seconds":seconds,"numeric_modules":spec["numeric_modules"],"axioms":final_report,
                "numeric_sha256":data["coverage"]["numeric_sha256"],"audit_sha256":data["coverage"]["audit_sha256"],
                "clock":"archived macOS full-build loop",
                "modules":{n:{"compile_driver_seconds":rec["elapsed"],"peak_process_rss_bytes":rec["peak_rss"],
                              "object":rec["object"],"source":rec["inputs"]["source"]} for n,rec in checks.items()}}
    modules = {}
    final_report = None
    start = time.monotonic()
    for name in spec["timed_modules"]:
        source = spec["paths"][name]
        command = ["sh",str(wrapper),str(source),"-j1","-R",str(source.parent)]
        imports = set(re.findall(r"^import (\S+)$",source.read_text(),re.M)) | {"Init"}
        expected = {}
        for dep in imports:
            if dep in spec["paths"]:
                obj = objects/(dep+".olean")
                if dep not in modules or sha(obj) != modules[dep]["object"]:
                    raise ValueError(f"{name}: invalid fresh dependency {dep}")
            elif dep in shared_modules:
                obj = shared/Path(shared_modules[dep]["file"]).with_suffix(".olean")
                if sha(obj) != read(area/"receipts"/(dep+".json"))["object"]:
                    raise ValueError(f"{name}: common dependency {dep} has changed")
            else:
                obj = core/Path(*dep.split(".")).with_suffix(".olean")
            expected[dep] = obj.resolve()
        selected, deps_cost = call(command+["--deps"],env)
        if {Path(s).resolve() for s in selected.splitlines()} != set(expected.values()):
            raise ValueError(f"{name}: Lean selected an unexpected import path")
        dest = objects/(name+".olean")
        log, compile_cost = call(command+["-o",str(dest)],env)
        is_final = name == "Audit"+data["tag"]
        tested = audit_log(source,log,is_final,data["tag"])
        if is_final:
            final_report = tested
        modules[name] = {"object":sha(dest), "source":sha(source), "deps":deps_cost, "compile":compile_cost}
    if not final_report:
        raise ValueError("Missing final literal proposition and axiom audit")
    return {"layout":layout, "seconds":time.monotonic()-start, "clock":"POSIX source replay",
            "numeric_modules":spec["numeric_modules"],
            "modules":modules, "axioms":final_report, "numeric_sha256":data["coverage"]["numeric_sha256"],
            "audit_sha256":data["coverage"]["audit_sha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, help="directory supplied to shared/check_sources.py --build")
    parser.add_argument("--case",choices=("primary","heldout"))
    parser.add_argument("--order",choices=("A","B","AB","BA","ABBA","BAAB"),default="ABBA")
    parser.add_argument("--output",type=Path,help="new block JSON output file")
    parser.add_argument("--check-sources", action="store_true")
    args = parser.parse_args()
    if args.check_sources:
        for case in ("primary","heldout"):
            fixture = verified_fixture(case)
            print(case,fixture["coverage"]["tiles"],"identical numerical proofs and literal audit")
        return
    if not args.build or not args.case or not args.output or args.output.exists():
        parser.error("Supply --build, --case and a new --output path.")
    setup = HERE/"shared"
    pack = read(setup/"package.json")
    manifest = setup/"modules.json.gz"
    if sha(manifest) != pack["manifest_sha256"]:
        raise ValueError("Common-source manifest digest mismatch")
    shared_modules = json.loads(gzip.decompress(manifest.read_bytes()))
    area = args.build.resolve()/pack["manifest_sha256"][:20]
    verified = read(area/"verified.json")
    if verified["manifest"] != pack["manifest_sha256"] or verified["axioms"] != pack["axioms"]:
        raise ValueError("Prepare the common build with the bundled checker first")
    data = verified_fixture(args.case)
    sample = next(iter(data["layouts"]["ordinary"]["paths"].values()))
    wrapper = area/"work/1052/lean.sh"
    if sha(wrapper) != pack["wrapper_sha256"]:
        raise ValueError("The Lean wrapper differs from the frozen source")
    version = subprocess.check_output(["sh",str(wrapper),str(sample),"--version"],text=True).strip()
    if pack["lean_commit"] not in version:
        raise ValueError("Lean toolchain differs from the recorded version")
    prefix = subprocess.check_output(["sh",str(wrapper),str(sample),"--print-prefix"],text=True).strip()
    core = Path(prefix)/"lib/lean"
    rows = []
    for layout in args.order:
        with tempfile.TemporaryDirectory(prefix="layout-",dir=area) as temp:
            result = one_build(layout,data,area,shared_modules,core,temp)
        print(f"{layout}: {result['seconds']:.2f} s, checked both full declarations",flush=True)
        rows.append(result)
    if set(args.order) == {"A","B"}:
        a,b = [statistics.mean(r["seconds"] for r in rows if r["layout"] == x) for x in "AB"]
        print(f"Mean A {a:.2f} s, mean B {b:.2f} s, saving {100*(1-b/a):.2f}%")
    with args.output.open("x") as out:
        json.dump({"case":args.case,"order":args.order,"lean":version,
                   "shared_manifest_sha256":pack["manifest_sha256"],"runs":rows},out,indent=2)
        out.write("\n")


if __name__=="__main__":
    main()
