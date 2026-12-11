"""Repeat the archived H2 full-build workflow in fresh, local run directories."""

import argparse
import hashlib
import json
import os
import re
import statistics
import subprocess
import sys
import time
from datetime import datetime
from pathlib import Path

from prepare_cases import load_driver, sha


CASES = ("primary", "heldout")
LAYOUT = {"A": "ordinary", "B": "packed"}
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
PROTOCOL_SHA = "a7cb7d1712ca2312603c9f72799dc59b2189914207737f65921ac77285784d32"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def now():
    return datetime.now().astimezone().isoformat(timespec="seconds")


def read(path):
    return json.loads(path.read_bytes())


def save(path, data):
    temp = path.with_suffix(".pending")
    temp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    temp.replace(path)


def snapshot():
    power = subprocess.check_output(["pmset", "-g"], text=True)
    counters = subprocess.check_output(["vm_stat"], text=True)
    mode = re.search(r"^\s*powermode\s+(\d+)", power, re.M)
    if not mode:
        raise RuntimeError("The active macOS power mode could not be read.")
    relevant = {k: int(v) for k, v in re.findall(r"^(Pageouts|Swapouts):\s+(\d+)", counters, re.M)}
    return dict(time=now(), power_mode=int(mode[1]), load1=os.getloadavg()[0], **relevant)


def rss_sample(root):
    table = subprocess.check_output(["ps", "-axo", "pid=,ppid=,rss=,comm="], text=True)
    rows = []
    for line in table.splitlines():
        fields = line.strip().split(None, 3)
        if len(fields) == 4:
            rows.append((int(fields[0]), int(fields[1]), int(fields[2]), Path(fields[3]).name))
    family = {root}
    while True:
        more = {pid for pid, ppid, _, _ in rows if ppid in family} - family
        if not more:
            break
        family.update(more)
    rss = sum(kib for pid, _, kib, _ in rows if pid in family) * 1024
    outside = sum(1 for pid, _, _, name in rows if pid not in family and name == "lean")
    return rss, outside


def case_order(number):
    return ("primary", "heldout") if number in (1, 4, 5) else ("heldout", "primary")


def layout_order(number, case):
    return "ABBA" if (number % 2 == 1) == (case == "primary") else "BAAB"


def metadata(project):
    binary = project / "work/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
    version = subprocess.check_output([str(binary), "--version"], text=True).strip()
    mathlib = subprocess.check_output(["git", "-C", str(project/"work/formal-conjectures/.lake/packages/mathlib"),
                                       "rev-parse", "HEAD"], text=True).strip()
    assert LEAN in version and MATHLIB == mathlib
    sources = {"driver":project/"work/openresearch-handoff/packing-budget-dec02/compare.py",
               "compiler_driver":project/"work/openresearch-handoff/sharp-285-367-rollout/execute_rollout.py",
               "lean_wrapper":project/"work/1052/lean.sh"}
    return dict(lean=version, mathlib=mathlib, source_hashes={k:sha(p) for k,p in sources.items()})


def imports(result, output_dir=None):
    external = {}
    modules = set(result["checks"])
    for check in result["checks"].values():
        for path, digest in check["inputs"]["imports"].items():
            path = Path(path)
            if path.stem in modules:
                if output_dir is not None:
                    assert path.parent.resolve() == output_dir.resolve(), path
            else:
                assert external.setdefault(path.name, digest) == digest
    return external


def build(args):
    root = args.study / "cases" / args.case
    manifest = read(root / "manifest.json")
    driver = load_driver(args.project)
    ref = driver.HERE / "runs" / ("A1" if args.layout == "A" else "B1") / "result.json"
    historical = imports(read(ref))
    driver.HERE, driver.TAG = root, manifest["tag"]
    variant = LAYOUT[args.layout]
    wanted = manifest["layouts"][variant]
    assert all(sha(root / variant / name) == digest for name,digest in wanted["sources"].items())
    target = root / "runs" / args.label
    assert not target.exists(), "A full build needs a fresh output directory."
    driver.run(variant, args.label)
    result = read(target / "result.json")
    assert result["exit"] == 0 and result["numeric_modules"] == wanted["numeric_modules"]
    assert set(result["checks"]) == set(wanted["timed_modules"])
    assert result["source_sha256"] == {Path(k).name:v for k,v in wanted["sources"].items()}
    axioms = result["checks"]["Audit"+driver.TAG]["axioms"]
    assert axioms == {driver.TAG+suffix:AXIOMS for suffix in (".invalid",".original")}
    external = imports(result, target/"olean")
    if args.case == "primary":
        assert historical == external, "The selected primary dependencies differ from the archive."
    result_data = {
        "label":args.label, "case":args.case, "layout":args.layout, "seconds":result["elapsed"],
        "all_modules":result["all_modules"], "numeric_modules":result["numeric_modules"],
        "peak_process_rss_bytes":result["peak_rss"], "source_bytes":result["source_bytes"],
        "compile_driver_seconds":sum(r["elapsed"] for r in result["checks"].values()),
        "modules":{name:{"seconds":r["elapsed"], "peak_rss_bytes":r["peak_rss"], "source_sha256":r["inputs"]["source"]}
                   for name,r in result["checks"].items()},
        "axioms":axioms, "external_imports_sha256":external, "fixture_sha256":sha(root/"manifest.json"),
        "audit_sha256":manifest["coverage"]["audit_sha256"], "numeric_sha256":manifest["coverage"]["numeric_sha256"],
    }
    save(target / "measurement.json", result_data)


def child_command(args, action):
    return [sys.executable, "-B", str(Path(__file__).resolve()), action, str(args.project), str(args.study)]


def run_block(args, case, results):
    valid = results / f"session-{args.number:02d}-{case}.json"
    if valid.exists():
        existing = read(valid)
        assert existing["order"] == layout_order(args.number,case) and existing["valid"]
        return
    case_dir = args.study / "cases" / case
    prefix = f"s{args.number:02d}-{case}"
    attempt = 1
    while (results / f"{prefix}-attempt{attempt:02d}").exists():
        attempt += 1
    name = f"{prefix}-attempt{attempt:02d}"
    attempt_dir = results / name
    attempt_dir.mkdir()
    order = layout_order(args.number,case)
    rows = []
    header = dict(session=args.number, case=case, order=order, attempt=attempt, started=now(),
                  protocol_sha256=PROTOCOL_SHA, environment=metadata(args.project))
    try:
        for index,letter in enumerate(order,1):
            label = f"{name}-{index}{letter}"
            before = snapshot()
            print(now(), "START",label,flush=True)
            cmd = child_command(args, "build") + ["--case",case,"--layout",letter,"--label",label]
            with (attempt_dir/(label+".log")).open("w") as log:
                child = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
                peak = 0
                background = []
                while True:
                    rss,count = rss_sample(child.pid)
                    peak=max(peak,rss)
                    background.append(count)
                    try:
                        rc = child.wait(timeout=2)
                        break
                    except subprocess.TimeoutExpired:
                        pass
            if rc:
                raise RuntimeError(f"Failed build {label} (exit {rc}). See its attempt log.")
            after = snapshot()
            row = read(case_dir/"runs"/label/"measurement.json")
            row.update(before=before, after=after, sample_count=len(background), sampled_tree_peak_rss_bytes=peak,
                       background_lean_range=[min(background),max(background)],
                       background_lean_median=statistics.median(background))
            rows.append(row)
            save(attempt_dir / (label+".json"),row)
            if before["power_mode"] != 2 or after["power_mode"] != 2:
                raise RuntimeError("Power-mode criterion failed.")
            print(now(),"PASS",label,f"{row['seconds']:.3f} s",flush=True)
        assert len({json.dumps(x["external_imports_sha256"],sort_keys=True) for x in rows})==1
        assert len({x["numeric_sha256"] for x in rows})==len({x["audit_sha256"] for x in rows})==1
        save(valid,dict(header,valid=True,finished=now(),runs=rows))
    except Exception as exc:
        save(attempt_dir/"invalid.json",dict(header,valid=False,finished=now(),reason=str(exc),completed=len(rows)))
        raise


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("study","session","build"))
    cli.add_argument("project",type=Path)
    cli.add_argument("study",type=Path)
    cli.add_argument("--number",type=int)
    cli.add_argument("--case",choices=CASES)
    cli.add_argument("--layout",choices=LAYOUT)
    cli.add_argument("--label")
    args=cli.parse_args()
    args.project,args.study=args.project.resolve(),args.study.resolve()
    assert sha(args.study/"protocol.md")==PROTOCOL_SHA
    if args.action=="build":
        build(args)
        return
    results=args.study/"blocks"
    results.mkdir(exist_ok=True)
    if args.action=="session":
        for case in case_order(args.number):
            run_block(args,case,results)
        return
    for number in range(1,7):
        if all((results/f"session-{number:02d}-{case}.json").exists() for case in CASES):
            continue
        if number>1:
            time.sleep(60)
        subprocess.run(child_command(args,"session")+["--number",str(number)],check=True)


if __name__=="__main__":
    main()
