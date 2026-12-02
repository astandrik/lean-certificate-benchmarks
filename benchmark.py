"""Rebuild two layouts of the same Erdős 1052 numerical certificate (Linux/macOS)."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
ARCHIVE_HASH = "4fae2ebfdcff694625a8580c0b2cceb35979905ccc30902eaf4b77f88615e206"
PROOFS_HASH = "6228c8f4c9d31804967a6fdefd258a2143c6636cb1139e726f43aa9f14796794"
IMPORT = re.compile(r"^import (\w+)$", re.MULTILINE)
PROOF = re.compile(r"^theorem e\d+ : [^\n]+\n  [^\n]+$", re.MULTILINE)
AUDIT = "'checkedNumericalRoot' depends on axioms: [propext, Quot.sound]"


def prepare(directory):
    archive = HERE / "certificate-sources.zip"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_HASH:
        raise ValueError("Unexpected certificate archive")
    with ZipFile(archive) as sources:
        sources.extractall(directory)
    for layout, count in (("ordinary", 8), ("packed", 2)):
        root = directory / layout
        files = sorted(root.glob("*Eval*.lean"))
        blocks = [block for path in files for block in PROOF.findall(path.read_text())]
        digest = hashlib.sha256("\n".join(blocks).encode()).hexdigest()
        if (len(files), len(blocks), digest) != (count, 68, PROOFS_HASH):
            raise ValueError(f"{layout}: numerical proofs differ from the original 68")
        shutil.copyfile(HERE / "CertificateAudit.lean", root / "CertificateAudit.lean")


def measured_command(command, env):
    """Wait for this invocation and collect its own peak RSS in bytes."""
    started = time.monotonic()
    with tempfile.TemporaryFile() as output:
        with subprocess.Popen(command, env=env, stdout=output, stderr=subprocess.STDOUT) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        log = output.read().decode()
    if proc.returncode:
        raise RuntimeError(f"{command}\n{log}")
    scale = 1 if sys.platform == "darwin" else 1024
    return log, {"seconds": time.monotonic() - started, "rss_bytes": usage.ru_maxrss * scale}


def build(sources, objects, shared, core, command):
    objects.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [objects, shared])))
    modules = {path.stem: path for path in sorted(sources.glob("*.lean"))}
    checked = {}
    audit = None
    started = time.monotonic()
    load = os.getloadavg()[0]

    def compile_module(name):
        nonlocal audit
        if name in checked:
            return
        path = modules[name]
        imports = set(IMPORT.findall(path.read_text())) | {"Init"}
        expected = set()
        for dep in sorted(imports):
            if dep in modules:
                compile_module(dep)
                base = objects
            elif dep in {"Init", "Std"}:
                base = core
            else:
                base = shared
            obj = base / (dep + ".olean")
            if not obj.is_file():
                raise ValueError(f"{name}: missing {obj}")
            expected.add(obj.resolve())
        flags = ["-j1", "-R", str(sources)]
        paths, deps_cost = measured_command(command(path, [*flags, "--deps"]), env)
        selected = {Path(p).resolve() for p in paths.splitlines() if p.strip()}
        if selected != expected:
            raise ValueError(f"{name}: unexpected imports {selected ^ expected}")
        log, cost = measured_command(command(path, [*flags, "-o", str(objects / (name + ".olean"))]), env)
        checked[name] = {"compile": cost, "deps": deps_cost}
        if name == "CertificateAudit":
            audit = log.strip()
            if audit != AUDIT:
                raise ValueError(f"Unexpected axiom audit: {audit}")

    for name in modules:
        compile_module(name)
    return {
        "seconds": time.monotonic() - started,
        "peak_command_rss_bytes": max(v["rss_bytes"] for row in checked.values() for v in row.values()),
        "load1_start_end": [load, os.getloadavg()[0]],
        "source_bytes": sum(path.stat().st_size for path in modules.values()),
        "modules": checked,
        "audit": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wrapper", type=Path, help="project's lean.sh (source argument first)")
    parser.add_argument("--output", type=Path, help="write the full measurements to a new JSON file")
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error("--output must be a new file")
    if args.wrapper:
        wrapper = str(args.wrapper.resolve(strict=True))
        def command(source, flags):
            return ["sh", wrapper, str(source), *flags]
    else:
        def command(source, flags):
            return ["lean", *flags, str(source)]
    source = HERE / "CertificateAudit.lean"
    version = subprocess.check_output(command(source, ["--version"]), text=True).strip()
    if "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError(f"Expected Lean 4.33.1, got {version}")
    prefix = subprocess.check_output(command(source, ["--print-prefix"]), text=True).strip()
    core = Path(prefix).resolve() / "lib/lean"
    result = {"lean": version, "platform": [sys.platform, platform.machine()], "tiles": 68,
              "proofs_sha256": PROOFS_HASH, "sources_sha256": ARCHIVE_HASH, "threads": 1}
    with tempfile.TemporaryDirectory(prefix="lean-packing-") as tmp:
        directory = Path(tmp).resolve()
        prepare(directory)
        shared = directory / "shared-objects"
        result["shared"] = build(directory / "common", shared, shared, core, command)
        print(f"Common dependencies: {result['shared']['seconds']:.2f} s", flush=True)
        result["runs"] = {}
        for label, layout in (("A1", "ordinary"), ("B1", "packed"), ("B2", "packed"), ("A2", "ordinary")):
            run = build(directory / layout, directory / label, shared, core, command)
            result["runs"][label] = run
            print(f"{label} {layout}: {run['seconds']:.2f} s, {run['peak_command_rss_bytes']} B peak",
                  flush=True)
    for label, layout in (("A", "ordinary"), ("B", "packed")):
        mean = statistics.mean(v["seconds"] for k, v in result["runs"].items() if k.startswith(label))
        print(f"{layout}: {mean:.2f} s mean")
    if args.output:
        with args.output.open("x") as out:
            json.dump(result, out, indent=2)
            out.write("\n")


if __name__ == "__main__":
    main()
