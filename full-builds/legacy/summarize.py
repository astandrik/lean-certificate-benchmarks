"""Recalculate the manuscript tables from the benchmark's JSON records."""

import argparse
import json
from pathlib import Path
from statistics import mean


ORDER = ("A1", "B1", "B2", "A2")
AUDIT = "'checkedNumericalRoot' depends on axioms: [propext, Quot.sound]"
PROOF_DIGEST = "6228c8f4c9d31804967a6fdefd258a2143c6636cb1139e726f43aa9f14796794"


def read_json(path):
    with path.open(encoding="utf-8") as source:
        return json.load(source)


def print_row(label, times):
    ordinary = mean(times[k] for k in ("A1", "A2"))
    packed = mean(times[k] for k in ("B1", "B2"))
    trials = " ".join(f"{times[k]:7.2f}" for k in ORDER)
    print(f"{label:29} {trials} {ordinary:8.2f} {packed:8.2f} {ordinary - packed:+8.2f}")


def portable_runs(path):
    data = read_json(path)
    if data["tiles"] != 68 or data["proofs_sha256"] != PROOF_DIGEST:
        raise ValueError(f"{path.name} uses a different set of proofs")
    runs = data["runs"]
    if set(runs) != set(ORDER) or any(row["audit"] != AUDIT for row in runs.values()):
        raise ValueError(f"{path.name} has an incomplete series or a different root audit")
    return runs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="pinned benchmark checkout")
    parser.add_argument("--replay", type=Path, default=Path(__file__).with_name("replay-2026-12-11.json"),
                        help="raw portable replay to use for the final row")
    args = parser.parse_args()
    original = read_json(args.repository / "original-measurements.json")
    print("Elapsed seconds. A = eight modules, B = two modules.")
    print(f"{'Build':29} {'A1':>7} {'B1':>7} {'B2':>7} {'A2':>7} {'mean A':>8} {'mean B':>8} {'A - B':>8}")
    full = {row["label"]: row["full_lean_seconds"] for row in original["module_packing"]["runs"]}
    print_row("Full project, archived", full)

    def show_portable(label, runs):
        print_row(label, {k: v["seconds"] for k, v in runs.items()})

    show_portable("Numerical root, initial", portable_runs(args.repository / "portable-measurements.json"))
    show_portable("Numerical root, public clone", portable_runs(args.repository / "public-clone-measurements.json"))
    replay = portable_runs(args.replay)
    show_portable("Numerical root, supplied run", replay)

    print("\nSupplied replay. Mean sum of per-module timers, seconds per run.")
    for layout in ("A", "B"):
        series = [replay[k]["modules"] for k in ORDER if k.startswith(layout)]
        for phase in ("deps", "compile"):
            total = mean(sum(m[phase]["seconds"] for m in modules.values()) for modules in series)
            print(f"{layout} {phase:7} {total:6.2f}")

    print("\nArchived pruning comparison, one run per variant.")
    for name in ("control", "strengthened"):
        row = original["stronger_pruning"][name]
        print(f"{name:12} {row['nodes']:5} nodes  {row['wall_including_deps']:.2f} s")
        for module, values in row["modules"].items():
            print(f"  {module:26} {values['elapsed']:6.2f} s")


if __name__ == "__main__":
    main()
