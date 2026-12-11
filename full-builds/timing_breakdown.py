"""Reproduce the post hoc accounting of time inside and outside the module timers."""

import argparse
import csv
import json
import math
from pathlib import Path
from statistics import mean

from analyze_full import calculate


HERE = Path(__file__).resolve().parent


def session_times(block):
    module_times = {"A": [], "B": []}
    remainders = {"A": [], "B": []}
    for run in block["runs"]:
        timers = [module["seconds"] for module in run["modules"].values()]
        total = run["seconds"]
        if not math.isfinite(total) or any(t < 0 or not math.isfinite(t) for t in timers):
            raise ValueError(f"{run['label']}: invalid duration")
        timed = math.fsum(timers)
        if not math.isclose(timed, run["compile_driver_seconds"], rel_tol=1e-12, abs_tol=1e-9):
            raise ValueError(f"{run['label']}: module timers disagree with the recorded sum")
        if timed > total:
            raise ValueError(f"{run['label']}: module timers exceed build time")
        layout = run["layout"]
        module_times[layout].append(timed)
        remainders[layout].append(total - timed)

    module_a, module_b = mean(module_times["A"]), mean(module_times["B"])
    remainder_a, remainder_b = mean(remainders["A"]), mean(remainders["B"])
    return {
        "case": block["case"],
        "session": block["session"],
        "order": block["order"],
        "module_A_s": module_a,
        "module_B_s": module_b,
        "outside_A_s": remainder_a,
        "outside_B_s": remainder_b,
        "module_A_minus_B_s": module_a - module_b,
        "outside_A_minus_B_s": remainder_a - remainder_b,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=HERE / "full-data",
                        help="directory containing the twelve full-build session records")
    parser.add_argument("--csv", type=Path, help="write the per-session component means and differences")
    args = parser.parse_args()
    verified = calculate(HERE, args.data)
    all_rows = []
    print("Post hoc timing breakdown in seconds. Positive A minus B favors layout B.")
    print("case        module A-B   outside A-B   positive outside A-B")
    for case, result in verified.items():
        rows = []
        for session in result["rows"]:
            path = args.data / f"session-{session['session']:02d}-{case}.json"
            row = session_times(json.loads(path.read_bytes()))
            difference = row["module_A_minus_B_s"] + row["outside_A_minus_B_s"]
            if not math.isclose(difference, session["difference"], abs_tol=1e-9):
                raise ValueError(f"{path.name}: components disagree with the wall-time difference")
            rows.append(row)
        all_rows.extend(rows)
        module = mean(r["module_A_minus_B_s"] for r in rows)
        outside = mean(r["outside_A_minus_B_s"] for r in rows)
        positive = sum(r["outside_A_minus_B_s"] > 0 for r in rows)
        print(f"{case:10} {module:+11.2f} {outside:+13.2f} {positive:10}/{len(rows)}")

    if args.csv:
        with args.csv.open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=all_rows[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(all_rows)


if __name__ == "__main__":
    main()
