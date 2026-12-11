"""Verify twelve full-build blocks and calculate the prespecified within-case intervals."""

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
from statistics import mean, stdev


CASES = ("primary", "heldout")
VARIANTS = {"A": "ordinary", "B": "packed"}
T_975_DF5 = 2.570581835636305


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def calculate(bundle, data):
    protocol = digest(bundle / "protocol.md")
    answer = {}
    for case in CASES:
        manifest_path = bundle / "fixtures" / case / "manifest.json"
        fixture = json.loads(manifest_path.read_bytes())
        fingerprint = digest(manifest_path)
        coverage = fixture["coverage"]
        rows = []
        all_trials = []
        externals = None
        environment = None
        audit = {fixture["tag"]+suffix: ["Classical.choice","Quot.sound","propext"]
                 for suffix in (".invalid", ".original")}
        for session in range(1,7):
            block = json.loads((data / f"session-{session:02d}-{case}.json").read_bytes())
            expected_order = "ABBA" if (session % 2 == 1) == (case == "primary") else "BAAB"
            trials = block["runs"]
            if not (block["valid"] and block["case"] == case and block["session"] == session
                    and block["protocol_sha256"] == protocol and block["order"] == expected_order
                    and "".join(r["layout"] for r in trials) == expected_order):
                raise ValueError(f"{case} session {session}: incorrect protocol, assignment or order")
            if environment is None:
                environment = block["environment"]
            if environment != block["environment"]:
                raise ValueError(f"{case} session {session}: runtime or measured driver changed")
            for trial in trials:
                spec = fixture["layouts"][VARIANTS[trial["layout"]]]
                sources = {Path(p).stem:h for p,h in spec["sources"].items()}
                checked = {p:v["source_sha256"] for p,v in trial["modules"].items()}
                if not (trial["case"] == case and trial["seconds"] > 0 and trial["fixture_sha256"] == fingerprint
                        and trial["numeric_sha256"] == coverage["numeric_sha256"]
                        and trial["audit_sha256"] == coverage["audit_sha256"] and trial["axioms"] == audit
                        and trial["numeric_modules"] == spec["numeric_modules"] and sources == checked
                        and trial["before"]["power_mode"] == trial["after"]["power_mode"] == 2):
                    raise ValueError(f"{trial['label']}: input, audit or power-mode check failed")
                if externals is None:
                    externals = trial["external_imports_sha256"]
                if externals != trial["external_imports_sha256"]:
                    raise ValueError(f"{trial['label']}: selected external input changed")
            a, b = [mean(r["seconds"] for r in trials if r["layout"] == x) for x in "AB"]
            pairs=[]
            for pair in (trials[:2],trials[2:]):
                paired = {r["layout"]:r["seconds"] for r in pair}
                pairs.append(paired["A"]-paired["B"])
            rows.append(dict(session=session, order=expected_order, times=[r["seconds"] for r in trials],
                             pair_differences=pairs, a=a, b=b, difference=a-b, saving=100*(1-b/a)))
            all_trials.extend(trials)
        savings = [r["saving"] for r in rows]
        center = mean(savings)
        width = T_975_DF5 * stdev(savings) / math.sqrt(len(savings))
        low, high = center-width, center+width
        if low > 5:
            interpretation = "saving above the 5% threshold"
        elif high < -5:
            interpretation = "penalty above the 5% threshold"
        elif low >= -5 and high <= 5:
            interpretation = "within the prespecified equivalence band"
        else:
            interpretation = "practical size unresolved"
        phases = {}
        for layout in "AB":
            selected = [r for r in all_trials if r["layout"] == layout]
            phases[layout] = dict(
                seconds=mean(r["seconds"] for r in selected),
                compile_driver_seconds=mean(r["compile_driver_seconds"] for r in selected),
                max_process_gib=max(r["peak_process_rss_bytes"] for r in selected)/2**30,
                max_sampled_tree_gib=max(r["sampled_tree_peak_rss_bytes"] for r in selected)/2**30,
            )
        answer[case] = dict(rows=rows, savings_mean=center, ci95=[low,high], half_width=width,
                            practical_result=interpretation, layouts=phases,
                            order_means={o:mean(r["saving"] for r in rows if r["order"]==o) for o in ("ABBA","BAAB")},
                            load_range=[min(r[k]["load1"] for r in all_trials for k in ("before","after")),
                                        max(r[k]["load1"] for r in all_trials for k in ("before","after"))],
                            external_lean_range=[min(r["background_lean_range"][0] for r in all_trials),
                                                 max(r["background_lean_range"][1] for r in all_trials)],
                            swapout_delta=sum(r["after"]["Swapouts"]-r["before"]["Swapouts"] for r in all_trials))
    return answer


def main():
    here = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bundle", type=Path, default=here)
    cli.add_argument("--data", type=Path, help="directory with the twelve session records")
    cli.add_argument("--json", type=Path, help="write the calculated statistics")
    cli.add_argument("--csv", type=Path, help="write all 48 elapsed times as twelve chronological blocks")
    args = cli.parse_args()
    answer = calculate(args.bundle, args.data or args.bundle/"full-data")
    for case, result in answer.items():
        print(case)
        print("session order     mean A     mean B    A-B (s)   saving (%)")
        for r in result["rows"]:
            print(f"{r['session']:7} {r['order']:5} {r['a']:10.2f} {r['b']:10.2f} {r['difference']:9.2f} {r['saving']:12.2f}")
        lo, hi = result["ci95"]
        print(f"mean saving {result['savings_mean']:.2f}%, 95% CI [{lo:.2f}, {hi:.2f}]%, half-width {result['half_width']:.2f} pp")
        print(result["practical_result"])
    if args.json:
        args.json.write_text(json.dumps(answer,indent=2,sort_keys=True)+"\n")
    if args.csv:
        with args.csv.open("w",newline="") as out:
            writer=csv.writer(out)
            writer.writerow(["case","session","order","t1_s","t2_s","t3_s","t4_s","pair1_A_minus_B_s",
                             "pair2_A_minus_B_s","mean_A_s","mean_B_s","saving_pct"])
            for case,rec in answer.items():
                for r in rec["rows"]:
                    writer.writerow([case,r["session"],r["order"],*r["times"],*r["pair_differences"],r["a"],r["b"],r["saving"]])


if __name__ == "__main__":
    main()
