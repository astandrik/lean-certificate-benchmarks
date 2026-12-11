"""Repeat the prespecified six restarted full-build sessions from the public-source companion."""

import argparse
import json
import math
import os
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

from analyze_full import T_975_DF5


HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"recorded-driver"))
from full_runs import case_order, layout_order, snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build",type=Path)
    parser.add_argument("--output-dir",type=Path)
    parser.add_argument("--show-schedule",action="store_true")
    parser.add_argument("--session",type=int,choices=range(1,7),help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.show_schedule:
        for n in range(1,7):
            print(n,[(c,layout_order(n,c)) for c in case_order(n)])
        return
    if not args.build or not args.output_dir:
        parser.error("Pass --build and a fresh --output-dir.")
    base = args.output_dir.resolve()
    cache = args.build.resolve()
    if args.session:
        for case in case_order(args.session):
            order = layout_order(args.session,case)
            runs = []
            for i, layout in enumerate(order,1):
                path = base/f"session-{args.session:02d}-{case}-{i}{layout}.json"
                before = snapshot() if platform.system()=="Darwin" else {"load1":os.getloadavg()[0]}
                subprocess.run([sys.executable,"-B",str(HERE/"replay_full.py"),"--build",str(cache),"--case",case,
                                "--order",layout,"--output",str(path)],check=True)
                after = snapshot() if platform.system()=="Darwin" else {"load1":os.getloadavg()[0]}
                if before.get("power_mode") != after.get("power_mode"):
                    raise ValueError(f"{path.name}: power mode changed during the build")
                runs.append(dict(json.loads(path.read_bytes())["runs"][0],before=before,after=after))
            a,b = [statistics.mean(r["seconds"] for r in runs if r["layout"]==v) for v in "AB"]
            out = {"session":args.session,"case":case,"order":order,"runs":runs,"a":a,"b":b,"saving":100*(1-b/a)}
            (base / f"block-{args.session:02d}-{case}.json").write_text(json.dumps(out,indent=2)+"\n")
        return
    base.mkdir(parents=True,exist_ok=False)
    for n in range(1,7):
        if n>1:
            time.sleep(60)
        subprocess.run([sys.executable,"-B",str(Path(__file__).resolve()),"--session",str(n),
                        "--build",str(cache),"--output-dir",str(base)],check=True)
    for case in ("primary","heldout"):
        cuts=[json.loads((base/f"block-{n:02d}-{case}.json").read_bytes())["saving"] for n in range(1,7)]
        center=statistics.mean(cuts)
        half_width=T_975_DF5*statistics.stdev(cuts)/math.sqrt(6)
        print(f"{case}: mean saving {center:.2f}%, 95% CI [{center-half_width:.2f}, {center+half_width:.2f}]%")


if __name__=="__main__":
    main()
