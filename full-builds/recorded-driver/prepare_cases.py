"""Freeze both full-build fixtures using the generator in the original H2 research checkout."""

import argparse
import hashlib
import importlib.util
import json
import re
import shutil
from pathlib import Path


PRIMARY_TAG = "H2Regular4127"
HELD_TAG = "H2Held2692683"
TRACE_SHA = "1a33d33a250bdf28245951f49e471e1139b315e18da108344b7f0ad66c419594"
PROOF = re.compile(r"^theorem e\d+ : [^\n]+\n  [^\n]+$", re.MULTILINE)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def load_driver(project):
    original = project / "work/openresearch-handoff/packing-budget-dec02/compare.py"
    spec = importlib.util.spec_from_file_location("archived_grouping_driver", original)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def freeze_case(driver, case, tag):
    coverage = json.loads((case / "coverage.json").read_bytes())
    manifests = {}
    fingerprints = []
    for layout in ("ordinary", "packed"):
        root = case / layout
        parts, _, numeric, geometry = driver.split_link(root / "plan.json")
        files = [root / (name + ".lean") for name, _, _ in numeric]
        blocks = [p for f in files for p in PROOF.findall(f.read_text())]
        fingerprints.append(hashlib.sha256("\n".join(blocks).encode()).hexdigest())
        assert len(blocks) == coverage["tiles"]
        semantic = parts / (tag + ".lean")
        audit = root / ("Audit" + tag + ".lean")
        assert sha(semantic) == coverage["semantic_sha256"] and sha(audit) == coverage["audit_sha256"]
        files += [parts / (j["module"] + ".lean") for j in geometry["jobs"]] + [audit]
        manifests[layout] = {
            "numeric_modules": len(numeric),
            "timed_modules": [f.stem for f in files],
            "sources": {str(f.relative_to(root)): sha(f) for f in files},
        }
    assert fingerprints[0] == fingerprints[1] == coverage["numeric_sha256"]
    result = {"tag": tag, "coverage": coverage, "layouts": manifests}
    write_json(case / "manifest.json", result)
    return result


def prepare_holdout(driver, case, primary):
    parent = driver.WORK / "direct-269-383-751-plan"
    saved, = driver.read(parent / "after-751-plan.json")
    root_row = driver.read(driver.MATH / "k4-dag/states.json")["rows"][269]
    root = root_row["state"]
    for q in (383, 751):
        root = driver.push(root, q)
    assert saved["trace"] == TRACE_SHA and saved["after_filter"] == 248090
    tree = driver.read_tree(parent / "candidate/trace.tsv", root, TRACE_SHA, saved["after_filter"])
    starts = list(tree.children(1))
    ends = starts[1:] + [len(tree.labels)]
    sizes = [(tree.labels[i], i, j-i) for i, j in zip(starts, ends)]
    chosen = min(sizes, key=lambda x: (abs(x[2]-2646), x[0]))
    assert len(starts) == 19 and chosen == (2683, 121788, 3183)
    child = driver.subtree(tree, chosen[1])
    assert len(child.labels)-1 == chosen[2]
    inputs = case / "generator-inputs"
    inputs.mkdir(exist_ok=True, parents=True)
    assert (driver.OUT / "probe-receipt.json").is_file()
    binary = driver.probe_binary(driver.OUT, driver.FILTER, "LargeResidualFermatProbe")
    states = {i: child.state(i) for i in range(1, len(child.labels))}
    driver.probe("751", states, inputs, binary)
    hints, zero = driver.hints_and_cuts(child, inputs)
    budget = driver.budget_cuts(states, inputs, partial=True)
    assert budget and set(zero).isdisjoint(budget)
    reduced, positions, closed = driver.retain(child, {**zero, **budget})
    members = "{" + root_row["key"] + ",383,751,2683}"
    root_expr = "([383, 751, 2683].foldl PaletteClosed.push (K4PrefixStates.rootAt 269))"
    builds = {}
    coverage = {}
    for layout, limit in driver.LIMITS.items():
        src = case / layout
        src.mkdir(exist_ok=True)
        for prefix in ("", "Audit"):
            template = (primary / "ordinary" / (prefix + PRIMARY_TAG + ".lean")).read_text()
            adapted = (template.replace(driver.ROOT, root_expr).replace(driver.MEMBERS, members)
                       .replace(PRIMARY_TAG, HELD_TAG).replace(" 4127", " 2683"))
            assert "4127" not in adapted and HELD_TAG in adapted and root_expr in adapted
            (src / (prefix + HELD_TAG + ".lean")).write_text(adapted)
        built = driver.emit(reduced, positions, closed, hints, destination=src, tag=HELD_TAG,
                            filters="LargeResidualFermat.keep PaletteClosed.keep 32 6561 4096 PaletteTiles.D",
                            filter_module="LargeResidualFermatData", root=root_expr, declarations=("invalid", "original"),
                            progression_cuts=zero, budget_cuts=budget, nodes_per_module=limit)
        write_json(src / "plan.json", [dict(built, index=269, extension="383-751-2683", remaining=[],
                       before=chosen[2], states=len(reduced.labels)-1, source_trace=TRACE_SHA, first=chosen[1], limit=limit)])
        _, _, numerical, _ = driver.split_link(src / "plan.json")
        blocks = [p for name, _, _ in numerical for p in PROOF.findall((src / (name + ".lean")).read_text())]
        builds[layout] = hashlib.sha256("\n".join(blocks).encode()).hexdigest()
        coverage = dict(path=[269,383,751,2683], before=chosen[2], states=len(reduced.labels)-1, first=chosen[1],
                        tiles=len(blocks), trace_sha256=TRACE_SHA, numeric_sha256=builds[layout],
                        semantic_sha256=sha(src / (HELD_TAG+".lean")), audit_sha256=sha(src / ("Audit"+HELD_TAG+".lean")))
    assert len(set(builds.values())) == 1
    write_json(case / "coverage.json", coverage)
    write_json(case / "selection.json", {"parent": [269,383,751], "raw_size_target":2646, "candidates":sizes, "chosen":chosen})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    driver = load_driver(args.project.resolve())
    destination = args.destination.resolve()
    primary = destination / "primary"
    primary.mkdir(exist_ok=True, parents=True)
    for layout in ("ordinary", "packed"):
        shutil.copytree(driver.HERE/layout, primary/layout, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("checked-link-parts"))
    shutil.copyfile(driver.HERE/"coverage.json", primary/"coverage.json")
    heldout = destination / "heldout"
    prepare_holdout(driver, heldout, primary)
    for case, tag in ((primary, PRIMARY_TAG), (heldout, HELD_TAG)):
        frozen = freeze_case(driver, case, tag)
        print(case.name, frozen["coverage"], [(k,v["numeric_modules"]) for k,v in frozen["layouts"].items()])


if __name__ == "__main__":
    main()
