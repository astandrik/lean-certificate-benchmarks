# Earlier numerical-root replay

For the two full grouping fixtures and the new 48-build study, start with the [current source companion](../README.md). The instructions below document the earlier portable series and archived project entry points.

This supplement accompanies the 11 December 2026 review draft of *Module grouping and pruning in Lean 4 search certificates*. It contains the complete JSON output of the new run and a standard-library Python script for recalculating the reported times from raw records.

## Rebuild the numerical root

Start in the directory containing this README on Linux or macOS with Git, Python 3.9 or later, and Lean 4.33.1 on your path. Elan honors the checkout's `lean-toolchain` file.

```sh
git clone https://github.com/astandrik/lean-certificate-benchmarks.git
cd lean-certificate-benchmarks
git checkout --detach ddf963c1b4bff600de31e9a4fedd70b5dea3efb8
lean --version
python3 benchmark.py --output ../my-run.json
cd ..
```

The runner expects the release with Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It checks the source archive and proof hashes, builds 18 shared modules, runs A1, B1, B2, A2 in fresh object directories and checks each root proposition and axiom report. Each run uses one Lean thread. Supply a new output filename when repeating the command. A successful run yields four timing records and four copies of the following audit in the JSON.

```text
'checkedNumericalRoot' depends on axioms: [propext, Quot.sound]
```

The supplied replay used an Apple M5 Max with 36 GiB of RAM, macOS 26.6.2 and Python 3.9.6. Building the shared modules took 9.19 s. The recorded one-minute system load averages at the beginning of A1 and the end of A2 were 6.00 and 7.03.

## Recalculate the manuscript figures

Run the first command in the directory containing this README and the checkout above. The second uses your own measurements for the final row.

```sh
python3 summarize.py lean-certificate-benchmarks
python3 summarize.py lean-certificate-benchmarks --replay my-run.json
```

The script reads `original-measurements.json` for the archived full-project and one-run pruning comparisons. It reads `portable-measurements.json`, `public-clone-measurements.json`, and the accompanying `replay-2026-12-11.json` for the numerical-root series. Wall time includes dependency checks, compilation and the root audit. Shared setup time appears separately under `shared.seconds` in the portable records. Peak RSS is recorded per invocation in bytes. Layout A uses eight numerical modules and layout B uses two.

The numerical-root experiment is the executable benchmark in the public repository. Rebuilding the historical full-project and pruning cases also requires the original Erdős 1052 project modules and wrapper. Their archived records include both variants, input identifiers, timings, versions and audit information. [Pinned code and records](https://github.com/astandrik/lean-certificate-benchmarks/tree/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8)

## Entry points in the original research checkout

The original full-project series used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. If you have the prepared research checkout, its pinned shared objects and its recorded import paths, the grouping driver accepts the following commands. Use a copy reserved for measurements and four previously unused run labels.

```sh
cd work/openresearch-handoff/packing-budget-dec02
python3.12 compare.py prepare
python3.12 compare.py ordinary paper-a1
python3.12 compare.py packed paper-b1
python3.12 compare.py packed paper-b2
python3.12 compare.py ordinary paper-a2
```

In the same prepared tree, the pruning driver below takes the baseline from the original SharpCheck queue receipt for leaf 318023, verifies its inputs and times a fresh strengthened build. A fresh measurement of the baseline requires a new baseline run in that project. The published record contains one baseline and one strengthened measurement.

```sh
cd ../saturated-318023-dec02
python3.12 -B prepare.py
python3.12 -B compare.py --run paper-replay
```
