# Reproducing the two full Lean build comparisons

This archive accompanies the local review draft *Module grouping in two Lean 4 search certificates*. Start in the directory containing this README. The primary fixture ends at prime 4127 and contains 68 numerical proofs. The held-out fixture ends at 2683 and contains 91. A uses a limit of 280 states per numerical module and B uses 1,680.

## Check the data and recompute the paper's estimates

Use Python 3.11 or later. These three commands use only the Python standard library.

```sh
python3 shared/check_sources.py --check-sources
python3 replay_full.py --check-sources
python3 analyze_full.py
```

`full-data/` contains one JSON file per session and certificate, with all four timed builds, per-module measurements, source digests, selected external object digests, printed axioms, power modes, loads, swapout counters and RSS samples summarized by their peak. The analysis verifies the inputs and the order, forms one percentage saving per block, and calculates a separate six-block mean and 95% Student interval for each certificate. `full-session-times.csv` lists all 48 elapsed times and both adjacent-pair differences in each block. Regenerate it with `python3 analyze_full.py --csv recalculated.csv`. `protocol.md` records the design fixed before the new measurements. `fixtures/heldout/selection.json` lists all 19 candidate subtrees and the raw size used to choose the held-out case.

## Reproduce the post hoc timing breakdown

```sh
python3 timing_breakdown.py --csv recalculated-breakdown.csv
```

For each build, the script sums the per-module driver timers and subtracts that sum from wall time. The remainder includes dependency queries, hashing their inputs and writing receipts. The records give their combined duration. The script compares the two layout means within each session and gives each session equal weight.

Layout B reduced this remainder in all six sessions for each certificate. Mean savings outside the module timers were 4.10 s for 4127 and 5.05 s for 2683. On 2683 the summed module timers increased by 3.97 s. This descriptive analysis was added after the prespecified wall-time study. [Per-session breakdown](posthoc-timing.csv) · [Measured clock](measured_clock.py)

## Prepare the public Lean dependencies

The full build uses the pinned Lean and Mathlib releases plus the formal definition of Erdős problem 1052. With Git and the Elan toolchain manager available, the following commands prepare these external dependencies in a dedicated directory. Mathlib's downloaded build cache can be reused.

```sh
mkdir -p prerequisites/work
ln -s "${ELAN_HOME:-$HOME/.elan}" prerequisites/work/elan
git clone https://github.com/google-deepmind/formal-conjectures.git prerequisites/work/formal-conjectures
git -C prerequisites/work/formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(
  cd prerequisites/work/formal-conjectures
  lean --version
  lake exe cache get Mathlib
  lake build FormalConjectures/ErdosProblems/1052.lean
)
```

The checkout's `lean-toolchain` selects Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The setup checker verifies the pins, the source of the original problem and the manifest. [Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

## Build the common project sources once

```sh
python3 shared/check_sources.py --workspace prerequisites --build shared-build --jobs 1
```

This rebuilds 129 shared modules and checks one additional setup audit. All 129 source files are included. Their import graph and SHA-256 digests are bound to `shared/modules.json.gz`. The setup writes compiled objects, logs and receipts under `shared-build/`. On interruption, rerunning the command checks the receipts and resumes. Setup time is outside the measurement interval.

## Run a full block

```sh
python3 replay_full.py --build shared-build --case primary --order ABBA --output primary-ABBA.json
python3 replay_full.py --build shared-build --case heldout --order BAAB --output heldout-BAAB.json
```

Use a new JSON filename for each block. Each build starts from an empty directory for layout-specific objects. All numerical modules, their assembly, the transfer to a statement about the original prime set and its separate literal-type audit are compiled. Every final audit checks both `.invalid` and `.original` and reports `propext`, `Classical.choice` and `Quot.sound`. All selected local import paths and object digests are checked.

On macOS, `measured_clock.py` executes the compiler, receipt and axiom-check functions extracted from the measured driver, including the same Lake wrapper, per-module `--deps`, input hashing and `/usr/bin/time -lp`. The directory layout of the new common build is local to the unpacked archive. The Linux path uses a POSIX resource counter to replay the same proof checks and identifies its timing method in the output.

To repeat the full schedule, give the next command a new output directory. It launches six new sessions, alternates layout and case order according to the protocol, and inserts a one-minute break between sessions. For comparison with the recorded machine, use a fixed power mode. The captured originals used an Apple M5 Max with 36 GiB of RAM and power mode 2 on macOS 26.6.2.

```sh
python3 replay_sessions.py --show-schedule
python3 replay_sessions.py --build shared-build --output-dir my-full-study
```

`recorded-driver/` contains the exact orchestration and fixture-preparation scripts used with the prepared research checkout. `clock-provenance.json` gives the hashes of the extracted measurement functions. The source-only path above uses the frozen fixtures directly. It can start with the published prerequisites.

The figure can also be regenerated. Write the calculated summary with `python3 analyze_full.py --json calculated.json`, then use `python3 plot_sessions.py calculated.json figures/grouping-sessions` with Matplotlib installed.

`source-replay-validation.json` records a separate check of the unpacked sources against cached, version-matched external dependencies. It covers the 129 common modules, one shared setup audit and both layouts of each full certificate. The four layout checks are outside the 48 measurements used in the paper.

## Earlier measurements and attribution

The earlier GitHub artifact provides a separate, standard-library-only numerical-root benchmark. Its `benchmark.py`, archived full and pruning records, and two earlier portable series are pinned below. `legacy/` contains the first draft's raw portable replay and its arithmetic reconstruction script. [Original benchmark code and data](https://github.com/astandrik/lean-certificate-benchmarks/tree/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8)

The benchmark fixture comes from the Erdős 1052 H2 project published in part by `astandrik` and developed with OpenResearch. The 129 shared modules include nine reductions from Left to Solve. Their original source and attribution are preserved. Each published module's archive entry records its upstream path and Git blob. The corresponding upstream license and the Formal Conjectures license are included. [Upstream reductions](https://github.com/lefttosolve2/open-math-agents/tree/92583c0e0d4b1a30ef9dd51284a96078768a461e) · [Original artifact credits](https://github.com/astandrik/lean-certificate-benchmarks/blob/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8/NOTICE)
