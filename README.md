# The cost of checking search certificates in Lean

## Repeated full builds on two certificates

We rebuilt two arithmetic certificates through their final mathematical audits
in Lean 4.33.1 on an Apple M5 Max. Each certificate used two layouts of the
same numerical proof bodies. Six sessions alternated the orders ABBA and BAAB,
giving 48 full builds in total.

| Prefix end | Numerical modules, A to B | Mean A (s) | Mean B (s) | Mean session saving (95% interval) |
|---|---:|---:|---:|---:|
| 4127 | 8 to 2 | 75.49 | 66.51 | 12.15% (1.83% to 22.47%) |
| 2683 | 10 to 2 | 87.06 | 85.97 | 4.78% (−20.07% to 29.64%) |

Percentages are calculated within each session, then averaged. The first
interval supports shorter builds on that input. The held-out interval spans
both slower and faster builds. The prespecified practical threshold was 5%.
The companion includes the raw builds, frozen protocol, both full fixtures
and 129 common Lean modules. [Full study and replay guide](full-builds/README.md)

The preprint by Anton Standrik describes the study at artifact revision
`3670cd59c1f57c4e0bfc9692b797f1b8c5f2606b`.
[Published preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.lean-search-certificate-module-grouping) · [Preprint (PDF)](paper/lean-certificate-benchmark.pdf) · [Editable manuscript](paper/lean-certificate-benchmark.md)

From the repository root, reproduce the estimates and the post hoc timing
breakdown with Python 3.11 or later.

```sh
python3 full-builds/analyze_full.py
python3 full-builds/timing_breakdown.py
```

## Original experiments

On one branch of Erdős problem #1052, grouping the same 68 numerical proofs
into two Lean modules instead of eight cut the mean time for the full check
from 113.04 s to 94.90 s. On another branch, a stronger bound removed 16.7%
of the search tree's nodes and increased checking time from 51.93 s to
79.02 s. Within each experiment, both variants prove the same statement.

### Grouping the same proofs into fewer modules

After pruning, the branch `285 → 151 → 1951 → 4127` had 1,965 states. The
generator split the tree into 68 pieces. A proof for each piece checks a
computation in the Lean kernel. A separate module combines the proofs into
a theorem about the root. The full benchmark also uses that theorem to rule
out the specified prefix of the original set of primes.

| Run | Numerical modules | Full Lean check (s) | Peak RSS per process (GB) | Source size (bytes) |
|---|---:|---:|---:|---:|
| A1 | 8 | 117.01 | 6.270 | 152,368 |
| B1 | 2 | 94.59 | 6.271 | 150,818 |
| B2 | 2 | 95.21 | 6.271 | 150,818 |
| A2 | 8 | 109.07 | 6.270 | 152,368 |

The OpenResearch team used this grouping technique in our joint work. For
this comparison, we raised the limit from 280 to 1,680 states per module.
All 68 statements and their proofs, the final module, and the independent
audit were byte-for-byte identical across the two layouts. Each run used one
thread, shared prebuilt dependencies, and an empty directory for the compiled
objects of the layout under test. Between two and seven other Lean processes
were running in the background.

Generating the sources for both layouts took 0.94 s. Averaged over two runs
per layout, the two-module layout reduced full checking time by 16.05%.
This measurement covers one prefix and two module sizes.
[Original measurements](original-measurements.json)

### The cost of a stronger pruning bound

On leaf `318023` of the branch `285 → 367 → 383 → 607 → 1523`, we compared
SharpCheck with a variant that uses additional divisibility constraints. Both
passed the same audit, which checks that the specified prefix cannot occur
in the original set of primes. We used the SharpCheck implementation
contributed to the Left to Solve project. [SharpCheck contribution](https://github.com/lefttosolve2/open-math-agents/pull/128459)

| Variant | Nodes | Generation (s) | Full Lean check (s) | Peak RSS per process (GB) | Source size (bytes) |
|---|---:|---:|---:|---:|---:|
| SharpCheck | 5,431 | 0.331 | 51.93 | 6.411 | 28,864 |
| Stronger bound | 4,526 | 0.517 | 79.02 | 6.529 | 34,774 |

Checking the proof that justifies the stronger bound took 6.80 s. Compiling
the certificate itself took 45.31 s with SharpCheck and 65.21 s with the
stronger bound. We ran each variant once, on one thread, with the same shared
dependencies and varying background load. When evaluating a pruning rule,
time the whole process from generation through the final audit, including
the proof that the rule is valid. [Measurements and versions](original-measurements.json)

## Reproducing the numerical benchmark

From the repository root or the unpacked source bundle, run the following
command on Linux or macOS with Python 3 and the Lean 4.33.1 `lean` executable
on your `PATH`. Elan reads the version from the included `lean-toolchain` file.

```sh
python3 benchmark.py --output my-run.json
```

This benchmark needs only the Lean standard library. The source archive
contains all 18 shared modules, both layouts of the numerical proofs, and
the code that assembles them. The script verifies the SHA-256 digest of the
68 proofs and builds the shared modules from scratch. It then builds the
layouts in the order A, B, B, A, with a fresh directory for each run. For
every import, it verifies the path that `lean --deps` selects. The shared
build is timed once. The JSON output records dependency-checking time,
compilation time, and peak RSS for each invocation.

The independent audit specifies the exact root state and checks that every
continuation from it is closed. The full checks that took 113.04 s and
94.90 s also transferred this result to the original set of primes. In both
original experiments, Lean 4.33.1 with Mathlib 4.33.1 accepted the final
theorems with the axioms `propext`, `Classical.choice`, and `Quot.sound`.
[Root state and audit](CertificateAudit.lean)

In a clean directory on macOS arm64, Lean 4.33.1 built the 18 shared modules
in 12.55 s. Subsequent runs used those compiled objects and the Lean standard
library. All four audits of the numerical root reported the axioms `propext`
and `Quot.sound`.

| Run | Numerical modules | Time through root audit (s) | Peak RSS per invocation (GB) |
|---|---:|---:|---:|
| A1 | 8 | 63.99 | 1.028 |
| B1 | 2 | 61.26 | 1.045 |
| B2 | 2 | 60.60 | 1.045 |
| A2 | 8 | 61.54 | 1.028 |

The mean times were 62.77 s with eight modules and 60.93 s with two. The
1.84 s difference (2.93%) was smaller than the 2.45 s spread between the
two A runs. Estimating the average effect on another machine would take
repeated runs there. The full and numerical benchmarks also differed in how
they invoked Lean and in their background load. Those differences limit
what the percentages tell us about the cost of any one stage.
[Per-module timings and import checks](portable-measurements.json)

We repeated the benchmark on the same machine from an anonymous HTTPS clone
of public commit `bb5d4e1f`. All four runs verified the same root. The means
were 69.77 s for eight modules and 68.42 s for two, a difference of 1.35 s
(1.94%). The two runs with two modules differed by 6.92 s.
[Source for this series](https://github.com/astandrik/lean-certificate-benchmarks/tree/bb5d4e1f512f5ba514ddd68772c49fe2dfd7c07b) · [Full measurements](public-clone-measurements.json)

## Sources and credits

Published by astandrik. OpenAI Codex prepared the verification script and
this technical note from the source code, logs, and measurements for Erdős
problem #1052. The joint work with OpenResearch used module grouping. The
first experiment measures its cost on a fixed search tree. The SharpCheck
comparison above links to the original implementation.

The archive contains plain-text Lean source files. The `common` directory
holds the 18 shared modules. The `ordinary` and `packed` directories hold
the two layouts of the same 68 numerical proofs and the modules that assemble
them. To list the archive contents, run `unzip -l certificate-sources.zip`.
[Certificate sources](certificate-sources.zip) · [Apache 2.0 license](LICENSE) · [Attribution](NOTICE)
