# Module grouping in two Lean 4 search certificates

*Anton Standrik · 11 December 2026*

## Abstract

We tested whether moving unchanged numerical proofs into fewer Lean modules shortens a build through its final mathematical audit. Two certificates came from a prime-factor search for Erdős problem 1052. The first, ending at prime 4127, contained 68 proofs. We selected a second prefix, ending at 2683, by subtree size before timing. It contained 91 proofs. Six sessions on one Apple M5 Max gave 48 full builds. Mean session savings were 12.15% for 4127 (95% CI 1.83% to 22.47%) and 4.78% for 2683 (−20.07% to 29.64%). For 4127, the interval supports shorter builds, with its lower limit below the 5% practical threshold. For 2683, the interval includes zero and extends outside the ±5% band.

## Two certificates with fixed proof bodies

Erdős problem 1052 asks whether there are finitely many unitary perfect numbers. Each certificate here excludes a specified prefix of candidate prime factors. The primary tree followed archive path (285, 151, 1951, 4127) and had 1,965 filtered states. For the held-out input we started at archive index 269. Among the 19 immediate children of (269, 383, 751), the child ending at 2683 had the raw size closest to the primary tree (3,183 versus 2,646 states). It retained 2,522 states after filtering. [Problem statement](https://www.erdosproblems.com/1052) · [Original benchmark](https://github.com/astandrik/lean-certificate-benchmarks/tree/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8)

Layout A assigns at most 280 states per numerical module and layout B assigns at most 1,680. Within each certificate the numerical proof declarations, final mathematical statement and literal audit are byte-identical. Grouping changes the import lists, number of compiler invocations and number of intermediate axiom reports, one per numerical module. Each build starts with an empty directory for its own objects and reuses pinned shared dependencies. The clock covers import resolution, hashing, one-thread Lean compilation, assembly, transfer to the original prime set and its audit. Source generation and shared setup precede the clock. Both final declarations report `propext`, `Classical.choice` and `Quot.sound`.

## Repeated full builds

Each certificate ran three ABBA and three BAAB blocks. Certificate order also varied. We set a practical threshold of 5% and a target interval half-width of 5 percentage points. The two archived paired savings had a standard deviation of 4.57 points. On that preliminary estimate, six new sessions gave a projected half-width of 4.79 points. Table 1 uses the new sessions. [Benchmark repetition and interval design](https://kar.kent.ac.uk/33611/)

**Table 1.** Mean wall times in seconds. Each session contributes one saving, 100 × (1 − mean B / mean A). The final column gives its six-session mean and a two-sided 95% Student interval with five degrees of freedom.

| Prefix end | Proofs | A / B modules | A time, s | B time, s | Saving [95% CI] |
|---|---:|---:|---:|---:|---:|
| 4127 | 68 | 8 / 2 | 75.49 | 66.51 | 12.15% [1.83, 22.47] |
| 2683 | 91 | 10 / 2 | 87.06 | 85.97 | 4.78% [−20.07, 29.64] |

**Post hoc timing breakdown.** For each build we subtracted the sum of the module timers from wall time. This remainder includes `lean --deps`, input hashing and receipt writes. B reduced the mean remainder in all six sessions for each certificate, by 4.10 s on average for 4127 and 5.05 s for 2683. On 2683 the summed timers averaged 3.97 s more with B, leaving a mean wall-time saving of 1.09 s.

<!-- pagebreak -->

## Variation across sessions

![Session savings and interval estimates for the two full certificates](figures/grouping-sessions.png)

**Figure 1.** Each open marker represents one four-build session. Its shape identifies the layout order. The achieved half-widths were 10.3 and 24.9 percentage points, respectively. Both intervals were wider than planned.

Layout B finished sooner in 5 of 6 sessions for 4127 and 5 of 6 for 2683. In held-out session 4, the ABBA times were 80.76, 237.30, 105.00, 158.90 s, giving a 42.83% penalty. The system swapout counter rose during 3 of those builds (4 of 48 overall), with other Lean processes active. The next scheduled BAAB and ABBA blocks saved 17.02% and 16.42% with flat swapout counts. All six blocks are retained. The intervals refer to one host and one day, with shared OS caches and one-minute breaks.

The archived full build for 4127 averaged 113.04 s with A and 94.90 s with B in one ABBA block. Three portable series stopped at the numerical root and invoked Lean directly. Fewer modules saved 0.13 to 0.18 s in dependency checks. The corresponding total differences (A minus B) were +1.84, +1.35 and −0.53 s. The full driver also pays for per-module Lake invocations, input hashing and the proof about the original prime set. [Archived full and portable measurements](https://github.com/astandrik/lean-certificate-benchmarks/blob/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8/README.md)

A separate archived comparison on leaf 318023 reduced the tree from 5,431 to 4,526 nodes and increased checking time from 51.93 to 79.02 s in one run per pruning rule. [Archived data](https://github.com/astandrik/lean-certificate-benchmarks/blob/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8/original-measurements.json) · [SharpCheck implementation](https://github.com/lefttosolve2/open-math-agents/pull/128459)

## Reproduction

Use the `full-builds` directory at commit `3670cd59c1f57c4e0bfc9692b797f1b8c5f2606b`. Follow its README to prepare the pinned prerequisites. With Python 3.11 or later, the commands below recalculate the estimates, build the shared modules and repeat the sessions. [Full study code and data](https://github.com/astandrik/lean-certificate-benchmarks/tree/3670cd59c1f57c4e0bfc9692b797f1b8c5f2606b/full-builds)

```sh
python3 analyze_full.py
python3 timing_breakdown.py
python3 shared/check_sources.py --workspace prerequisites --build shared-build
python3 replay_sessions.py --build shared-build --output-dir my-full-study
```

The companion includes both fixtures, 129 common modules, the frozen protocol and the raw records. We rebuilt the shared sources against pinned external caches and checked all four layouts from an unpacked copy, outside the timed study. [Public numerical-root benchmark](https://github.com/astandrik/lean-certificate-benchmarks/tree/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8) · [Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

## Contributions

`astandrik` released the original benchmark from joint work with OpenResearch. The project owner selected the benchmark and raised the question of run-to-run variation. This study adds the repeated full builds, held-out fixture and full-source companion. Fichte and Szeider measured Lean checks on model-counting certificates. GPT-6.2 Astra in OpenAI Codex prepared and ran the replication, checked the data and sources, and wrote the manuscript. [Original credits](https://github.com/astandrik/lean-certificate-benchmarks/blob/ddf963c1b4bff600de31e9a4fedd70b5dea3efb8/NOTICE) · [Fichte and Szeider (2026)](https://arxiv.org/abs/2610.36196)
