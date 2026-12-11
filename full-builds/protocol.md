# Full Lean build comparison · 11 December 2026

Local protocol frozen before collecting any new timed build. The prior README and numerical-root replay are exploratory reference data. The experiment is for a review draft.

## Inputs and selection

The primary certificate is the archived H2 prefix 285 → 151 → 1951 → 4127, with 1,965 filtered states and 68 numerical proofs. The reference revision is `ddf963c1b4bff600de31e9a4fedd70b5dea3efb8`. Compare the original whole build through the separately stated mathematical exclusion and its axiom audit, using the original 280-state and 1,680-state caps per numerical module (A and B).

The held-out parent is the already certified, disjoint first-index branch 269 → 383 → 751. Among its 19 immediate children, choose the child whose raw subtree size is nearest to the primary raw size of 2,646 states, breaking ties by the smaller terminal prime. The saved trace (248,090 rows, SHA-256 `1a33d33a250bdf28245951f49e471e1139b315e18da108344b7f0ad66c419594`) selects child **2683**, starting at row 121,788 with 3,183 raw states. Use this same held-out certificate regardless of the resulting time or module count. The comparison uses the same generator, layout caps, mathematical transfer and literal audit as the primary. All numerical proof bodies and the final proposition, proof and audit must match across the two layouts within each case. Both certificates belong to the same search algorithm and problem.

## Precision, sample size and interpretation

The statistic for one four-build block is the percentage saving, `100 * (1 - mean(B)/mean(A))`, positive when B finishes sooner. The practical threshold is 5% of the A build time. The target half-width of a two-sided 95% interval is 5 percentage points. These are engineering choices for this comparison.

The two archived paired full-build savings were 19.1613% and 12.7041%. Their sample standard deviation, 4.5659 percentage points, is a planning proxy from one earlier session. The actual between-session variance was unknown. Select the smallest even number of blocks of at least four for which `t(0.975,n-1) * 4.5659 / sqrt(n) <= 5`. Four gives 7.27 points and six gives 4.79, so there will be **six new blocks per certificate**, two builds of each layout per block, 48 new builds in total. The archived trials are excluded from these estimates.

Give each session equal weight and report the mean block saving and its two-sided Student t interval with five degrees of freedom for each certificate separately. Report achieved half-width, paired data and session order even if the precision target is missed. A lower endpoint above +5% supports a practically useful saving for that certificate. An upper endpoint below -5% supports a practically useful penalty. An interval wholly inside [-5%, +5%] supports practical equivalence at that tolerance. Other intervals can establish direction while leaving practical size open, or leave both open. No new sample-size decision is made after seeing new timings.

## Session schedule

Each numbered session starts a new driver process on the same host. Each build starts fresh Lean processes and writes compiled outputs to a new empty directory. External project and Mathlib dependencies are prebuilt. There is one timed build at a time. Leave at least 60 seconds between sessions. Sessions are same-day observations on one machine with shared OS caches.

| Session | Certificate order | Primary layout order | Held-out layout order |
|---|---|---|---|
| 1 | primary, held-out | ABBA | BAAB |
| 2 | held-out, primary | BAAB | ABBA |
| 3 | held-out, primary | ABBA | BAAB |
| 4 | primary, held-out | BAAB | ABBA |
| 5 | primary, held-out | ABBA | BAAB |
| 6 | held-out, primary | BAAB | ABBA |

## Measurement and integrity

Use the archived full-build driver, its one-thread Lean 4.33.1/Lake wrapper, and pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Primary elapsed time is the driver's monotonic interval around all timed modules through the final type/axiom audit, including import checks, hashing, compilation, object and receipt handling. Source preparation and monitoring outside that interval are separate. Verify numerical hashes, final source and audit identity, fresh build paths, external import hashes and the exact permitted axiom set. Capture module counts, maximum single-process RSS, sampled process-tree RSS, starting/ending load and power mode, background Lean activity, and system swapouts. Retain the timing precision of the raw records.

Keep all completed valid measurements, including slow ones. Mark an incomplete block or a block with incorrect inputs, missing audit, stale object reuse or a change from the starting power mode invalid, preserve its reason, and rerun that certificate's whole block in the same order. No timing-based exclusions. No persistent settings or public artifacts are changed by the runner.
