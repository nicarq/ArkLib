# L3 without pairwise independence of the early rows

The [two-product argument](../lateonly/README.md) still needed each of 35 specified pairs of early rows to have rank two for its weakest moment estimate. This proof removes **all 35 tests**. An early row can even be identical to the row using the same challenge mask. When its partner is active we use the partner's marginal distribution. We never resample a setup entry.

For the [direct fp32 profile](../refs/schedule-catalog.tsv#L94) the proof stays at **73,231 bytes**. Fix an admitted input and an ordinary query independently of the [ideal shared setup and proposals](../overlap/argument.md#statement-and-scope). Write $J$ for reaching L3 and $H$ for exhausting its 4,096 coefficient attempts. The result bounds $\Pr[J\land H]$. It gives neither $\Pr[H\mid J]$ nor a bound on total proof failure.

## What an input has to satisfy

Keep [root activity, tail span and combined deficit at most 42](../partialrank/rows.md#inputs-and-events). Choose the projection width before drawing coins. Keep only the [compression and correction requirements](../lateonly/argument.md#tests-before-observing-the-setup) for that width. Let $p$ be the probability on **one prospective L0 proposal** of a passing response for which no compression route in that table applies. No early moment test is included in $p$.

For early row $x$, inspect the 42 root columns whose entire sequence of six response digits is contained in that row. Mark the row if at least one of those columns has a nonzero entry. The 57 relevant rows are 0 and 4 through 59. A row left unmarked may still be nonzero. [Why the test works](witness.md#one-active-column-suffices) gives a separate bound for the risk that a marked row vanishes.

The result is $\Pr[J\land H]\le B+1.009p$ with $B$ from the table. If $p\le 2^{-46}$ the existing reserve covers it and $B$ alone suffices.

| Input information available before sampling | $B$ with halves | $B$ with 23-coordinate windows |
|---|---:|---:|
| All 57 rows marked | 0.9116% | 0.9577% |
| At most one unmarked | 0.9353% | 0.9823% |
| At most two unmarked | 0.9691% | 1.0173% |
| At most three unmarked | 1.0192% | 1.0692% |
| Only the guaranteed 24 marked rows in the tail | 3.6522% | 3.7900% |

The last line follows from the root hypotheses alone for **the moment calculation**. The compression charge still applies. The [enumeration](profiles.log) uses the same missing rows across all 512 positions. With halves, 29,050 of 29,260 possible triples also give a ceiling below 1%. This counts choices of omitted rows, with no distributional assumption on witnesses.

For the [explicit family](witness.md#an-input-family-with-equal-rows) of ranks 1,003 to 1,024 the compression charge fits the reserve for every fixed ordinary query. The construction forces identical nonzero pairs in every layout, including when two specified rows are deleted. The L0 response always passes the coefficient test. The [nine reconstructions](history.log) check the claimed structure with the pinned masks. Their counts are separate from the probabilistic proof.

## Proof and checks

* [Separating the two sides](kernel.md) uses an auxiliary three-point distribution to bound a Fourier sum. These three-point variables exist only inside the proof. The signs and supports in the prover are unchanged.
* [The high contribution](kernel.md#keeping-whole-blocks-together) prices each block in the group that holds its mask. This also corrects an earlier allocation of the second cell of block 15. The [24 checks](controls.log) preserve the previously reported ceilings.
* [Twenty Lean theorems](PairedLaw.lean) include the exponential bounds, the finite Fourier identity for an arbitrary product of weighted sums, the signed average, the collision interpolation, and the one-mask implication. The full probability argument is written mathematics with executable checks. [Axiom report](axioms.log).

Run `bash pairedlaw/replay.sh` from the research archive. This checks the new Lean statements and axiom list, recomputes the moment, layout and probability tables, and rebuilds the nine examples before replaying the underlying calculations. It uses Lean 4.36 and a built Mathlib package tree. Set `MATHLIB_PACKAGES` to the package directory if needed.

The next obstruction is the probability of a costly correction on an arbitrary root. Lower root ranks, the distribution after successful L3 selection, L4 and the concrete seeded implementation also remain open.

## Literature

The [IACR Graphify log](graph.json) records five matches with queries, frozen page links, paper identifiers and PDF hashes. Two ideas were useful in constructing the argument.

* [Gram Moments and Pairwise Mixing of AES](https://eprint.iacr.org/2026/2304), [page 57](http://192.168.1.112:8765/v1/papers/2026/2304/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=57), separates fourth moments of a one-sided Fourier transform. Here the useful objects are separate moments of the two sides after introducing the auxiliary variables. No constants from that analysis are used.
* [Verified Foundations for Differential Privacy](https://eprint.iacr.org/2024/2040), [page 18](http://192.168.1.112:8765/v1/papers/2024/2040/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18), gives an example of isolating a Fourier estimate in Lean. Here the finite kernel makes the factorization an exact identity. The auxiliary law has only three atoms, so we need no summation formula or Gaussian approximation.

I also considered the difference of two Poisson variables used in the [Skellam mechanism](https://arxiv.org/abs/2110.04995). The finite inequality in [gateLower](PairedLaw.lean) gave the comparison directly.
