# A full energy range for L3 and a parity estimate over setups

The [direct fp32 proof](../refs/schedule-catalog.tsv#L94) still uses 73,231 bytes. The challenge distribution, shared setup, opening points, nonce budgets and proof format stay fixed. This analysis concerns a fixed admitted root and ordinary query independent of the ideal setup and coins.

## What this establishes

**Every admitted input.** The [new prefix calculation](cost.md) covers the maximum possible energy of every retained T2 cell. For $I$ denoting arrival at the L2 search, $J$ arrival at L3 and $H$ exhaustion of its 4,096 coefficient attempts, it gives
$$
 \Pr[J\land H]\le0.005112+\Pr[I\land T+D>400000000000].
$$
$T$ uses means for 126 designated images and actual costs for the other 174. $D$ pays for excesses in earlier estimates of each column. The remaining probability is unknown. A sufficient alternative for the 1% L3 diagnostic now uses a clipped positive excess with sixth norm at most 66 billion and a 0.9% floor. The [earlier target](../unseen/cost.md) used 27 billion and also needed a cutoff estimate. Prices and the excess statistic changed, so the ratio of the two thresholds is not a reduction in failure probability.

**Inputs satisfying the [spanning conditions](../response/prices.md#the-spanning-class).** The [maximum plan](cost.md#prices) assigns the last four images their worst possible energies. This lets the earlier test ignore all actual T2 values even outside the earlier 300-image classes. It gives $0.009927+\Pr[I\land D>2141556560]$. It leaves little margin. When the [300 comparisons](../unseen/argument.md) apply, use the less restrictive $0.005130+\Pr[I\land D>23588061040]$ with that plan's own $D$.

**A probability over earlier honest folds.** The [collision argument](collisions.md) bounds the chance of reaching L2 with the low parity fourth moment above 134,000 in any of the 512 pairs. This is a bound on a random property of the prefix itself. It permits a reduction of 200 in the center of each column, with an explicit second-moment charge.

| Root condition for the parity result | Probability at most |
|---|---:|
| Periodic family with the stated rank | $6.49\cdot10^{-12}$ |
| Full row rank on late columns in both factors | $4.54\cdot10^{-18}$ |
| Two types or repeated bands as specified | $3.17\cdot10^{-24}$ |

This result uses the same masks on both cells, allows the rest of the setup to depend on the selected images and leaves the ordinary opening arbitrary. The other terms of $D$ are still open. In particular these probabilities are **not** L3 failure probabilities.

## Six deterministic replays

The [direct calculation](examples.log) uses the [transition test](support.md#the-parity-correction) and every actual T2 value. Its largest upper bound fell from 0.7574% to 0.4435%. Each of the six prefixes passes both the 400 billion general test and the 505 billion maximum plan. They share a reference tape. They give no estimate of the frequency of passing prefixes.

| Input | Minimum pair transitions | Minimum four-index transitions | Conditional upper bound on reaching and exhausting L3 |
|---|---:|---:|---:|
| Separate | 1,192 | 800 | 0.4389% |
| Two types | 1,108 | 728 | 0.4382% |
| Repeated bands | 1,176 | 792 | 0.4311% |
| Constant | 1,220 | 832 | 0.4283% |
| Alternating | 1,284 | 824 | 0.4398% |
| Field | 1,272 | 864 | 0.4435% |

## Reproduction and scope of verification

From the archive root run **bash slices/replay.sh** for Lean, the signed-tail table, exact comparisons and probability calculations. Run **bash slices/replay-cases.sh** for the six reconstructions in a temporary directory.

* [Slices.lean](Slices.lean) and its [axiom list](axioms.log) cover 27 supporting results. Examples include the convex comparison from the hinge tests, the parity shift, character cancellation and collisions, recovery from a nonzero functional and the price discount. The finite tables, interpretation of the physical schedule, rank and conditional probability arguments are outside this Lean proof.
* [The support calculation](support.md) checks 338,580 shifts and 8,001 row comparisons. A simpler tail comparison fails. [The price calculation](prices_full.log) checks 11,073,984 inequalities via a second construction of the convex hull.
* [Collision checks](collisions.log) include all 129 binary valuations, both setup repair offsets, all five starting rows, the support difference formula on small populations and a negative control for treating reused logical inputs as independent. The rank bounds are written arguments with arithmetic and layout checks.
* [Reconstruction](reconstruct.sh) verifies earlier input hashes, regenerates source estimates, computes minimum transition counts and compares the resulting charges. No new setup sampling or protocol change is involved.

## IACR Graphify

Eight queries supplied [seven selected passages in six papers](graph.json). The local PDFs matched the snapshot hashes. The following connections were useful in choosing estimates. The numerical results above were derived for this schedule.

* [Mechanized Proofs of ORAM Correctness, Security, and Failure Bounds](https://eprint.iacr.org/2026/2321), [indexed page 3](http://192.168.1.112:8765/v1/papers/2026/2321/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). The use of dependence properties for a particular sampler suggested checking the exact cost comparison against the colex sampler.
* [Hachi, Lemma 6](https://eprint.iacr.org/2026/156), [indexed page 13](http://192.168.1.112:8765/v1/papers/2026/156/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13). The sum and difference packing helped identify which physical bits coincide modulo two.
* [Tail-Hammer](https://eprint.iacr.org/2026/1101), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/1101/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). Its distinction between different tail objectives helped separate conditional rejection on one proposal from exhausting a search.
* [On the Expected Number of Iterations in ML-DSA Signing](https://eprint.iacr.org/2026/2456), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/2456/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9), [indexed page 11](http://192.168.1.112:8765/v1/papers/2026/2456/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=11). The qualifications on independence and conditioning are relevant when combining rejection events. Here all column costs are added before selection.
* [One More A](https://eprint.iacr.org/2026/1996), [indexed page 12](http://192.168.1.112:8765/v1/papers/2026/1996/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=12). Exposing one support at a time and retaining the smaller valid bound motivated testing only selected blocks for each output pair.
* [Akita, Lemma K.6](https://eprint.iacr.org/2026/1983), [indexed page 165](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=165). The conditional squared-norm calculation is the reference for keeping the pass probability separate from the fresh-draw moments.

## Weighted assessment

I estimate **80/100** against the [previous 78/100](../unseen/README.md#weighted-assessment). I moved recursive distribution from 17 to 18 out of 25 for the parity estimate over honest setups, and rejection from 8 to 9 out of 15 for removing the retained cutoff. The target stays at 8/10, one fold at 14/15, shared setup at 29/30 and end-to-end verification at 2/5. This is an estimate of remaining research work. It does not measure confidence that the final claim holds.

The next question is whether the same limited exposure of T1 rows controls the nonzero low and middle frequencies in the [mixed moments](../score/digits.md). Those use carries and signs that disappear modulo two. The distribution of the combined excess for arbitrary roots and the L4 argument still prevent an end-to-end completeness claim.
