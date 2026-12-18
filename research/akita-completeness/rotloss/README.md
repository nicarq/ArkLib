# One remaining trace event on restricted inputs

The [direct fp32 proof](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. This analysis concerns honest executions with the same parameters, transcript, setup reuse, verifier and attempt limits. The root and ordinary query are fixed before the ideal setup and oracle draws.

## Main result

The [previous estimate](../shortspan/README.md) charged a failure whenever either of two rotation tests failed. We can now average the cost of the middle digit over earlier honest draws. On the classes below, only the high-energy trace remains.

Let $I$ mean reaching L2 search, $J$ reaching L3 and $H$ exhausting all 4,096 L3 coefficient attempts. Let $T_{\max}$ be the largest weighted Gram trace among the 512 physical pairs in the L2 input. The [new calculation](prices.md) gives
$$
 \Pr[J\land H]\le 0.009499+\Pr[I\land T_{\max}>58\,701\,704\,127\,368].
$$
For the 1% diagnostic this leaves **501 parts per million** for the trace event. [Three other thresholds](prices.md#statement) trade a stricter trace test for a smaller fixed allowance. The total probability is unknown.

This statement applies to the following subsets of the [previous 300-image classes](../unseen/argument.md#claim-and-scope).

* Periodic matrices with the earlier ranks and four active anchors, when active column residues modulo five lie in two cyclically adjacent positions. This includes the constant and alternating examples. The original witness can be dense.
* The repeated-band matrix with any fixed ordinary query, and the two-type matrix with $E_0=0$.

For other periodic inputs under the original 300-image hypotheses, the [conditional rule](prices.md#when-the-early-rank-is-low) keeps the same allowance. Add to the trace exception the **intersection** of an early response rank below eight and a signed pair minimum below 8.3. The previous bound remains available with its own exception and smaller allowance. The formulas do not order the two total probabilities.

## What changed

1. [Select twelve blocks](rows.md) of T1 digits for each middle column. In one family the seven early blocks draw from just three row templates. The proof preserves these repetitions and the exceptional offset at row 33.
2. [Average the Fourier terms](average.md) of degrees two and four. Count how many times a raw digit enters each product. The resulting second norms over earlier histories are at most 117, 244,000 and 67 for the noncancelling pair sum, noncancelling fourth-order sum and remaining low frequencies respectively.
3. [Combine the costs](prices.md) using Hölder on the varying response cost, the T2 price and the reciprocal of the remaining budget. This keeps their dependence on the shared setup. A large term can contribute according to its size without forcing a whole-prefix failure.

The next question is the upper tail of $T_{\max}$ after earlier nonce selection. A useful decomposition separates the squared row norms from the nonzero-lag autocorrelations and cross-cell correlations. The latter retain shared setup dependencies. Extending the result to arbitrary roots, including the separate and rank-56 inputs, and then through L4 remains open.

## Verification

From the archive root run **bash rotloss/replay.sh** for Lean and arithmetic, then **bash rotloss/replay-cases.sh** for the source reconstructions. The probability proof is written with finite checks. The [17 supporting Lean lemmas](Rotation.lean) use [standard axioms](axioms.log) and do not mechanize the full result.

* [Layout](layout.log) covers every cell pair. [Independent controls](controls.log) include 18,200 rotation tests over a smaller field, degenerate triples, explicit digit sums and repeated-input comparisons.
* [Site bounds](averages.log) include 219 comparisons. [Prices](prices.log) include all four choices of threshold, 44,554,279 scalar inequalities and the low-rank fallback check.
* [Source reconstruction](cases.log) found response dimension 14 in both factors on the recorded constant, alternating and field draws. The repeated and two-type examples have three and four distinct early rows, with the predicted difference at row 33 in the latter. All seven recorded maximum traces lie below the smallest threshold. The examples share a tape. These checks cannot establish a probability or extend a root hypothesis to other draws.

## IACR Graphify

Seven queries yielded [nine passages in seven papers](graph.json). The downloaded PDFs match the snapshot hashes. The papers suggest methods or identify assumptions to check. The numerical estimates here are specific to Akita.

* [LEASH: When LaBRADOR’s Guarantees Go Astray](https://eprint.iacr.org/2026/2898), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). The deterministic next-layer bound and separate folding probability suggested treating the trace cutoff and the average moment cost separately. Its mask parameters differ from this profile.
* [A Primer on Dependency in Polynomial Product: Identify, Exploit, and Trim](https://eprint.iacr.org/2026/802), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/802/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/802/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). The autocorrelation identity and discussion of dependent product tails motivated retaining shared row products, even when pairwise covariances vanish.
* [Thorns in Polynomial Convolution: Correlation, Large Deviations, and Applications](https://eprint.iacr.org/2026/1022), [indexed page 17](http://192.168.1.112:8765/v1/papers/2026/1022/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17). The large-deviation analysis for Gaussian convolutions motivates checking individual spectral directions. The Gaussian limit does not apply directly to these digits.
* [Matrix Hoeffding and Bernstein Bounds with Sharp Constants for Markov Chains](https://eprint.iacr.org/2026/1719), [indexed page 3](http://192.168.1.112:8765/v1/papers/2026/1719/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). The independent-sample comparison clarified why an independence argument across all rows would require a separate justification.
* [LatPRE: Compact Lattice-Based Proxy Re-Encryption with Security against Honest Re-Encryption Attacks](https://eprint.iacr.org/2026/2964), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/2964/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). The Fourier reduction motivates checking rotation rank by frequency. Here the check uses fifteenth roots over a finite field and two CRT factors.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 4](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). The treatment of linear combinations of signed variables suggested keeping the actual digit law when checking the site averages.
* [(Balanced) Boolean Functions on 375 Variables with Nonlinearity Exceeding the Patterson-Wiedemann Direct-Sum Bound](https://eprint.iacr.org/2026/2680), [indexed page 16](http://192.168.1.112:8765/v1/papers/2026/2680/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16). The simultaneous Walsh bounds for sampling without replacement motivated comparing a simultaneous minimum with an average over the frequencies the proof uses.

## Weighted assessment

My estimate is **85/100**, up from [84/100](../shortspan/README.md#weighted-assessment). Rejection moves to 11/15 for removing the signed test on the stated inputs. I keep recursive distribution at 21/25 until the trace probability is bounded. The other weights stay at 8/10 for the target, 14/15 for one fold, 29/30 for setup reuse and 2/5 for end-to-end verification. These weights are a judgment about remaining work.
