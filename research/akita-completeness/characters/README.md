# Joint low and middle digit estimates

The aim is honest completeness at the original [73,231-byte direct fp32 profile](../refs/schedule-catalog.tsv#L94). The masks, number of attempts, setup addresses, proof contents and verifier are unchanged. The calculation uses the ideal shared setup with a fixed admitted root and ordinary query independent of the setup and coins.

## What changed

The [earlier result](../slices/collisions.md) controlled the parity correction alone. The [new argument](law.md) controls every mixed moment involving the low energy and the carried middle energy through degree four. It compares them to the moments obtained by replacing only the low digits with independent uniform ones. The real middle distribution and the common mask are retained. The result also works with the first harmonic or its remainder in place of the full middle energy.

For the [covered roots](rows.md#experiment-and-sufficient-conditions), the probability of reaching L2 with **any** of the four tolerances violated in **any** of the 512 columns is below **0.42 parts per million**. In particular, outside this exception the absolute conditional covariance of the two energies for one fresh proposal is at most $5.002\cdot10^{-9}$. This conclusion concerns the law before L2 selection. The [application](cost.md) pays for selection separately. A small covariance alone would not control the fourth moment.

The proof needs at most six suitably placed T1 rows for any single term. The [row calculation](rows.md) treats periodic inputs, two previously difficult band examples, full late rank and a local rank condition. A [new example of rank 56 out of 1,024](rows.md#a-dense-rank-56-family-member) has no zero entries. It satisfies the local rank and spanning conditions for every fixed ordinary opening.

## What remains

Let $I$ denote arrival at the L2 search, $J$ arrival at L3 and $H$ exhausting all 4,096 L3 coefficient attempts. In the covered classes the [remaining cost](cost.md) uses the middle and high estimates and partial openings. It needs no low moment estimates. With the earlier 300-image comparisons it gives
$$
 \Pr[J\land H]\le 0.004214+\Pr[I\land D_*>0].
$$
On the broader spanning class intersected with the moment hypotheses the same form holds with 0.009193 and the maximum plan's $D_*$. Both tests omit actual T2 image values. The 1% diagnostic leaves 5,786 or 807 parts per million respectively for the remaining event. Its probability is open.

For **any fixed admitted root**, the [per-column version](cost.md#combining-both-bounds-for-an-arbitrary-fixed-root) can use the new estimate where a local rank check succeeds and retain the previous one elsewhere. The 126-image bound keeps the rounded additive allowance of 0.005112 and permits a weakly smaller failure event. The proof does not guarantee that any column qualifies on an arbitrary input.

[All seven example prefixes](source_cases.log) satisfy the remaining sufficient limits, including the new rank-56 example. They use the same reference tape. This verifies the source calculations on known inputs. It does not establish how often the limits hold, or verify the probabilistic moment event per example.

## Evidence and verification

From the archive root run **bash characters/replay.sh** for the supporting Lean results, arithmetic and negative controls. Run **bash characters/replay-cases.sh** to regenerate all seven sources and test the remaining estimates.

* [Characters.lean](Characters.lean) has [21 audited supporting theorems](axioms.log). They include complex orthogonality with bounded phase weights, the second-norm sum, the packed congruence, covariance and fourth-moment implications and the per-column comparison. The full distribution theorem is a written argument with finite checks. The end-to-end theorem remains open.
* [Row checks](row_selection.log) cover 15,360 placement choices and 924 Fourier minors. [The additional root check](late_rank.log) tests all 86 distinct requests of its selection rule and computes the matrix rank directly.
* [The numeric record](digit_law.log) includes each degree split, the outward-rounded Fourier envelopes and the final joint probability charge. [Controls](controls.log) include all 65,536 four-digit vectors, explicit binary packing rows, small support populations and a counterexample to reusing a hidden digit.
* [The cost check](prefix_cost.log) uses the earlier energy tables and a fixed rate $47/50$ for the restricted classes. [Reconstruction](replay-cases.sh) emits all rotation tables in the same raw mode. Three old cached files additionally contained spectral columns. Recomputing those in raw mode preserved the first five columns exactly. The current cost calculation uses only the first three.

## IACR Graphify

Eight queries supplied [eight passages from seven papers](graph.json). Each PDF hash matched the indexed snapshot. These are methodological connections. The estimates above were derived for the Akita layout.

* [Indistinguishability of Sum of Permutations](https://eprint.iacr.org/2026/2230), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2230/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Pulling characters through the transpose of a linear map and grouping by rank suggested distinguishing parity from higher-order labels after packing.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). The use of distinct coordinates for a bounded set of inputs suggested choosing the rows needed by each term separately.
* [Optimal Amplification via Bias-Resilient Combiners](https://eprint.iacr.org/2026/2025), [indexed page 7](http://192.168.1.112:8765/v1/papers/2026/2025/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=7). Averaging a Fourier argument with auxiliary information suggested preserving the previously revealed data in the conditional law. The prime-field result is not used as a theorem about modulus 16.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 4](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4), [indexed page 27](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=27). The exact treatment of moments of signed sums suggested collecting coefficients on repeated indices before estimating absolute values.
* [Short, Invertible Elements in Partially Splitting Cyclotomic Rings](https://eprint.iacr.org/2017/523), [indexed page 5](http://192.168.1.112:8765/v1/papers/2017/523/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Its splitting and small-element criterion is background for the unit-difference step. The proof here uses the existing short-slot lemma.
* [LatticeFold+](https://eprint.iacr.org/2025/247), [indexed page 5](http://192.168.1.112:8765/v1/papers/2025/247/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Its witness decomposition motivated checking the carry explicitly when separating the planes.
* [PikkuFold](https://eprint.iacr.org/2026/1809), [indexed page 38](http://192.168.1.112:8765/v1/papers/2026/1809/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=38). The validation experiment reports empirical rejection tradeoffs. The seven deterministic checks here serve a different purpose and do not estimate a probability.

## Weighted assessment

I estimate **82/100**, up from [80/100](../slices/README.md#weighted-assessment). I moved recursive distribution from 18 to 20 out of 25 for the joint moment bound and the local rank extension. The target remains 8/10, one fold 14/15, shared setup 29/30, rejection 9/15 and end-to-end verification 2/5. These are judgments about work remaining. They do not assign odds to the final claim.

Next, bound the probability of exceeding the [middle and high limits](cost.md#sufficient-limits-that-force-zero-charge). The high center came closest to its limit on the reference inputs. Treat it jointly with the high trace terms and the opening rank before paying for failures across columns. The L4 extension is still outstanding.
