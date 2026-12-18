# Response blocks and the last six images

The proof remains **73,231 bytes** on the [30-variable direct fp32 route](../refs/schedule-catalog.tsv#L94). All changes concern the analysis. They leave the masks, caps, wire data and 4,096 attempts unchanged. The main objective, rigorous completeness for arbitrary honest witnesses, is still open.

## Results

The [general L3 inequality](prices.md#an-improvement-for-every-fixed-honest-input) lowers the known additive allowance from **61 to 31 per million**. This applies to every fixed admitted root and query under the ideal experiment. It keeps the same high-score event and the same 21 unknown expectations. A higher fee on just the parts with established comparisons halves their exponential cost. Raising the fee one more step spoils the bound on exhausting 4,096 attempts.

The [response argument](response.md) covers all 40 images of blocks 6 through 9 under the stated root conditions. The [last block](boundary.md) adds six more under a separate root condition. The guaranteed count for arbitrary roots stays at 126. With these tests and the [spanning and activity hypotheses](prices.md#the-spanning-class), 296 of the 300 images have comparisons. This includes some rank-one and rank-two inputs.

In that class the probability of reaching L3 and exhausting the attempts is bounded by
$$
                   \Pr[J\land R_{296}>500000000]+2/10^6.
$$
The score keeps the actual energies of the four remaining images. The probability on the right is unknown. A [second bound](prices.md#justification-of-the-two-score-tests) can also use the score with every image replaced when a further rank test holds. That rank test can fail even on dense honest roots. Neither allowance is an overall failure rate.

| Conditions | Compared images | Energy threshold | Upper bound for exceeding it jointly with reaching L3 |
|---|---:|---:|---:|
| [Earlier universal result](../foldlaw/README.md) | 126 | 5,531,000 | $2^{-90}$ |
| Response and six-output tests | 172 | 7,504,000 | $2^{-89}$ |
| Spanning class | 296 | 12,648,000 | $2^{-77}$ |
| Spanning class, event also requires $G$ | 300 | 12,840,000 | $2^{-77}$ |

The thresholds differ. [The calculations](prices.md#energy-bounds) sum tail probabilities for separate parts. They do not combine the observations into one independent sample.

## Reconstructed examples

[Each fixture](fixture.py) is a $1024\times2560$ root of nonzero constant digit polynomials. Each digit has magnitude at most two, so recombining five of them has magnitude below $q/2$. In each example the column at 2559 equals each column below 1408. The repair and activity tests follow directly.

* **Separate.** Each row $i$ is all ones with a unit added at $1408+i$. Subtracting column 2559 from these columns gives the identity, so the full vector of T0 images is uniform. All four chosen anchors are outside the required observation sets.
* **Two.** Each row is all ones with a unit added at 1408 exactly when $i\bmod128\ge59$. The two forms are independent, since the coefficient of entry 1408 differs and the others agree. Each chosen anchor uses the second form, while each tested compression input uses the first. The query makes the ordinary opening zero.
* **Repeat.** Every row in band $d$ is constant with weight $(-1,1,2)_{d\bmod3}$. All T0 images depend on the same sum. Every tested position has an exact match in position 59, so the repeated-input proof applies.

[The C++ reconstruction](history.cpp) checks the physical low and middle planes against the packed response and changes one mask sign locally. Subtracting the two responses modulo 256 recovers all 83,968 tested coefficients per example. It also checks the boundary of the T1 digits and the addresses affected by the two final T1 images in B1. The [recorded values](history.log) are single proposal histories using the corrected archived model.

| Root | Energy of blocks 6–9 | Last six in block 29 | First pair | Second pair | Further rank test |
|---|---:|---:|---:|---:|---|
| Separate | 1,546,787 | 231,690 | 80,358 | 77,232 | Undetermined |
| Two | 1,549,574 | 232,917 | 77,753 | 76,674 | Fails, row 108 repeats 97 |
| Repeat | 1,534,293 | 227,063 | 78,326 | 79,789 | Fails, row 108 repeats 75 |

## Verification

From a checkout with the Lean 4.36.0 Mathlib cache available, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/response/replay.sh
~~~

* [Ordinary.lean](Ordinary.lean) proves 15 [supporting results](axioms.log) with standard axioms. They include the ordinary-product dimension bound, cancellation for two mask draws, the expectation step, the fee sum and the two-score implication. The full protocol instantiation remains a written argument.
* [The layout check](layout.log) verifies the digit counts, addresses, list sizes and rank budgets. [Finite controls](controls.log) test 1,250 small ordinary products, a cyclic variant, conditional distributions and repeated-mask collisions.
* [The price calculation](prices.log) recomputes the old result, the new fees, exponent alternatives, the retry powers and energy estimates with integer and rational bounds. The research files remain separate from the ArkLib library. No independent reviewer has checked this step.

## Graphify sources

Seven queries led to [six archived selections](graph.json) with verified PDF digests. Indexed pages use the private IACR snapshot. The following ideas guided the argument.

* [A Zero Knowledge Sumcheck and its Applications](https://eprint.iacr.org/2017/305), [indexed page 21](http://192.168.1.112:8765/v1/papers/2017/305/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=21). Corollary 5.3 separates polynomial sums from a bounded set of evaluations. Here the analogous question is whether one T0 image retains its law given only the forms used in a single row test. We verify it by rank in both CRT factors.
* [The Geometry of Collusion Leakage in Inner-Product Functional Encryption](https://eprint.iacr.org/2026/2404), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2404/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Corollary 2.4 computes the conditional law on a linear fiber. This is the counting step for the anchor and for the last two pairs.
* [Rare-Event Decorrelation for Linear Tests of Low-Complexity Pseudorandom Functions](https://eprint.iacr.org/2026/2357), [indexed page 15](http://192.168.1.112:8765/v1/papers/2026/2357/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). Lemma 4.7 transfers independence through separate functions of independent linear measurements. Here the tests share measurements, so we only apply a local comparison and add expectations.
* [Seedless Condensers for Efficiently Samplable Sources](https://eprint.iacr.org/2025/1783), [indexed page 2](http://192.168.1.112:8765/v1/papers/2025/1783/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=2). The opening discussion shows why high source entropy can fail to protect outputs when an input depends on the seed. This motivates exposing the exact information that determines each list and retaining a separate repeated-input case.

## Weighted assessment

I estimate **75/100**, up from [72/100](../puncture/README.md#weighted-assessment). Shared setup rises to 29/30 for the four nonlinear response blocks and six later images. Recursive distribution rises to 16/25 for the conditional recovery under common offsets. Total rejection rises to 6/15 for the universal fee improvement and the single remaining score event in the spanning class. The target stays at 8/10, one fold at 14/15 and end-to-end verification at 2/5. These are judgments of the work remaining.

The next useful target is the probability of $R_{296}>500000000$ together with reaching L3, including the actual four early images of block 29. The two roots with repeated T1 rows are controls against assuming those rows retain independent randomness. Extending the comparison beyond the root tests and controlling later selection through L4 remain necessary.
