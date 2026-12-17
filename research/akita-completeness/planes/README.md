# Block 15 with all six digit positions occupied

The [73,231-byte direct fp32 profile](../refs/schedule-catalog.tsv#L94) is unchanged. These results extend the class of fixed honest roots for which the ten outputs at the opening boundary in L3 have a proved energy estimate. They use ideal paged setup, fresh proposals and the existing first-passing rule. The input and query are independent of setup and coins. No new randomness is transmitted.

## What is covered

The [previous test](../coincident/activation.md#applying-the-result-to-block-15) relied on at most one occupied digit position in the selected six. The new test allows all six to be occupied. Look at the earlier root images actually read on the projected setup addresses. Depending on the output row, there are at most 16 relevant root rows. A linear constraint can force all six response digits to be determined by the lowest one or two on a bad event. This allows a joint probability estimate even when revealing every root image would determine the early readout completely.

* [Projection](projection.md) gives the root-only address and rank conditions in each CRT field. The table below assumes the applicable conditions on every output row. A rank number by itself does not certify an input.
* [Counting](counting.md) treats mixed coefficients jointly. It uses an integer lattice for arbitrary polynomial entries, a chain argument for two reported digits and an exact upper-tail law for signed unit monomials.
* [Independent later images](later.md) cover full local rank even without matching rows. The eleven digits recombine to raw coefficient equations. Three groups of eight independent earlier images suffice, or two groups if the corresponding opening entries vanish.
* [Matching rows](paired.md) gives a different sufficient condition even when the local span fills all six slots. A difference at two addresses removes the eight earlier compression products.

Here $J$ means reaching L3. The energy column bounds $\Pr[J\land E_{136}>5958000]$, where the designated images are the earlier 126 plus ten in block 15. The added cost is an upper bound on the extra probability charged to the prior block calculation, in parts per billion.

| Sufficient case | Added cost below | Energy probability below |
|---|---:|---:|
| Common rank test, one low digit, 728 arbitrary nonzero entries | 482 | $2^{-20}$ |
| Local tests, one low digit, 781 arbitrary nonzero entries | 301 | $2^{-21}$ |
| Local tests, two low digits, 956 monomials on one stride | 301 | $2^{-21}$ |
| Local tests, two low digits, 1,016 monomials on one stride | 76 | $2^{-23}$ |
| Rank up to five with the high digits removed, all nonzero entries signed unit monomials, 956 on one stride | 306 | $2^{-21}$ |
| Same high-digit case with 1,016 on one stride | 81 | $2^{-23}$ |
| Matching rows in all ten strips | 1 | $2^{-89}$ |
| Independent later images with the required address conditions | 1 | $2^{-89}$ |

The counts refer to the selected column. The [full transfer](transfer.log) also covers short divisibility tests. The [general partition](../fifteen/argument.md#result) for a certified root leaves 20 block losses and a 64 parts-per-million allowance. The special partitions, with their own additional hypotheses, leave five losses and a 114 parts-per-million allowance. These are terms in an upper bound that still includes unknown probabilities.

## Checks

[Planes.lean](Planes.lean) has 24 audited lemmas on digit recovery, ranks, the lattice count, joint probability sums, sign chains, high digits, cancellation and polynomial spans. The [audit](axioms.log) uses only standard axioms. The proofs of how these lemmas fit the protocol, the chain partitions and some probability arguments are written out separately. There is no Lean theorem yet for the entire stated probability bound.

[The two exact calculations](independent.log) cover 525,825 pairs of odd and even counts in 653 rectangles. A second computation uses direct convolution to verify all 4,097 coefficients of the three-digit comparison law. The checks also cover 12,883 small or structured sign distributions, the equality cases for the chain interval, and the rank cost sums. The [later-image check](later.log) also counts all pairs of ordinary functionals in two small fields and verifies two full-size root examples without matching addresses. The test files record exact integers.

[Three reconstructions](history.log) use the [corrected archived model](../reference/model.py). All have 1,024 active rows and rank seven on columns 38 and 228 through 233. The global root images determine the early readout in every case. The [generator](root.py) checks the input digits and whether the original 128-bit mask family admits each L0 mask. The rank-two and rank-six fixtures deliberately align the sign at position zero, so all six actual response planes are nonzero. The rank-five fixture uses the original masks. These are constructed tests of the algebra, with no estimate of the probability of those particular transcripts.

For the rank-two and rank-five tests, [history.cpp](history.cpp) reconstructs the earlier images, digit encodings and packed block source. It checks one separate variation per output row. The 5,120 projected B0 pieces across the tests are preserved for each fixture while both CRT components of the relevant early image vary. Some unprojected root images necessarily change. For rank six, [paired.hpp](paired.hpp) checks one simultaneous variation preserving the whole earlier observation set while changing every output row. The [analysis](paired.md#replay-with-all-six-slots-independent) explains why that example needs a different argument.

Run from the fork with the Lean 4.36.0 Mathlib cache present.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/planes/replay.sh
~~~

## Literature

[The IACR Graphify record](graph.json) preserves the frozen evidence URLs, claim identifiers and hashes of the seven PDFs checked. The indexed links use the private library.

* [Revisiting the Constant-sum Winternitz One-time Signature with Applications to SPHINCS+ and XMSS](https://eprint.iacr.org/2023/850), [indexed page 9](http://192.168.1.112:8765/v1/papers/2023/850/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). Theorem 4 constructs chains through the middle layer of a product of integer intervals. Splitting by parity before recombining the chains gives the modulo-64 count here.
* [Tight Constants in Talagrand's Boolean Convolution Inequality](https://eprint.iacr.org/2026/2032), [indexed page 39](http://192.168.1.112:8765/v1/papers/2026/2032/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=39). Lemma 5.3 relates concentration to antichains. The unequal sign magnitudes and dependent target choices here require a separate weighted argument.
* [Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs](https://eprint.iacr.org/2017/523), [indexed page 5](http://192.168.1.112:8765/v1/papers/2017/523/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Corollary 1.2 applies with degree 2,048, two factors and $q\equiv5\bmod8$. We only need the two-factor case, where digit injectivity has a short sum-of-squares proof.
* [A note on short invertible ring elements and applications to cyclotomic and trinomials number fields](https://eprint.iacr.org/2019/1200), [indexed page 4](http://192.168.1.112:8765/v1/papers/2019/1200/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). Theorem 2 gives a more general short-element criterion. The concrete two-factor inequality suffices in this calculation.
* [Thorns in Polynomial Convolution: Correlation, Large Deviations, and Applications](https://eprint.iacr.org/2026/1022), [indexed page 8](http://192.168.1.112:8765/v1/papers/2026/1022/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=8) and [A Critique on Average-Case Noise Analysis in RLWE-Based Homomorphic Encryption](https://eprint.iacr.org/2025/1036), [indexed page 4](http://192.168.1.112:8765/v1/papers/2025/1036/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). Both quantify problems with treating coefficients of polynomial products as independent in their respective models. Our monomial calculation needs disjoint sign labels. The arbitrary-polynomial calculation instead uses a lattice of possible sums.
* [Orthus: Practical Sublinear Batch-Verification of Lattice Relations from Standard Assumptions](https://eprint.iacr.org/2026/398), [indexed page 47](http://192.168.1.112:8765/v1/papers/2026/398/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=47). The cited anti-concentration calculation uses independent entries with a particular three-point law. The fixed-weight mask has a different law, so that estimate is inapplicable.

## Weighted assessment

My estimate is **66/100**, up from [65/100](../coincident/README.md#weighted-assessment). I added one point for controlling which earlier observations must be exposed under shared setup. This gives 23/30 for setup reuse. The other scores stay at 8/10 for the target and schedule, 14/15 for one fold, 15/25 for recursive distribution, 4/15 for total abort and 2/5 for end-to-end verification. This is a judgment about remaining difficulty, with no claim that 66 percent of inputs are covered.

The guarantee for every fixed honest root still covers 126 images. A concrete next case has full local rank and no matching rows, with the later root images confined to a proper subspace. The next question is how much of the eight-product count survives after restricting the linear map to that subspace. The residual response probability, remaining image losses, selection through L4 and final abort bound are still open. The general goal in [Akita, Appendix K, equation (340)](https://opencryptology.org/2026/1983/text) remains open.
