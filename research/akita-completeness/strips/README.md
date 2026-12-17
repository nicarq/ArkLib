# Opposite signs and identical later rows

Two further sufficient tests cover the [two cases left open by the previous scalar checker](../defect/README.md#reproducing-the-examples). Both keep the [30-variable direct fp32 schedule](../refs/schedule-catalog.tsv#L94) at **73,231 bytes**. Neither test runs inside the protocol.

## What the tests establish

Fix an admitted honest root and an ordinary query independently of the ideal setup and the fresh proposals. Apply the existing first-passing rule. Write $J$ for reaching L3, and $E_{136}$ for the energy of the [126 designated images](../foldlaw/README.md) plus the ten T2 images in block 15. For a root satisfying either set of conditions, the written argument and [exact checks](bounds.log) give
$$
             \Pr[J\land E_{136}>5{,}958{,}000]<2^{-89}.
$$
This leaves the [existing loss terms and allowances](../fifteen/argument.md#result) in place. The universal count remains 126. We have no estimate of the fraction of honest roots that pass these tests. The joint bound does not establish the heuristic conditional on every history in [Akita, Appendix K, equation (340)](https://opencryptology.org/2026/1983/text).

| Test | Main requirement | What it permits |
|---|---|---|
| [Opposite signs](sign.md) | Seven removable product directions, a usable pair $Z,-Z$ spanning the missing direction, and two eligible addresses per output | Arbitrary early band matrices subject to the support conditions and arbitrary fixed ordinary openings |
| [Interpolation within and across rows](within.md) | Early matrices recoverable at the indicated offsets and an anchor disjoint from the other four early supports | Identical or zero later rows, with all five early response rows allowed to be active |

The sign calculation uses a different property of carries than the previous unequal-ratio calculation. Recovering the original word from a sign pair fails frequently. Instead the proof bounds the dimension of the remaining constraints. It eliminates the fixed openings with degree-seven polynomial relations, then bounds how much the resulting space must grow under 248 ordinary shifts. Outside an exceptional event, at most 55 field coordinates per piece remain. Two addresses then suffice.

The other test cancels all eight compression products after recombining the digits. It can use additional positions in the same output row or borrow them from other rows in a [fixed order](within.md#borrowing-positions-from-other-rows). [Treating five rows as a group](within.md#treating-the-first-five-rows-as-a-group) extends this to an example with eleven independent early matrix patterns. The nonzero early images there enter as known translations, with their shared dependence preserved by conditioning on only those four images.

## Verification

* The [Lean file](Strips.lean) and [axiom audit](axioms.log) cover 21 declarations. In particular, [alternatives](Strips.lean#L156) proves the main polynomial growth alternatives and [biasedGrid](Strips.lean#L234) bounds the number of digit choices under an affine constraint. Only standard axioms appear. The protocol reduction and full probability argument remain partly on paper.
* The [root checker](layout.py) certifies both earlier controls and a third example with five active early rows. A separate routine verifies every interpolation weight and address. [The controls](layout.log) reject six damaged schedules. A change in the early coefficients defeats all ten same-row tests while retaining the sign certificate. A further example with seven independent early matrix patterns needs the ordered extension. The checker rejects an unsupported change in its order. Three further examples pass the group test. The checker rejects a group member with only four targets. A [separate enumeration](groups.log) tries all 56 eligible groups on five inputs and finds four valid orders for the eleven-dimensional example.
* [Four reconstructed proposals](history.log) use the archived, radix-corrected model. The sign example checks 22,528 digit sums and 2,919 carries. The five-image example checks 33 combinations of chunks, all 264 raw cancellations and the nonzero fixed translations. All 2,904 individual digit differences were nonzero. The ordered example adds 304 cancellations on 38 targets while all 3,344 individual digit differences are nonzero. The grouped example verifies another 344 cancellations on 43 targets with 3,784 nonzero digit differences. The lane-zero signs are chosen to exercise the digit positions. These are algebraic tests on constructed inputs.
* The [polynomial checker](polynomials.py) compares direct ranks and common-divisor counts in 7,942 small cases. On the sign replay the remaining dimensions were seven for the archived opening, zero for a dense synthetic opening and seven for a constructed opening using all 32 independent shift blocks. [The log](polynomials.log) includes two negative controls. These measurements do not enter the probability estimate.

From the local fork root with the Lean 4.36.0 Mathlib cache present, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/strips/replay.sh
~~~

## Literature

The [IACR Graphify record](graph.json) gives the original queries, claim identifiers, graph snapshot and verified hashes for nine PDFs. Indexed page links need access to the local library. These papers suggested ways to organize the argument. The numerical estimates above are derived here.

* [Graph-based Asynchrony with Quasilinear Complexity for Any Linear Verifiable Secret Sharing Scheme](https://eprint.iacr.org/2026/553), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/553/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Definition 1 recalls linear reconstruction from a code. [Hao et al., Claim 1](https://arxiv.org/pdf/1601.05595#page=5) relates local repair to a dual codeword. Here one linear relation must work on all eight rows at a fixed chunk offset.
* [TensorSwitch: Nearly Optimal Polynomial Commitments from Tensor Codes](https://eprint.iacr.org/2025/2065), [indexed page 32](http://192.168.1.112:8765/v1/papers/2025/2065/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=32). The column step separates recovery of one part of a tensor code from the rest. Our test uses exact recovery on flattened matrices.
* [ReedWeave: Faster Reed-Solomon Polynomial Commitments from Interleaving and Folding](https://eprint.iacr.org/2026/2147), [indexed page 3](http://192.168.1.112:8765/v1/papers/2026/2147/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3) and [Interleaving Stability for Mutual Correlated Agreement and Curve Decodability](https://eprint.iacr.org/2026/891), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/891/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). Interleaved encoding and shared combinations motivated using a common coefficient list over many coordinates. The latter theorem concerns agreement on codewords. We require exact identities of root rows.
* [Advances in Reed-Solomon Code-Based Masking and Application to ML-KEM](https://eprint.iacr.org/2023/1220), [indexed page 12](http://192.168.1.112:8765/v1/papers/2023/1220/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=12) and [Polynomial IOPs for Linear Algebra Relations](https://eprint.iacr.org/2020/1022), [indexed page 3](http://192.168.1.112:8765/v1/papers/2020/1022/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). Retaining higher degrees during polynomial operations and working in the coefficient basis are useful here. We account for the extra seven degrees by reducing the allowed test degree from 255 to 248.
* [Cyclo: Lightweight Lattice-based Folding via Partial Range Checks](https://eprint.iacr.org/2026/359), [indexed page 10](http://192.168.1.112:8765/v1/papers/2026/359/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10), [PikkuFold: Efficient Folding in a Few Kilobytes](https://eprint.iacr.org/2026/1809), [indexed page 13](http://192.168.1.112:8765/v1/papers/2026/1809/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13) and [Improving LatticeFold+ with ℓ2-norm Checks](https://eprint.iacr.org/2026/721), [indexed page 8](http://192.168.1.112:8765/v1/papers/2026/721/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=8). The papers treat accumulator growth or separate one projected instance in their own folding rules. Importing those rules would change the experiment. Here only the analysis separates the target image from the remaining four.

## Weighted assessment

My estimate is **68/100**, up from [67/100](../defect/README.md#weighted-assessment). I assign shared setup 25/30 because both previous negative controls now have sufficient tests, including cases with all five early images nonzero. The target stays at 8/10, one fold at 14/15, the recursive distribution at 15/25, total rejection at 4/15 and end-to-end verification at 2/5. This is a judgment of remaining difficulty.

In the twelve-dimensional control, every one of the 56 eligible groups fails the first step. This tests one input and one method. It places no universal limit on the number of directions the method can handle. Allowing a small residual in a matrix identity would combine the two approaches. The probability of exceeding the residual L3 response cutoff, the other image losses, L4 selection and total rejection for arbitrary honest inputs are still open.
