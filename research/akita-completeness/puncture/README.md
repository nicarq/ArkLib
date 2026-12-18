# Two weights at full opening cost

The original 30-variable direct fp32 experiment still uses **73,231 bytes**. For roots satisfying the [address, anchor and rank tests](argument.md#tests-on-the-root), the block 15 estimate now permits **every fixed ordinary query independent of setup and proposal randomness**. In the case with eight local bands and one extra root direction on the strip, it suffices that two helper images are distinct nonzero scalar multiples of one uniform image. The other six may have arbitrary dependencies. Two jointly uniform images also suffice. The [five-class test](five.md) handles the earlier rank-three example using opposite signs and doubling.

Two consequences apply jointly with reaching L3. Probabilities average over the shared ideal setup and the actual first-passing draws.

* The chance that the ten extra images exceed energy 427,000 is below $2^{-94}$. Together with the previous 126 images, the chance that the designated 136 images exceed 5,958,000 is below $2^{-89}$. See the [energy calculation](energy.md).
* Block 15 contributes less than **43 per million** to the general [L3 rejection bound](loss.md). Its additive allowance is now 104 per million including the earlier 61. Twenty further block expectations and a joint high-energy event remain in that bound. These numbers alone give no overall rejection rate.

## Why the opening condition disappears

A failed test of joint uniformity on at most 48 of 128 raw coefficients per row has a sparse linear witness. Counting its scalar multiples once leaves enough room to include all 511 coefficients of the ordinary opening, even when all late chunks vanish. The [dimension bound](argument.md#why-only-48-coefficients-per-row-matter) works for all ten rows simultaneously. The [energy polynomial](energy.md#uniform-projections-suffice) has degree 48 in each row. The [rejection polynomial](loss.md#a-degree-six-polynomial-for-one-cell) has degree six on each of eight cells in a row. Both need only these projections. No new randomness, protocol messages or changes to the caps are required.

## Replay and verification

From the checkout root with the Lean 4.36.0 package cache populated, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/puncture/replay.sh
~~~

[The fixtures](fixture.py) and [C++ reconstruction](history.cpp) replay five proposal histories through block 15 using the corrected archived model. The columns below report nonzero chunks of the ordinary opening, dimensions witnessed by the selected projections at multiplier lengths 256 and 192, and the observed energy. These [reconstructions](history.log) check the layout and arithmetic. They do not sample the law of accepted transcripts.

| Case | All nonzero chunks | Late nonzero chunks | Full dimension | Short dimension | Energy |
|---|---:|---:|---:|---:|---:|
| Opposite weights | 1,024 | 552 | 1,022 | 894 | 381,214 |
| Earlier chunks only | 177 | 0 | 1,022 | 894 | 378,051 |
| Zero opening | 0 | 0 | 1,022 | 894 | 384,762 |
| Independent pair | 1,024 | 552 | 1,022 | 768 | 387,423 |
| Five local classes | 1,024 | 552 | 1,533 | 1,341 | 389,284 |

The first four roots have 2,617,205 nonzero entries each. At positions below 59 each row has a baseline of ones with a unit added at one of the [472 labels](../quotient/fixture.py#L21). Bands three through seven have zeros in the first five columns. There is one label per strip and none on columns 44 through 49, which repair the anchor at 50. At later positions the common vector has five initial zeros and ones elsewhere. The weights alternate between 1 and $-1$ in the first case and 1 and 2 in the next three. The fourth adds a unit at column five of band one. Columns from 649 onward are constant within each row. The strip increment is one. For the second query, setting coordinates 0 through 4 and 11 through 19 to zero kills the late chunks while leaving D0 nonzero. For the third, setting the first coordinate to one kills the entire opening.

The last root has 2,621,440 nonzero entries. It changes position three of bands six and seven in the [rank-three example](../quotient/local.md#a-rank-three-root-with-eight-different-bands). All eight bands are distinct. Positions three and 59 exhibit five local classes. In the [carry calculation](five.md) the stopping position depends on the signs. The proof charges all ten positions. A [finite control](verify.log) shows how choosing after the signs can change a count from 48 to 52 out of 64.

[Lean](Puncture.lean) checks 36 [supporting declarations](axioms.log) with only standard axioms. They include the conditional comparison of polynomial expectations, a tail certificate under the moment hypotheses, dimension inequalities, the stopping-position union and the nonlinear price comparison. [Integer dimension checks](dimensions.log), [two moment calculations](energy.log) and [all 14,337 cell energies](loss.log) are separate from Lean. The derivation from the tape layout and the full probability argument remain written proofs. No independent reviewer has checked this step.

## IACR and Graphify sources

Two searches used 13 Graphify queries. The [selected records](graph.json) retain the matching queries, snapshot, page links and verified PDF hashes for 13 papers. Indexed links use the local archive. These references motivated the approach.

* [Zero-Knowledge IOPs with Linear-Time Prover and Polylogarithmic-Time Verifier](https://eprint.iacr.org/2020/1527), [indexed page 47](http://192.168.1.112:8765/v1/papers/2020/1527/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=47). Theorem 7.3 distinguishes access to a bounded number of coordinates from access to a whole word. Here only the projections actually touched by each monomial matter.
* [Locally Computable High Independence Hashing](https://eprint.iacr.org/2026/622), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/622/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9). Lemma 2.11 points to concentration under limited independence. See also [Schmidt, Siegel and Srinivasan](https://hdl.handle.net/1813/6137). The finite parameters here require explicit constants, which we compute with polynomial upper bounds.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). The discussion of dual tests suggests counting supported linear functionals to certify uniform outputs.
* [Akita](https://eprint.iacr.org/2026/1983), [indexed page 170](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=170). Equations (329) through (331) separate the total norm identity from the individual coordinate terms. The [cross moment](energy.md#individual-coordinates) cancels only in the sum.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 27](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=27). Lemma 7 makes the fourth moment explicit. Here we retain the actual grid moments through degree 48.

## Weighted assessment

My estimate is **72/100**, up from [71/100](../quotient/README.md#weighted-assessment). Total rejection rises to 5/15 because the general bound loses one unknown block term on the covered roots. The target stays at 8/10, one fold at 14/15, shared setup at 28/30, recursive distribution at 15/25 and end-to-end verification at 2/5. This is a judgment of remaining work.

The universal count remains 126. The root tests still need repairable addresses and sufficient local variation. The other L3 terms, the distribution through L4 and completeness for arbitrary honest roots remain open.
