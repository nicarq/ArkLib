# Block 15 with unequal overlapping reads and dense root columns

The test now covers the previously unresolved scalar pair at rows 14 and 142. It also gives a probability estimate for a different obstacle, the disappearance of every higher response digit in a dense root column. The [73,231-byte direct fp32 schedule](../refs/schedule-catalog.tsv#L94), honest prover, masks and transmitted data are unchanged.

## What the two results say

**Unequal reads.** The [two-row calculation](readouts.md) counts only the digits of the earlier images that an overlapping product reads. When two images depend on the same underlying word, the number of possible joint digit patterns is limited by the number of values of that word. This handles every pair of active row indices for roots meeting a column restriction and one of the sufficient algebraic conditions. Those include scalar entries in the relevant columns or row rank two in both large CRT fields. Only 84 or 112 pairs per early image require the additional algebraic test. For the other placements under the column restriction arbitrary digit polynomials work.

In the [concrete example](readouts.md#the-unequal-pair-at-rows-14-and-142), the two entries are 1 and 2 in column zero. All five early T1 images are fixed once T0 is known. The projected linear system still has full row rank, 1,150 of 1,150. Changing the tape along a computed direction incremented exactly one of the 1,280 output coefficients and preserved the earlier observations. The selected example checks the algebra. Its [probability bound](addresses.log) comes from counting over the whole ideal experiment.

**Dense columns.** For a column containing 715 or more nonzero root polynomials, the probability that an L0 draw passes and uses only its lowest base-eight digit in that column is at most $2^{-21}$. This statement permits arbitrary admitted polynomials and uses the honest mask distribution. It needs no assumption about the distribution of the root. See [the sign proof](activation.md) and [rank costs](ranks.tsv). Two additional tests reach the same bound at 98 or 17 contributing rows when the coefficients have more structure.

To use the dense-column result on the ten outputs of block 15, the [setup address test](readouts.md#arbitrarily-many-active-rows) must also hold. It does, for example, for any root with only column zero active and at least 715 contributing rows. This includes matrices of rank one with no spanning tail. A separate test covers arbitrary row counts on 117 other single-column supports.

| Scope under ideal setup and fresh draws | General partition | Special partitions |
|---|---:|---:|
| Number of images covered for any fixed honest root under the earlier hypotheses | 126 | 240 or 231 |
| With an applicable block 15 certificate | 136 | 250 or 241 |
| Remaining block losses with a certificate | 20 | 5 |
| Additive allowance with a certificate | 64 per million | 114 per million |

The [special partitions](../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots) have additional root hypotheses. Their one-band case retains nine actual images in the response score. The [new activation charge](activation.md#applying-the-result-to-block-15) fits within the preceding block 15 allowances. These are partial bounds on joint events with reaching L3, averaged over ideal paged setup and early choices. The score tail, uncovered image losses, L4 after successful selection and final abort probability remain open. We have no general replacement yet for the assumption in [Akita, Appendix K, equation (340)](https://opencryptology.org/2026/1983/text).

## Verification

* [Advice.lean](Advice.lean) checks finite lists selected using observed digits, simultaneous coordinate caps, translation averaging, the shared linear variation and the digit-alignment margin. [Concentration.lean](Concentration.lean) checks the moment inequality, chain and sign counts, rank induction and threshold arithmetic. The [audit](axioms.log) covers 18 new declarations and three dependencies. It reports no admitted proofs or nonstandard axioms.
* The links between the protocol and these lemmas, finite Fourier inversion, the matroid packing theorem and its application, the numerical certificates and the complete selection argument remain written proofs or executable checks. ArkLib's main validation omits this research folder.
* [The independent checker](independent.py) enumerates all 523,776 unordered pairs of root positions for each of 40 combinations of early image and output row. It regenerates all 2,048 costs by a recurrence and checks a small-dimensional instance with a negative control. The [integer budget](activation.py) separately uses central binomial coefficients. The margin for 715 is one sign.
* [The fixture](fixture.py) stages the corrected witness model in a temporary directory. It allows precisely the two test rows and scalar entries 1 or 2 and checks that both selected masks are in the scheduled shell prefix. [The rank test](lift.cpp) reconstructs both tapes, compares unreduced products, and checks an uncompensated change as a negative control. This is a local calculation on deliberately chosen inputs, independent of the analytic estimate.

Reproduce from the local ArkLib checkout with the Lean 4.36.0 Mathlib cache.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/coincident/replay.sh
~~~

## Sources and limits of reuse

The [IACR Graphify record](graph.json) contains the frozen snapshot, queries, claim identifiers and SHA-256 hashes of the six retained PDFs. The page links use the local library.

* [The Geometry of Collusion Leakage in Inner-Product Functional Encryption](https://eprint.iacr.org/2026/2404), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2404/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Corollary 2.4 counts the equal-size fibers of a linear observation. The shared variation in this calculation preserves uniformity before any nonlinear digit observation.
* [Forgetful Encryption](https://eprint.iacr.org/2025/1656), [indexed page 15](http://192.168.1.112:8765/v1/papers/2025/1656/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). The proof charges the range of observed information against an average entropy bound. The finite list version here counts possible reported digits without asserting a pointwise conditional probability.
* [HAETAE: Shorter Lattice-Based Fiat-Shamir Signatures](https://eprint.iacr.org/2023/624), [indexed page 13](http://192.168.1.112:8765/v1/papers/2023/624/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13). The high and low portions have different roles. We count exact alphabets for partial planes and whole field words. No near-uniformity of the low digits is required.
* [Leakage-Resilient Extractors against Number-on-Forehead Protocols](https://eprint.iacr.org/2025/1126), [indexed page 10](http://192.168.1.112:8765/v1/papers/2025/1126/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10). Definitions 5 and 6 impose independence hypotheses. The paired earlier images need not satisfy them, so the proof uses one shared variable.
* [Head Start: Digit Extraction in TFHE from MSB to LSB](https://eprint.iacr.org/2025/2012), [indexed page 7](http://192.168.1.112:8765/v1/papers/2025/2012/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=7). The digit extraction procedure retains an error term between stages. Its approximate operation does not supply an exact fp32 digit law.
* [Tight Constants in Talagrand's Boolean Convolution Inequality](https://eprint.iacr.org/2026/2032), [indexed page 39](http://192.168.1.112:8765/v1/papers/2026/2032/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=39). The random-chain proof in Lemma 5.3 motivates counting four possible levels for the monomial case. We condition on positions and allow unequal positive weights.
* [Edmonds' matroid packing theorem, Theorem 1.2](https://dwest.web.illinois.edu/pubs/matrunc.pdf#page=2) supplies disjoint bases in the dense-column argument. The rank induction states exactly the consequence it needs.

## Weighted assessment

My estimate is **65/100**, up from [64/100](../fifteen/README.md#weighted-assessment). I credit one point to recursive distribution, now 15/25, for bounding an actual digit event under the mask law. The other scores remain 8/10 for the target and schedule, 14/15 for one fold, 22/30 for setup reuse, 4/15 for overall abort and 2/5 for end-to-end verification. This is a judgment about proof difficulty. The unconditional number of covered images remains 126.

The next obstacle is a column for which several digit planes land on occupied columns. The one-plane bound allows four values per coordinate after fixing parity. With two occupied planes that count may rise to 32, so reusing the current rank budget directly would lose the estimate. A useful next test is to condition on the shared linear image of those planes and count the remaining raw words jointly.
