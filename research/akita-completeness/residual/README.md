# Bounding ten more images while revealing less of the shared setup

The [late-address argument](late.md) covers a dense input on which revealing all root images makes joint output uniformity impossible. It replaces the compression products by independent values for one local probability calculation and then reveals just the root rows used by that part of the witness. This gives a sufficient condition for scalar and polynomial roots.

A [second argument](aligned.md) uses the existing layout. Early response rows 0 and 3 line up on 42 complete words each. This lets us prove a joint distribution statement using the ordinary L0 mask draws even with a common setup tape. It covers a dense family with distinct columns and distinct rows, including a nonconstant polynomial variant. The coefficient caps, messages, verifier and **73,231-byte** direct fp32 proof stay unchanged.

For an admitted root and ordinary query fixed independently of the ideal setup and coins, any one of the sufficient tests gives
$$
 \Pr[\text{reach L3 and } E_{136}>5{,}958{,}000]<2^{-89}.
$$
Here $E_{136}$ is the energy on 126 previously designated T2 images plus ten in block 15. The universal guarantee remains **126 images**. Neither a bound for the other losses nor the probability of exhausting honest proposals follows from this energy tail alone.

## What to check

| Input condition | What it buys | Evidence |
|---|---|---|
| Independent selected root rows, sufficient span in the late columns and a bound on the rank of the retained rows | Preserves the required observations while allowing arbitrary increments to the eight ordinary compression products | [Proof](late.md), [Lean](Late.lean), [checks](late.log), [dependent rows](subsets.log) |
| Rank at least 75 on 84 specified columns in each big field, and limited rank increase at the selected addresses over the last 1,152 columns | Two independent early images conditional on the local root data, except for the quantified mask event. Also permits polynomial roots. | [Proof](aligned.md), [Lean](Aligned.lean), [checks](aligned.log) |
| Linear relations that cancel both raw products and ordinary opening pages | Resolves the previous twelve-pattern example where all 56 starts failed | [Proof](relations.md), [search](joint.log) |
| Two additional relations with a nonsingular leading coefficient matrix | Recovers two more output functionals in a different eleven-column example where the first search fails | [Proof](relations.md#two-extra-equations-for-rows-zero-and-five), [search](bridge.log) |
| Weighted cancellations on whole addresses, including the early response digits | Covers a fully occupied example with rank 505 and tail rank 17 | [Proof](relations.md#all-columns-occupied), [checks](occupied.log) |

These are five ways to justify a distribution bound using information about the root. They all concern the same ten images.

## Verification and limits

The [22 Lean declarations](axioms.log) cover the finite replacement on good tapes, the single-column grid bound, surjectivity on a constraint kernel, the alignment, dimension inequalities, existence of a nonsingular minor, its Schwartz–Zippel bound, cancellation identities, and the determinant and counting steps. They use only standard Lean axioms. In [replaceOnGood](Late.lean) the shift must be stable and act on the payoff by addition of the requested increment. [maskMinor](Aligned.lean) assumes a witness of a nonzero determinant and uniform counting on a finite set. [existsMinor](Aligned.lean) assumes the two projections jointly separate points and the subspace dimension exceeds the coordinate dimension. Applying these lemmas to the protocol layout, the rank tests, the conditional law and the final probability transfer is a written proof with exact arithmetic checks. The full theorem has not been formalized in Lean.

[Seven C++ reconstructions](history.log) use the archived proposal model with the [radix corrections](../reference/model.py). The [staging script](fixture.py) checks the source hash and widens only the input parser for the different root lengths and balanced digits. The setup, masks and query fixture stay the same. The scalar aligned example checks all 84 reconstructed words and 16 packed groups. Three examples with every column occupied have 2,621,440 nonzero scalar entries each. These are arithmetic and layout checks on constructed inputs. They do not measure rejection rates. In the late-address example the rank increases from 4 to 2,052. The polynomial variant of the aligned example is justified by rank-preserving scalings in the written proof.

From the root of the local ArkLib branch with the existing Lean 4.36.0 Mathlib cache, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/residual/replay.sh
~~~

## IACR Graphify leads

The [source record](graph.json) stores the search questions, claim IDs, snapshot, PDF hashes and local page links for eleven papers. The local links require library access. These papers supplied ideas. The calculations for the pinned schedule are derived here.

* [A Gaussian Leftover Hash Lemma for Modules over Number Fields](https://eprint.iacr.org/2025/1852), [indexed page 16](http://192.168.1.112:8765/v1/papers/2025/1852/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16). Lemma 3.1 estimates surjectivity by exposing successive independent rows with bounded atom probabilities. We compare low digits to a product grid and include a fixed constraint space in every step. [LUNA: Quasi-Optimally Succinct Designated-Verifier Zero-Knowledge Arguments from Lattices](https://eprint.iacr.org/2022/1690), [indexed page 5](http://192.168.1.112:8765/v1/papers/2022/1690/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5) motivates tracking the precise linear information that must survive the change of variables.
* [Quasar: Sublinear Multi-Cast Commitment Mixing in Recursive Accumulation](https://eprint.iacr.org/2025/1912), [indexed page 8](http://192.168.1.112:8765/v1/papers/2025/1912/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=8) and [MQ on my Mind: Post-Quantum Signatures from the Non-Structured Multivariate Quadratic Problem](https://eprint.iacr.org/2023/1719), [indexed page 5](http://192.168.1.112:8765/v1/papers/2023/1719/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Both use a polynomial identity check on evaluation sets. Here the determinant is evaluated on the independent embedded mask alphabets already in the protocol. There is no additional verifier draw.
* [BORG: Extendable Distributed Vector Commitments from Reconfigurable Erasure Codes](https://eprint.iacr.org/2026/1552), [indexed page 15](http://192.168.1.112:8765/v1/papers/2026/1552/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15) and [Arithmetic Sketching](https://eprint.iacr.org/2023/1012), [indexed page 40](http://192.168.1.112:8765/v1/papers/2023/1012/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=40). The helper interpolation and linear reconstruction arguments suggested searching for common linear equations across the eight compression bands.
* [Couplet: Multivariate Polynomial Commitments with Two-Group-Element Openings](https://eprint.iacr.org/2026/2106), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2106/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6), [Serval: Slack-Free ℓ2-Sound Polynomial Commitments from Lattices](https://eprint.iacr.org/2025/1903), [indexed page 41](http://192.168.1.112:8765/v1/papers/2025/1903/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=41) and [Greyhound: Fast Polynomial Commitments from Lattices](https://eprint.iacr.org/2024/1293), [indexed page 15](http://192.168.1.112:8765/v1/papers/2024/1293/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). Partial evaluation and batching at a common point suggested checking the ordinary opening as a single shared linear map. The proof uses deterministic identities for every fixed point.
* [Jagged Polynomial Commitments (or: How to Stack Multilinears)](https://eprint.iacr.org/2025/917), [indexed page 8](http://192.168.1.112:8765/v1/papers/2025/917/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=8). Structured evaluation motivated checking the exact layout before counting separate digits as independent dimensions.
* [Akita: A High-Performance Lattice-Based Polynomial Commitment Scheme](https://eprint.iacr.org/2026/1983), [indexed page 60](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=60). The successor witness is shared across the incoming groups. The argument above retains that dependence.

## Weighted assessment

My estimate is **69/100**, up from [68/100](../strips/README.md#weighted-assessment). I raise shared setup from 25 to 26 out of 30 for the two rank tests and the replacement on the dense example. The target stays at 8/10, one fold at 14/15, recursive distribution at 15/25, total rejection at 4/15 and end-to-end verification at 2/5. This is a judgment of the remaining mathematical work, independent of file counts or the probability of success.

The [same replacement](late.md#dependent-rows-and-identical-bands) handles some dependent images. With five identical active bands and three zero bands, a scalar example only needs four independent rows. The next question is how to handle more general dependences that change under digit decomposition. For example, a root with its first 94 rows nonzero in each band and all later rows zero supplies no late images at those positions. A low-rank case may only need to randomize the surviving combinations of compression products. The other L3 image and response losses, the distribution after selection through L4 and end-to-end honest completeness for arbitrary witnesses remain open.
