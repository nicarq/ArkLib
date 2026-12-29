# What transfers to the original Akita experiment

I reviewed specific arguments in **131 distinct ePrint PDFs** for the [unrestricted input problem](../README.md). The notes below give the relevant method, its main restriction and page links. These are targeted readings of statements, proofs and parameter discussions. This is neither a verification of the papers nor a count of independent proof techniques. For instance, the original Neo and the later combined Neo and SuperNeo treatment are distinct records.

A [follow-up on overlap and matrix moments](directions.md) reviews five more papers. Together these are 136 distinct papers, each checked at selected passages. No count of search hits enters this total.

## Results that change the proof strategy

1. [Akita, pp. 72–74](https://eprint.iacr.org/2026/1983.pdf#page=73) allows us to bound the reached probability of exhaustion directly. [Sonata, p. 39](https://eprint.iacr.org/2026/2011.pdf#page=39) conditions on earlier successes. Its projection has twice its expected energy available at the threshold, unlike many Akita histories. [Aerie, p. 17](https://eprint.iacr.org/2026/2501.pdf#page=17) carries the Akita error as a separate summand.
2. [Aerie, Lemma A.7](https://eprint.iacr.org/2026/2501.pdf#page=35) and [FastBool, pp. 11–13](https://eprint.iacr.org/2026/3264.pdf#page=12) show how to propagate an upper moment of the whole squared norm for a fixed, possibly singular input matrix. Convexity after diagonalizing a Gaussian reference handles dependence among output columns. The reference is licensed by independent symmetric entries with dominated even moments. Here test a fixed support before filtering, keep the actual signed rotations, and account for the operator test and first success. Reusing an earlier setup matrix invalidates the fresh-layer step unless an appropriate residual subspace is shown.
3. [The matroid calculation on p. 34](https://eprint.iacr.org/2026/654.pdf#page=34) weights tuples by their rank loss. For [our affine readings](../images.md), a dependent image may still have uniform individual coordinates. Average over sets of jointly free coordinates with fractional weights. Charge frozen or repeated directions by their actual contributions. Repetition need not be charged at the maximum digit square.
4. [Quadratic Extractors, pp. 8–10](https://eprint.iacr.org/2026/2775.pdf#page=8) suggests a two-block decomposition and differencing. [The cyclotomic leftover hash lemma, pp. 19–20](https://eprint.iacr.org/2025/1080.pdf#page=19) suggests splitting collisions by the factors they annihilate. The former works with binary quadratic maps and the latter with an independent uniform matrix. Use their counting ideas and prove the actual digit and residual-kernel estimates separately.
5. [The observable-specific comparison on p. 9](https://eprint.iacr.org/2011/088.pdf#page=9) can save a square root of the reference tail. [The conditional replica calculation on p. 57](https://eprint.iacr.org/2026/269.pdf#page=57) explains why averaging over a shared key can leave nonzero cross terms. Together these suggest a direct test of the bad event on a pair of independent completions of the same partial record. See [the finite identities](../universal/comparison.md).

A warning about a frequently quoted numerical bound comes from [Gentry, Halevi and Lyubashevsky, Corollary 3.2](https://eprint.iacr.org/2021/1397.pdf#page=16). The original statement labels the variance-matched Gaussian substitution heuristic. [Their p. 36](https://eprint.iacr.org/2021/1397.pdf#page=36) also explains the equal-coordinate assumption. A later use of those numbers is insufficient evidence for arbitrary inputs. Conversely the rigorous projection arguments cited above require checking their actual distribution and threshold before any transfer.

## Reading notes

| Papers | Topic |
|---:|---|
| 21 | [Folding, projection and range checks](fold.md) |
| 18 | [Tails, conditional laws and sampling](concentration.md) |
| 25 | [Rank, collisions and dependence](extraction.md) |
| 31 | [Short witnesses, aggregation and recursion](shortness.md) |
| 14 | [Subgaussian comparisons and retry selection](response.md) |
| 17 | [Rounding and convolution](rounding.md) |
| 5 | [Projection bounds and related applications](projection.md) |

## Evidence

The IACR searches used Graphify for claims, qualifiers and reuse, DenseOn for methods across related topics, and a targeted hybrid lookup following the projection citations. In the [manifest](sources.tsv), G denotes a Graphify result, D a DenseOn hit and H the additional hybrid lookup. The sets overlap. There were 85 G, 118 D and 1 H among the 131 retained records. The Graphify snapshot was `952a89a5ada867de03dd68f3c35bb97004a12187e6d83b478dc99b7ed99a5cb6`. Claim hits served as leads. The reviewed pages include pages outside indexed evidence and use PDF page numbers, which sometimes differ from printed page numbers.

The review includes 219 distinct paper and page pairs. Each linked PDF was opened from the local library and checked against its supplied SHA-256. Each hash occurs once. The manifest retains the directly matching Graphify evidence pages separately. The record links use the catalog's source URLs. Public page links can move with revisions, so compare the hash before relying on a page number. No downloaded PDF or private network address is included here.
