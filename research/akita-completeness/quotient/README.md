# Rank-deficient compression at the existing proof size

The previous [single-image result](../coupled/shared.md#alternative-b-recombine-before-testing-the-directions) needed enough different coefficient vectors across positions to span the products. The new [dimension bound](argument.md) handles **one fixed direction at all 69 late positions**, including the eight distinct signed weights $-4,-3,-2,-1,1,2,3,4$. In that example the raw witness supplies a single random big image. Its carries yield additional independent polynomial columns. A [determinant calculation](triples.md) gets 225 further shifts in the three-weight case. It gives the energy estimate even with eight locally different bands and only three distinct signed weights at the helper, under the address and opening tests.

For each admitted root and fixed ordinary query satisfying the [stated tests](argument.md#address-and-rank-tests) in the ideal experiment,
$$
 \Pr[\text{reach L3 and }E_{136}>5{,}958{,}000]<2^{-89}.
$$
This covers ten block 15 T2 images together with the previously designated 126. The guarantee for every fixed input remains **126 of the 300 images**. No coefficient cap, nonce rule, setup, verifier action or transcript changes. The direct fp32 proof has **73,231 bytes**.

## What the proof uses

1. [Bound the word count with integer arithmetic](words.md). A nonzero linear test specifies eleven values. If recombination cancels, four prefix lengths give constraints on integer floor functions. For the eight signed weights, at most 2,529,924,096 of 4,294,967,197 field words can pass any one test.
2. [Use the polynomial products](words.md#one-big-image-supplies-eight-independent-chunks). Every fresh chunk either increases the polynomial rank or satisfies a test at all 256 independent words. For the signed set the chance of any necessary increase failing is below $2^{-191}$. This is a bound on one ingredient of the proof.
3. [Count what remains](argument.md#the-raw-direction-and-the-remaining-polynomial-directions). One full raw direction gives 511 independent changes. Each additional polynomial direction contributes 256. Keep the simultaneous change in the opening product. A second count uses shorter multipliers to bound tests that see only one small CRT factor.
4. [Use additional shifts when only three weights are available](triples.md). Two polynomial columns supply 512 shifts. Reducing determinants modulo a fixed polynomial finds at least 225 more, except on an event of probability below $2^{-118}$. This works for all 56 signed triples.
5. [Merge locally equal bands](local.md). Only changes at the tested strip and its helpers matter. Eight globally distinct bands can reduce to three or four in rank-three examples. This permits a strip whose columns add two dimensions over the correction columns.

## Checks against the archived model

The [reconstruction](history.cpp) uses the [fixed setup, masks and point fixture](../reference/stage.py), the [corrected radices](../reference/model.py) and the widened root parser from [the previous staging script](../coupled/fixture.py). It builds the block 15 input and outputs, checks all 69 late positions, reconstructs the 88 helper pieces, and uses polynomial evaluation at 37 in $F$ to witness a nonzero minor. The analytic rank bound uses fresh uniform words in the ideal experiment. No evaluation point is added to Akita.

| Root in the [replay log](history.log) | Root rank | Later rank | Digit rank at 37 | Dimensions before opening | Dimensions with two opening chunks |
|---|---:|---:|---:|---:|---:|
| One common row up to scale | 1 | 1 | 8 | 2,303 | 2,559 |
| Dense with eight weights | 473 | 1 | 8 | 2,303 | 2,751 |
| Dense with six weights | 473 | 1 | 6 | 1,791 | 2,239 |
| Dense with five weights | 473 | 1 | 5 | 1,535 | 1,983 |
| Dense with four weights | 473 | 1 | 4 | 1,279 | 1,727 |
| Dense with three weights | 473 | 1 | 3 | 1,248 | 1,696 |

These are certified dimensions of subspaces of the joint changes on the saved draw. The last column uses the actual query. The three-weight row includes the direct rank check on 737 shifts. The replay also recomputes the ordinary opening after setting the first query coordinate to one and checks that the entire opening vanishes. It does not run a second full history on this modified query.

All six [fixtures](fixture.py) have 2,621,440 nonzero scalar matrix entries. Let $u$ be the all-ones row of length 2,560. On the first root every row of band $b$ equals $v_bu$. On the other five roots use $v_bu$ for the 69 late positions and $u+e_j$ at each of the 472 earlier rows with a distinct label $j<640$. The signed weights are given in the generator. Each root is admitted since its largest absolute digit is at most four and $4\sum_{i=0}^4 128^i<q/2$. Distinct labels together with $u$ give rank 473. All eight global bands are distinct even with only three later weights.

For the five dense roots the labels hit exactly one column per strip, avoid the six anchor slots for column 50, and avoid both sets of 42 aligned columns. The first four strips have $m_a=12$. The [old aligned determinant](../residual/aligned.md#why-the-first-test-gives-independent-early-images) vanishes because the two aligned sets of columns are identical. At all late positions the raw coefficient direction is the same. There are at most 88 distinct rows of the previous digit matrix, with 2,048 columns. The previous spanning and digit tests both fail. Other sufficient conditions can overlap these examples.

### Why these fixtures work for every fixed ordinary query

At helper $s=59$, opening chunk $8s=472$ comes from root row $128\cdot3+88$, which is $v_3u$ with $v_3\ne0$. The [ordinary opening](../moving/points.hpp#L77) first forms a common extension-field factor $\alpha$ from the first five query coordinates. The remaining nine-coordinate equality weights sum to one by successive splitting into factors $x$ and $1-x$. The resulting four coordinates of this chunk encode
$$
             \alpha\,v_3(1+128+128^2+128^3+128^4)
             = \alpha\,v_3\cdot270549121 .
$$
The scalar multiplying $\alpha$ is nonzero. If $\alpha\ne0$, this one opening supplies at least 256 changes. If $\alpha=0$ then every root partial opening is zero and D0 costs nothing. Both cases meet the [four-weight](argument.md#counting-and-transfer) and [three-weight](triples.md#returning-to-the-opening) scalar budgets. This argument handles the special query as well as the saved point. It does not require the rank 448 observed at the saved point.

## Verification boundaries

[The 27 audited Lean lemmas](axioms.log) cover the quotient and paired dimensions, the shift identity, the leading coefficient test, the count of a chunk given a fiber cap, extracting a pure opening change, the determinant identity, stabilization of shift spaces and the scalar budgets. [annihilatedChunk](QuotientChecks.lean) assumes the coefficient representation, the polynomial annihilation identities and the one-word cap. [pairedDimension](QuotientChecks.lean) assumes injectivity and inclusion of the shortened changes after the shift. The carry-cell search, polynomial rank argument and protocol application remain written proofs with exact checks. There is no end-to-end Lean theorem here.

[The controls](controls.log) enumerate 16,328 small-field tests and 40 weighted carry tables, test 1,800 actual prefix identities at wrap boundaries and interior points, and demonstrate why direct halving of the residual dimension can fail. The [initial estimates](estimates.log) miss the three-weight case. The [stronger estimates](triples.log) close it under the conditions above and test 16,384 small polynomial shift spaces. With only two weights and eight local bands, even 511 additional dimensions over the raw direction leave this count short of the target.

To reproduce from the local ArkLib worktree with Lean 4.36.0 and its Mathlib cache, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/quotient/replay.sh
~~~

## Papers found through IACR Graphify

[The search record](graph.json) gives the questions, snapshot, claim IDs, source URLs and page links for eight selected papers. All eight PDF hashes matched the frozen library index. The library links require local access. The following ideas guided the proof.

* [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), [indexed page 30](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=30) and [the continuation on page 31](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=31). Theorem 7 separates a surjectivity condition on the kernel of an exact observation. Here we compute which changes preserve the opening and count the quotient when only part of the output can be changed. The paper's Gaussian assumptions do not supply a law for Akita digits.
* [Fast Linear Codes over Large Fields: Addition-Only and Small-Coefficient Encoders](https://eprint.iacr.org/2026/2316), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2316/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). Theorem 3.3 uses the fraction of columns in a hyperplane to control distance and rank. We turn a worst-case affine test into a finite weighted row-deletion calculation. The digit columns within one word are dependent.
* [On the structure of the Schur squares of Twisted Generalized Reed-Solomon codes and application to cryptanalysis](https://eprint.iacr.org/2025/111), [indexed page 14](http://192.168.1.112:8765/v1/papers/2025/111/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=14). The product-space decomposition on this page motivates keeping the dimensions of polynomial products separate. The proof here counts two ordinary opening products by their common divisor and bounds additional shifts by rational independence.
* [Fuzzy Extractors: How to Generate Strong Keys from Biometrics and Other Noisy Data](https://eprint.iacr.org/2003/235), [indexed page 11](http://192.168.1.112:8765/v1/papers/2003/235/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=11). The discussion of side information helps distinguish an averaged statement from one conditional on every observation. Our count delays conditioning on the early T1 values.

A separate reference on [Sylvester matrices and polynomial rank](https://perso.uclouvain.be/paul.vandooren/publications/VanDoorenD18.pdf#page=14) helps distinguish the rank we use over $F(Z)$ from full rank of every truncated convolution. Only injectivity of the selected shifted columns is needed. The numerical bounds and layout argument are derived here.

## Weighted assessment

My estimate is **71/100**, up from [70/100](../coupled/README.md#weighted-assessment). Shared setup rises to 28/30 because the replacement now handles a single common direction down to three signed weights and gives explicit residual budgets. The target stays at 8/10, one fold at 14/15, recursive distribution at 15/25, total rejection at 4/15 and end-to-end verification at 2/5. This is a judgment of the remaining work.

Roots with too few repairable addresses, weight patterns without a sufficient word bound, the two-weight case with eight local bands, and the five-class variant of the rank-three example still need work. Other L3 losses, selection through L4 and overall rejection for arbitrary honest inputs remain open.
