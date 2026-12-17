# Ten more images for roots that pass the block 15 test

This is a conditional improvement at the [existing 73,231-byte size](../refs/schedule-catalog.tsv#L94). It changes no parameters, prover steps, retry limits or verifier checks. The target is [Akita's honest completeness question](https://opencryptology.org/2026/1983/text). The full result is open.

Block 15 mixes partial openings with digits from earlier inner images. Its first part depends on nonlinear compression with the same public setup. The [rank calculation](argument.md) covers all ten output rows in the pinned ideal experiment when enough of the earlier images vary after the root images are known. A [second proof](sparse.md) works even when the first T1 image is completely determined by the root images. For each input satisfying either root certificate, the probability of reaching L3 with these ten images above total packed energy 427,000 is below $2^{-77}$. The same bound holds for all 136 designated images above 5,958,000.

## How much this covers

Each row below uses its own [existing partition](../overlap/marginals.md). The improvement requires the additional [block 15 conditions](argument.md#root-conditions-that-suffice). For other inputs the probability of failing the new test must be retained, or one can keep the previous estimate.

| Partition with block 15 covered | Images priced before | Images priced now | Images retained in the score | Losses still open |
|---|---:|---:|---:|---:|
| General | 126 | 136 | 0 | 20 |
| Spanning tail | 240 | 250 | 0 | 5 |
| Rank one, two active bands | 240 | 250 | 0 | 5 |
| Rank one, one active band with no spanning tail | 231 | 241 | 9 | 5 |

* Every root whose last 1,920 columns span the whole image in both large CRT fields qualifies if it also has a nonzero digit column in indices 43–169. This includes the three stored repeated inputs.
* In a single active root row, all 1,024 possible row placements work for any of four [column support conditions](sparse.md#other-early-rows-and-multiple-active-root-rows). The first condition permits 2,448 of 2,560 columns and needs at least one of 31 early indices active. For 991 placements every output row has a free setup entry. In the remaining 33 placements a projected product leaves at least 256 field values of uncertainty. These counts are exhaustive for this test and do not measure how often roots occur.
* Multiple active rows can qualify by the same address test. It covers both stored one-band examples. With overlapping reads the test handles equal digit rows. It declines a control with different values at the same positions.
* For every fixed honest input, the previous unconditional [126-image comparison](../foldlaw/README.md) remains available. There is no uniform bound yet on the frequency of failing the new rank test over the masks of an arbitrary root.

The general L3 exhaustion bound now adds at most 64 parts per million to the remaining terms. The three special cases add at most 114 parts per million. These **additive allowances** exclude all the remaining probability terms. The residual score, the other image losses and selection into L4 remain open. All probabilities are joint with reaching L3 under ideal paged setup and fresh independent draws at distinct labels. They do not cover a fixed seed or every preceding transcript separately.

## What was checked

[Fourteen Lean lemmas](Suffix.lean) and [five imported dependencies](Audit.lean) cover the row-space accounting, pattern counts, rank implications and independent output directions under stated hypotheses. The [audit](axioms.log) reports only standard axioms. The correspondence with the folded witness, CRT application, observation order, exceptional probabilities and full composition are written arguments with executable checks. The private files sit outside ArkLib's production audit.

The [exact calculations](bounds.log) include the full 2,047-coefficient ordinary response cost when required, the 8,192-bit adaptive union and the separate weights for all four partitions. [Controls](controls.log) enumerate the address sets and compare fixed and adaptive lists. The [reconstruction](layout.hpp) recomputes the five early T1 products, builds block 15 from the raw opening and T1 words, and checks every packed output against the witness. The [thirteen histories](cases.tsv) reproduce earlier witness hashes. Their largest observed block energy was 391,547. These selected examples check the implementation and provide no statistical tail estimate. The history named “zero” changes an opening coordinate and is not the identically zero root.

From the local ArkLib checkout with its Lean 4.36.0 Mathlib cache, run

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/fifteen/replay.sh
~~~

The [replay](replay.sh) runs Lean with warnings as errors, checks the exact budgets and controls, stages the corrected witness model in a temporary directory and compares all cases. The [earlier overlap checks](../overlap/replay.sh) cover the underlying price plans separately.

## Literature

The [Graphify record](graph.json) preserves the queries, snapshot, claim identifiers, pages and hashes of the four source PDFs checked. Indexed pages require the private library.

* [Quadratic Extractors](https://eprint.iacr.org/2026/2775), [indexed page 26](http://192.168.1.112:8765/v1/papers/2026/2775/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=26). Definition 8.2 and Lemma 8.3 relate rank tests on combinations of maps to extraction for affine sources. This suggested testing a nonzero output functional first. Here the source and the multipliers share setup, so the proof constructs lists on earlier fibers explicitly.
* [Efficient randomized strong 2-source non-malleable extractor for any linear min-entropy](https://eprint.iacr.org/2025/1421), [indexed page 22](http://192.168.1.112:8765/v1/papers/2025/1421/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=22). Lemma 20 tracks dimension under a full-rank map in a binary construction with random polynomials. It suggested tracking the retained dimension after a partial readout. Our estimate uses ordinary rank-nullity over the fp32 field. No extra random polynomial is sampled.
* [Rare-Event Decorrelation for Linear Tests of Low-Complexity Pseudorandom Functions](https://eprint.iacr.org/2026/2357), [indexed page 23](http://192.168.1.112:8765/v1/papers/2026/2357/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=23). Lemma 6.2 assumes independent uniform binary samples. The earlier binary compression digits lack that premise. We charge every possible pattern on the addresses that survive projection.
* [On Phase Decompositions with Applications to Digit Decomposition](https://eprint.iacr.org/2026/537), [indexed page 11](http://192.168.1.112:8765/v1/papers/2026/537/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=11). The base-power congruence on this page uses a modulus equal to a radix power. Here the digit reconstruction has to preserve the field element with the actual fp32 modulus. The direct packing check handles that difference.

## Weighted assessment

My estimate is **64/100**, up from [63/100](../overlap/README.md#weighted-assessment). Setup reuse moves from 21 to 22 of 30 for the first complete ten-row comparison touching nonlinear compression under explicit input hypotheses. The remaining scores stay at 8/10 for target and schedule, 14/15 for one fold, 14/25 for recursive distribution, 4/15 for overall abort and 2/5 for end-to-end verification. This is a judgment about remaining proof difficulty.

The next hard input has few varying early T1 rows and several B0 products on the same addresses. For example, scalar entries one and two in column zero of rows 14 and 142 defeat the singleton-mark test. A useful next step is to exploit the dependence of their digit multipliers on a common raw image or bound the combined projected dimension. Treating those two products as independent would need separate justification.
