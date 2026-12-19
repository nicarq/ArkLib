# Low-row dependence with inactive blocks

For any fixed admitted root and ordinary query in the [ideal shared setup](../historymass/README.md#experiment), the low-row calculation can use **one of twelve blocks per term**, allowing a loss of 48 bits of the local digit grid. No fresh tape, mask, message or retry is required. The [scheduled proof](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. The general completeness problem remains open.

## What the bound covers

* [Activity](projection.md#what-eligibility-forces) follows from the explicit distance tests. Every physical low cell of an eligible prefix has a nonzero residue modulo eight in at least 19 of 30 blocks, hence in at least one candidate. This need not imply any free setup coordinates there.
* [All parity terms](residual.md#all-parity-terms-fit-even-with-complete-dependence-between-columns) fit the existing allowance on eligible histories even if two columns have identical parity patterns. The argument uses the doubled rotation to leave only a diagonal and a half-turn in each cell.
* [Signed-mask collisions](collision.md) bound the other terms by averaging a full mask before taking absolute values. [One local test](projection.md#local-test) can lose 12 of 128 words on a single plane, or three words with four planes read together. The other eleven candidates may be inactive or determined by the same tape.
* [A sparse class](sparse.md) with nine separated images in one block admits arbitrary nonzero contents at those nine root rows, including complete repetition. For any distinct pair, the integral over reached histories of the absolute conditional low covariance is below $5.52\cdot10^{-13}$, even before applying eligibility. Both rank-one controls fail eligibility on their pinned draws.

## What remains

Let $B$ be the probability of reaching L3 and missing all six sufficient tests. The [price inequality](residual.md#consequence) gives $B<.004$ under three conditions, still open for arbitrary fixed inputs.

1. Before L2 search the reached mass outside [eligibility](../pairmass/reduction.md#averaging-over-honest-histories) is at most .0004.
2. The new low-row residual $\Xi_*$ is at most 1.16 ppm for the 48-bit test and cutoff 24. It charges only nonconstant products $F_jF_l$ with no adequate projection and insufficient cancellation from the actual joint mask phase. For any fixed rest of such a term, [at most one low index and residue](residual.md#remove-terms-by-their-actual-phase) can survive. The first question for heavily dependent roots is how often that remaining completion is itself determined in every candidate block.
3. The [first-harmonic square](../pairmass/README.md#remaining-probability-question) satisfies $\int_{R_2,G}(C_V-.000206)/r\,d\Pr\le0$ under the actual price weights.

The table reports the [extra integrated charge](residual.md#average-with-the-actual-price-weights) after paying parity and the mixed terms together. Each row has its own residual. These numbers are in parts per million of the normalized price expression. They are not probabilities of rejection.

| Direct cutoff | Allowed missing bits | Extra charge at most, ppm | Sufficient residual ceiling, ppm |
|---:|---:|---:|---:|
| 24 | 0 | 0.000001 | 1.20 |
| 24 | 40 | 0.000258 | 1.20 |
| 24 | 48 | 0.065818 | 1.16 |
| 25 | 52 | 0.389296 | 0.84 |
| 26 | 53 | 0.632033 | 0.60 |

The previous [three-block calculation](../fourrows/README.md) remains available independently. Its residual and this one are different. Even meeting the three conditions above would settle one sufficient L3 estimate. A full result still needs the [remaining L4 bound](../historymass/README.md#what-remains).

## Verification

Run `bash lowrankcost/replay.sh --local` from the research directory with Lean 4.36 and the ArkLib Mathlib packages. Omitting `--local` also invokes the prior research chain. This directory remains separate from the production library.

* [36 Lean lemmas](LowRankCost.lean) and the [axiom report](axioms.log) cover the finite character sum under orthogonality, missing-digit summation, packing congruences, scalar consequences of eligibility, weighted Cauchy and the budget implication. The setup argument, full probability proof, combinatorial reductions and identification with the physical protocol include written reasoning.
* [Signed counts](signed.log) include both signs at all three special lags. [Controls](controls.log) compare support counts to exhaustive enumeration at seven weights, check over a million signed frequencies, and evaluate twelve complete four-residue grids of 65,536 inputs each. The numerical spectrum check is diagnostic. The formulas use the cyclic second difference.
* [Price arithmetic](price.py) uses rational upper bounds and the [previous upward-rounded roots and exponentials](../fourrows/moments.py). [Sparse controls](witness.sh) rebuild the staged histories and compare the recorded cell counts.

## IACR Search and Graphify

[Four records](graph.json) preserve the queries, claim identifiers, frozen snapshot and PDF hashes from thirteen searches of the 12,001-paper index. I checked the cited pages against the archived PDFs. The papers suggest proof techniques. The counts and thresholds in this directory were derived for this experiment.

* [Brakedown's expander code](https://eprint.iacr.org/2023/769), [indexed page 14](http://192.168.1.112:8765/v1/papers/2023/769/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=14) and [continuation on page 15](http://192.168.1.112:8765/v1/papers/2023/769/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=15). The unique-neighbor argument suggested looking for head positions used by just one active row of the term. The setup variation must still preserve the earlier images.
* [Efficient Proofs of Retrievability using Expander Codes](https://eprint.iacr.org/2022/764), [indexed page 18](http://192.168.1.112:8765/v1/papers/2022/764/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=18). Appendix B starts with local erasures on an expander code. The useful comparison here was to charge the missing coordinates in a single neighborhood. The projection proof uses a direct sum over possible digit values.
* [Mutual Correlated Agreement and List-Decoding: Improvements and Separations](https://eprint.iacr.org/2026/2617), [indexed page 11](http://192.168.1.112:8765/v1/papers/2026/2617/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=11). The split between exceptional agreement tuples and the baseline suggested pricing exceptional rotation classes separately.
* [Succinct Proofs and Linear Algebra](https://eprint.iacr.org/2023/1478), [indexed page 17](http://192.168.1.112:8765/v1/papers/2023/1478/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=17). The matrix check uses randomized linear projections. In the shared setup only one conditional projection is available, so the argument above accounts for the other observations explicitly.
