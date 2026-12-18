# L3 exhaustion below 1% on the covered families

The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) still uses **73,231 bytes**. All changes are to the analysis. The parameters, masks, verifier, setup addresses, nonce limits and proof encoding stay fixed.

## Statement

Fix an admitted root and ordinary query before the [ideal shared tape and proposal draws](../score/argument.md#the-event). Write $I$ for reaching the L2 search, $J$ for reaching L3 and $H$ for exhausting all 4,096 coefficient attempts at L3. The [calculation](joint.md#charging-an-exhausted-search) gives the following upper bounds on $\Pr[J\land H]$, including the exceptional events. Each line is a separate bound for a fixed input.

| Root digit matrix | Early multiplicity | Usable L1 blocks | Upper bound | Margin below 1% |
|---|---:|---:|---:|---:|
| Periodic with unequal columns and period 1, 2 or 4, or either specified example | 3 | 11 | **0.6720%** | 3,280 ppm |
| Periodic with unequal columns and period 8 | 3 | 3 | **0.6925%** | 3,075 ppm |
| Periodic with equal columns | 7 | 11 | **0.9235%** | 765 ppm |

Use all the [300-image hypotheses](../unseen/argument.md#claim-and-scope). In the periodic family the base-128 digit matrix repeats every five columns and every $p$ rows for $p=1,2,4,8$. It has rank at least $\lceil p/2\rceil$ in each degree-1,024 field factor, with nonzero rows at 862, 864, 959 and 961. Equal columns imply $p\le2$ here. The two specific examples are the repeated-band matrix for any fixed ordinary query and the two-type matrix with $E_0=0$. These examples use the separate repeated-template argument. The full periodic family can therefore take 0.9235%, down from the [earlier 5.8427%](../pairenergy/README.md).

The 1% level is an internal diagnostic for one joint event. These bounds say neither how often L3 is reached nor how often an execution fails given arrival there. They leave arbitrary roots, L4 and total honest completeness open. No measured failure rate or change in proof length is inferred.

## What made the difference

1. [Earlier response and opening digits](earlier.md). A lower-digit projection of one uniform T0 image supplies 16 response coordinates with all their stride-16 accesses. We keep the dependence across blocks. A separate argument handles the shared extension-field opening point.
2. [All middle frequencies](modes.md). An integer norm rules out missing nonconstant eleventh-root modes. This supplies ten jointly uniform late products even after the early products are fixed. The frequency calculation handles repeated outputs and the exceptional pairing of large frequencies.
3. [Shared raw signs and search](joint.md). We isolate the part of the high proxy that can be fixed before averaging the middle power. Low-digit cancellation still applies with signed support monomials present. One fourth-power price now covers all the middle frequencies. The selection factor applies to prospective moments before the final average.

## Reproduction and limits

Run **bash shiftprice/replay.sh** from the archive root. The replay rebuilds the scalar table, matches its digest, checks [11,122,725 price inequalities](prices.log), and reproduces the [earlier digit](front.log), [conditional frequency](carried_modes.log) and [mixed moment](mask_cross.log) bounds. It also compiles [16 supporting Lean lemmas](ShiftPrice.lean) and compares [the axiom output](axioms.log). The proof relies on the written derivation, finite calculations and prior results. The full probability theorem is not formalized in Lean.

[The second calculation](controls.py) reconstructs the usable slots in the opposite direction, checks parity runs and cross-block variance and evaluates a looser bound from rounded moment and price inputs. It obtains [0.6804%, 0.6995% and 0.9363%](controls.log). It shares the spectral, rank and price estimates with the main calculation. It is a check of the final arithmetic only.

## What remains

The next problem is the earlier projection for an arbitrary fixed matrix. The low-square proof uses just one usable block per source column. The middle-square proof uses at least three. Count those blocks without periodicity first. A column with fewer blocks needs a substitute bound, even when the witness is very sparse. The ten late images and the 300-image comparison also need alternatives for general roots. L4 must use the distribution after the L3 search.

My weighted estimate is **88/100**, one point above the [previous assessment](../pairenergy/README.md#weighted-assessment). I give rejection 13/15 for reaching the L3 diagnostic on these families. The other judgments remain 8/10 for the target, 14/15 for one fold, 29/30 for setup reuse, 22/25 for recursive distribution and 2/5 for end-to-end verification. This is a planning estimate. A new obstruction in the unrestricted case could change it.

## IACR Graphify

Eight searches produced [seven selected passages](graph.json) with frozen snapshot identifiers and verified PDF hashes. The results informed the approach. None supplies the numerical bounds in this note.

* [Rényi divergence and lattice bounds](https://eprint.iacr.org/2017/480), [indexed page 16](http://192.168.1.112:8765/v1/papers/2017/480/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16). The discussion of numerical rejection uses rational approximations. Here the site calculation needs inequalities in both directions, so it uses explicit upper and lower powers.
* [Exact Error Analysis for Blind Rotation](https://eprint.iacr.org/2026/269), [indexed page 66](http://192.168.1.112:8765/v1/papers/2026/269/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=66). The figure compares a decomposition estimate with measured moments. We instead calculate a separate moment on each parity grid of the actual carry.
* [LEASH, Proposition 4.4](https://eprint.iacr.org/2026/2898), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). The folding analysis uses conditional moments under dependent challenge coordinates. We keep the shared signs and condition only on a disjoint subset of blocks. Its challenge set differs from the one here.
* [Akita, Appendix K](https://eprint.iacr.org/2026/1983), [indexed page 165](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=165). The page bounds the average energy of a fixed source under its challenge law. A fourth moment of a carried digit under earlier selection needs extra arguments.
* [Optimizing HAETAE and SMAUG-T](https://eprint.iacr.org/2026/2066), [indexed page 2](http://192.168.1.112:8765/v1/papers/2026/2066/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=2). The autocorrelation evaluation prompted a check of the Gram decomposition. Our calculation keeps both cross blocks when removing the part measurable on the earlier masks.
* [Improving LatticeFold+](https://eprint.iacr.org/2026/721), [indexed page 10](http://192.168.1.112:8765/v1/papers/2026/721/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10). The sequence of intermediate witness bounds makes an unchanged terminal norm meaningful only after each intervening step is controlled. Here L4 still needs a separate estimate.
* [Refined Evaluation Methods of Decryption Failure Rate](https://eprint.iacr.org/2026/1350), [indexed page 21](http://192.168.1.112:8765/v1/papers/2026/1350/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=21). The weighted chi-squared calculation assumes joint Gaussian noise. The saddlepoint approximation on that page supplies no upper bound on the present discrete tail.
