# L3 with repeated rows in arbitrary positions

The [previous argument](../zerorows/README.md) required the dependencies to lie outside image indices 11 through 1,012. The new argument allows copies in any positions, including pairs that defeat the previous correction test. A second construction gives a bound when 639 distinct rows participate in linear relations.

We bound the **joint probability of reaching L3 and exhausting its 4,096 coefficient attempts** for a fixed admitted input and ordinary query in the [ideal shared setup experiment](../overlap/argument.md#statement-and-scope). All results require [the common hypotheses](rank.md#common-hypotheses), including activity, tail span, combined rank deficit at most 42 and the earlier slot restrictions. The direct 30-variable fp32 [schedule](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. All changes are to the analysis.

| Sufficient additional hypothesis | Joint upper bound |
|---|---:|
| At most 21 extra copies of rows, independent representatives in both CRT fields, any placement | **0.9881%** |
| Same with coefficientwise scalar repair | **0.9410%** |
| At most 25 rows with arbitrary dependencies, the rest independent modulo those rows in both fields | **0.9410%** |
| The 639-row construction below, using only independence on each set of images read | **0.9410%** |

A single class of 22 equal rows qualifies for the third line. The first line includes 21 separate pairs. No distribution on input tables is assumed. These bounds concern one joint event. The conditional probability given arrival at L3 and total rejection require separate estimates. The full completeness claim, including unrestricted roots and transfer through successful L3 selection to L4, remains open.

## Why the argument changes

1. [Rank on correction regions](rank.md). Sort late rows by how many affected images they read. A single late direction can be lost. In one example rows 66 and 77 agree at all 203 correction slots and differ at every target slot.
2. [Low digits](words.md). Cross a native digit boundary while retaining the dependence of the top digit on the carry. Combine masks on copies of a digit before measuring Fourier decay. The estimate uses 17 slots per low column. The example with 21 pairs inside one column has only one singleton there.
3. [Overlapping projections](windows.md). When the full half-output count fails, average over 96 windows of 23 logical coordinates. The weighted average restores the original packed energy exactly. The joint estimate is 9,881 parts per million. A coarser arithmetic check gives 9,932.

## A construction with 639 dependent rows

Assign the 384 required singleton tags and column 2,432 to rows 0 through 384. Put $X$ in column 45 of row zero. Partition rows 385 through 1,023 by their residue modulo 21. In each group give every row except the last its own unused tail tag outside the slot restrictions. Put a one at the same tag in the last row of the group. All unspecified entries are zero. The [constructor](locality.py) uses 618 of the 657 unconstrained tail columns. The last row of each group is the sum of its predecessors. Each group has exactly one relation and every proper subset is independent, as seen by looking at each tag. The 21 groups use disjoint coordinates.

All 1,024 rows are distinct. The two ranks are 1,003. All tail columns are constant polynomials, so they cannot express column 45 using field scalars. They span it over the ring. The [four correction regions](locality.log) each miss at least three members of every group. The 32 sets of response reads each miss at least thirteen. Each marginal is therefore a product of uniform images. Conditioning on all other images instead would determine each of the 639 participating images. This example explains why a separate projection for every estimate matters.

For the three [repeated-row examples](slots.py) give each class a separate tail tag. Use columns missing the two early windows for the shared tags and omit as many unused tags as there are extra copies. Put $X$ at column 45 of the first singleton and use all 598 optional columns of the [earlier family](../zerorows/ranks.md#a-family-of-fixed-tables) on singleton rows. These tables also require polynomial repair. All four constructions use coefficients of magnitude at most one. The five digit planes represent admitted centered words since $\sum_{i=0}^4 128^i<q/2$.

## Verification

Run [the replay script](replay.sh) with Bash in the private research archive. It checks the [20 supporting Lean lemmas](FreeRows.lean) with warnings promoted to errors and compares [axioms](axioms.log). It checks [the rank and Fourier margins](bounds.log), [addresses](slots.log), [local ranks](locality.log), [tariffs](pricesliced.log) and [controls](controls.log). It then runs the earlier replay, including the 11,122,725 scalar inequalities.

The [staging script](stage.py) uses a temporary copy of the pinned assembly and adds the monomial at column 45 to the image, response and opening formulas. The [physical check](physical.cpp) rebuilds 2,880 selected low cells for each of four tables on the same tape. It checks all 255 filters in each of 180 columns. The minimum observed weight is 527 against a required 397. The [log](history.log) records the input digests and the failed full-rank test. These are deterministic checks of placement and arithmetic. The probability argument and its connection to the complete protocol remain written proofs outside Lean.

## IACR Graphify

The [search record](graph.json) contains seven direct matches with the query, source, snapshot, claim identifier, PDF hash and page link. Three particularly useful distinctions came from the indexed PDFs.

* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [Definition 3.7 on page 16](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16), distinguishes uniformity of a single linear image from joint uniformity on independent inputs. This suggested restricting the proof to each actual set of reads.
* [Tighter Bounds for the Oblivious Bit-Fixing Inner Product Extractor on Biased Seeds](https://eprint.iacr.org/2026/654), [Definitions 2.6 and 2.8 on page 15](http://192.168.1.112:8765/v1/papers/2026/654/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15), separates fixed and seed-dependent choices of free coordinates. Here the input and layout choose the retained masks before their supports are drawn.
* [Locally Recoverable Data Availability Sampling with Derived Group Commitments](https://eprint.iacr.org/2025/1851), [equation (15) on page 35](http://192.168.1.112:8765/v1/papers/2025/1851/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=35), organizes recovery around the unknowns that remain in each local group. This motivated counting repeated indices where the correction reads them.

The Akita-specific rank estimates, carry bound, mask count and window calculation are derived here. No external extractor or decoding theorem is assumed.
