# A. Constructive lower bounds for simultaneous admission

Coordinate faces together cover 82 of 157 regular successes.
Locked groups cover 80 of 84 shifted successes. The conflict graph finds all 169 sparse
and all 132 tied successes. Taking the union of all 22 families covers
256, 169, 132, 84, 140, 0, 4, 12 sign vectors in panel order.
These are lower bounds. A zero bound alone cannot prove impossibility.

Run `python -B a.py` with NumPy and SciPy. Each entry gives distinct certified
signs and the exact count, separated by a slash. A zero denominator means
no successes. The check materializes each family on the sign cube, then
tests set containment against integer enumeration. This exponential
comparison removes any assumption about overlaps. It provides no efficient
counting theorem. LP and assignment tie choices may vary between solvers.
Only exact integer checks admit their outputs.

## Families around anchors

Starting at both signs of each Hadamard row, take up to eight single flips
decreasing the lexicographic pair of maximum and sum of `abs(A s + 1)`.
Keep distinct passing endpoints. Counts are 16, 12, 12, 15, 13, 0, 4, 12.
Thus on edge and blocked, the anchors alone explain the exact matches
of several methods. For each inequality `b s ≤ t` in either orientation,
write `g = t − b s` and `dᵢ = −2 bᵢ sᵢ`. A flip set passes if its sum
of increments is at most g in every orientation.

| ID | Sufficient condition or construction |
| --- | --- |
| a01 | Free coordinates greedily while the sum of their positive increments fits each gap. |
| a02 | Bound every flip set of size at most k by the k largest positive parts. |
| a03 | Charge each flip its largest positive increment divided by the corresponding gap, rounded up to units of 1/256. Forbid positive hits at zero gap. Keep total cost at most one. |
| a04 | Exchange exactly k positives and k negatives. Sum the largest k signed increments in each class. Forced negative increments help. |
| a05 | Merge coordinates into groups that flip together. The sum of absolute signed group totals bounds either orientation. Use 13 as the symmetric limit. |
| a06 | Preserve each signed multiplicity sum among columns equal up to sign. Zero columns are free. The image stays fixed. |
| a07 | Flip disjoint blocks of up to five coordinates with zero signed column sum. Disjointness makes the changes additive. |
| a08 | Delete vertices whose single hit exceeds any gap. Join flips harmful to the same oriented row. An independent set has at most one harmful hit per row. |
| a09 | Walk toward the antipode by minimizing the next maximum centered response. Stop before the first failed step. |
| a10 | Exchange first halves of two anchors if adding the resulting difference to one image and subtracting it from the other keeps both inside. |
| a11 | In each index parity class require even flip count. If the number of positive hits is odd, the unrestricted maximum loses the smallest absolute hit. |

a03 and a08 select the same sets on shifted and regular. They diverge on
sparse and tied. On sparse, a07 uses pair cancellations
and gives the same set as a06. a11 certifies only the zero case.
One parity penalty rarely offsets the full excess.

## Other constructions

| ID | Sufficient condition or construction |
| --- | --- |
| a12 | Drop rows of absolute sum at most 13. Multiply independent component counts in the remaining incidence graph. Return the empty family above four variables per component. |
| a13 | Bin each half image along the largest absolute-sum row. Keep products of bins whose coordinate extrema add inside the slab. |
| a14 | Order columns by nearest neighbor. Summation by parts expresses each row through prefix sign sums times successive coefficient differences, ending at zero. Widen prefix bands while their weighted absolute sum stays at most 13. |
| a15 | Approximate rows by zero or three signed prototypes. Add the absolute error sum to the absolute centered prototype response and require at most 14. |
| a16 | Reduce each row modulo ten times its coefficient gcd, using ten for zero rows. Require every lift within the absolute row sum to pass. |
| a17 | Remove duplicate rows. Each centered square has minimum at least its parity bit b. Failure needs magnitude at least 16 − b. Keep total energy strictly below the sum of these floors plus the cheapest failure increment. |
| a18 | Insert the identity HHᵀ/8 between matrix and signs. Bound each transformed dot product by its sum of absolute terms. |
| a19 | Extend each half assignment greedily by centered maximum then squared norm. Check the completed point. |
| a20 | Optimize linear directions over the continuous slab intersection with the cube. Round each solution at common thresholds and check the vertices. |
| a21 | Check coordinatewise majorities of anchor triples. Majority need not preserve a slab. |
| a22 | Match half images to minimize summed squared centered norm. Only the cross term depends on the permutation. Check each matched point. |

The abstract of [Efficient Algorithms for Discrepancy Minimization in Convex
Sets](https://arxiv.org/abs/1409.2913) suggested using linear objectives to
get partial colorings in a20. The rounding and checks here use no theorem
about Gaussian mass. The local ePrint search supplied no needed premise.

## What would scale

Test a05 on actual fixed supports first. A group partition with k groups
gives exactly 2ᵏ vertices when certified. For d signs a single family needs
d − k ≤ 5 to clear 1/40. A group of size r ≥ 2 uses r − 1 mergers
and contains at most 2(r − 1) signs. At most ten signs can therefore
belong to nonsingleton groups. If deleting the ten largest magnitudes
in any row still leaves an absolute sum above 495, no single such
family clears 1/40. The script checks the analogous singleton floor
for each certified partition.
Measure this obstruction before searching for many disjoint families.

[Stock.three and Stock.response](../../StockSource.lean) and
[Stock.laterMask and Stock.admits](../../StockSampler.lean) require 12
blocks, 31 signs per ordinary support, and 65,536 sites in [−528, 495].
A stock application must include every sampled rank with its actual weight
and handle any repeated positions. It must average the lower count over
supports at each reached output **before** charging the shortfall.
[Retained.third_bound](../../RetainedBudget.lean) assumes the fresh
`firstThree f r shortfall` is at most 2.5792/2¹³⁶. The reduced panel
does not establish that hypothesis or [Stock.Challenge](../../Challenge.lean).
