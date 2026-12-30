# Integrating both L3 prices over earlier offsets

For [(70)](window_gram.md) write L = 1{P(W)>T} m. Keep the actual
coverage, q₀ and [minimum count on D](band_rows.md). With
T = 499200000000, c = T/512 and the original direct tables V,
a positive charge implies **both**

    U = ∑ⱼ Vⱼ(gⱼ + rⱼ) > T,     B = ∑ⱼ Vⱼ(gⱼ + 583) ≤ T.

Here rⱼ = ceil(Rⱼ/50) for the six response cells in physical column j.
The second inequality is (25) at x = 583. At that value every neighbor
and every omission has identical price. Use the same rounded gⱼ in
both tests. This implication uses [the existing assumptions on D](band_fit.md).
It imposes no new requirement on graphs off D. The count on D is at most
the total H of distinct ordered hits, hence at most 512·511.

## A test with total charge at most 2⁻¹⁵⁰

Fix the points and three fresh proposals of the prior. Use disjoint
affine leaves as in [the joint exposure](joint.md#removing-the-other-image-readings-on-affine-leaves).
Expose setup readings successively through X₂. Each fixed transcript
of affine equations leaves the original tape uniform on its fiber,
since coefficients of each new reading are fixed by earlier readings.
Exact observation of the tape is allowed. Earlier failures can pay zero.
On a passing leaf X₂ fixes the integer Y together with the proposed masks.
One may also use [the anchored reconstruction](window_support.md).
Stock.openingTrace fixes the opening at the given point. Write

    gⱼ = ceil((oⱼ + Gⱼ)/50),

where oⱼ includes the actual opening and the 224 allowance at 80 ≤ j < 272.
G is the energy of the 300 image products. Do not condition on the final
price, D, coverage or P before comparing their joint contribution.

Partition the 64 aligned tiles of eight columns into a nonempty family of
a groups. Within each group select any linearly independent scalar image
readings on the residual affine space. The choices and tilts below must
be fixed on the leaf before seeing the remaining images. No independence
between groups is required. Constant readings can be put into o exactly.
Omitted letters of weight w contribute between 0 and 64w to G. For u,v ≥ 0
use the score in bits

    Sⱼ(g) = [u(Vⱼ(g+rⱼ)−c) − v(Vⱼ(g+583)−c)] / 10⁹.

Given the selected energy in a column, maximize this single expression
over the allowed g interval. Let bⱼ be an upper bound for the base-two
logarithm of the grid mean of two to that maximum. Accept the leaf when

    ∑ⱼ bⱼ ≤ −168 a.                                               (71)

At rank zero use the true prices directly, excluding any leaf with
U ≤ T or B > T. H = 0 is also free at every rank. Other leaves for
which the comparison is insufficient retain L in full.

To prove the test, each group's selected words are jointly uniform in
the field by the equal-fiber argument. Embed each into the 16⁸ grid
using [representative and decompose](../StockSource.lean). The density
cost for any nonnegative integrand is at most
(2³² / (2³²−99))³⁸⁴⁰⁰ < 1001/1000. On this grid eight planes of each
word use distinct independent digits. Every word stays inside its own
eight-column tile, starting at cell 3312 divisible by eight.
Consequently for group I,

    Zᵢ = 2^(∑_{j in I} (Sⱼ(gⱼ)−bⱼ)),     E[Zᵢ | leaf] ≤ 1001/1000.

The inequality first replaces every omitted contribution pointwise by
the maximum, then factors the grid expectation. At L > 0 the sum of
the actual scores is nonnegative, so by (71) the geometric mean of Z
is at least 2¹⁶⁸. The arithmetic mean dominates it, even for identical
groups. Thus the conditional mean of L on an accepted leaf is at most

    512·511 · (1001/1000) · 2⁻¹⁶⁸ < 2⁻¹⁵⁰.

Multiply by the actual leaf masses and sum. The cost applies to all
accepted leaves together. This removes the need to estimate the frequency
of those leaves or the conditional law of their coverage indicators.
Choosing the best proof after exposing a disjoint refinement is valid
only with moments justified on each new leaf.

## Integer certificate and dependence control

Run `python3 -B diagnostics/offset_tile.py` from original. For n = 4
on columns 80 through 239 and 5 elsewhere, the check uses 128n−d selected
words per tile, d ≤ 96n. Rank here means these selections are jointly
independent within each chosen group. Keep 32n single weights, reducing
some double weights to singles if needed, and 96n−d double weights.
The total unaccounted energy is in [0,128d] per plane. This holds even
when omitted words depend on every retained word.

The [integer recurrence](shift_budget.py) counts the grid. For each
score q + h/10⁹ with integer q and 0 ≤ h < 10⁹ use the chord
2^q (1+h/10⁹). Factor the smallest 2^q out of the unnormalized sum and
round the remaining numerator up to an integer. For N/2^e the least
sixteenth-bit upper bound has numerator bit_length(N¹⁶−1)−16e.
This also handles negative scores and exact powers of two.

Use the constructed profile with opening 5200 below column 240, zero
elsewhere, the usual bit allowance, r = 590 every fourth column and
572 elsewhere. At u = 1024, v = 1038 the integer sums of 16bⱼ are

| d | Sum | Bits per group with a = 64 |
|---:|---:|---:|
| 0 | −196820 | 192.20703125 |
| 5 | −177624 | 173.4609375 |
| 6 | −173808 | 169.734375 |
| 7 | −170092 | 166.10546875 |

The test therefore pays through six missing words per tile using only
within-tile ranks. The last line misses the chosen threshold at these
rates. Smaller response ceilings only improve the result.

For a control take just two independent uniform field tiles of sizes
512 and 640 words. Copy each to every tile of its size. Total rank is
1152. For each n the independent grid planes have energy X with the
counts above. The probability all planes exceed or equal 4816n+300
is at least Pr_grid[X ≥ 4816n+300]⁸ − 128n·99/2³², by deleting invalid
words before dividing by their survival probability. The analogous
lower bound applies to all planes at most 4816n−200. Multiply across
the two independent tiles for each test separately. Both products exceed
2⁻²⁴ by rational arithmetic. The high event implies U ≥ 503251081900.
On the low event B ≤ 487471986672 and even the largest complete-graph
row across all 1168 x values is at most 487485933677. Yet the joint
event U > T and B ≤ T costs at most 1.001 · 2⁻¹⁹² by the first line.
The profile demonstrates loss from separating these events. Reachability
of that profile as a stock history is not assumed.

## Stock replay and remaining obstruction

Regenerate [the dense slice](dense.md) with zero L₂ endpoint. Use the
30 successive Random(69) 129-bit words without the earlier replacement.
Recover Y from the four-windows and zero positions. The peak R is 33606
and H is 116544. At u = 8, v = 0 with a single group, the sums of 16bⱼ
are −5542, −3818 and −2006 for d = 0,2,4. The unrefined slice has the
full rank needed at d = 0 by the earlier right inverse. The latter two
values test losses of independent readings. Fixing every product at the
4817-per-cell lift gives U = 409307275505 and B = 331511256785, hence
zero charge on this proposal.

At that same rank-zero lift the original proposal has U = 4911481156395
and passes all graph tests. Moreover [the event in (62)](joint_gate.md)
has probability above 1/32 there and [P exceeds T for every proposal](window_support.md)
for the unconstrained test. On that event even the cheapest graph counts
at least 65556 when required. Thus (71) cannot pay every leaf. This is
a limitation of discarding coverage and earlier mass. It does not lower
bound unconditional honest failure. The exact constant-cell forcing
mechanism already has [a small prior charge](joint_parity.md).

The remaining work is to bound L on excluded-from-test histories under
their actual prior. Keep the separate (33), the 2⁻¹⁴⁵ in (69), the
challenge filter, first-passing law and downstream estimates unchanged.
No part of Retained.Estimates follows from this calculation alone.

## Formal check

The [private Lean scope](OffsetTileScope.lean.in) proves the signed
implication from the two price inequalities, the exponential averaging
step by the tangent at zero, and the leaf charge under the stated moment,
rate, support and count hypotheses. The leaf scores there are the sums
over groups. `offset_partition` proves aggregation over arbitrary finite
fibers, including empty fibers. `offset_debit` allows a second structural
charge of at most 2⁻¹⁵⁰ inside (70), leaving the strict test
2031 / 2¹⁴⁹ on the remainder. The affine domination, rate computation
and application to stock data are written arguments and external
checks. The frozen comparator passed with the target open. The check
reused matching prepared inputs, rebuilt OverflowLaw and EntropyLaw,
and swept 2854 declarations in 125 original modules without sorry or
nonstandard axioms. The [structural extension](offset_structure.md) records the updated
dependency reports, the second allocation and the remaining bound.
