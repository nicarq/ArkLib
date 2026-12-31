# The last six rows cost less than one half on average

For every fixed request the mean of [B₀](../image_budget.md) on
[reached outputs](../../Challenge.lean) is **below .492562**. This is
the sum of the 65,536 marginal overflow probabilities with the six
response rows set to zero, paid as zero on earlier stops. It retains
the other six rows, including the opening, all 300 image products and
the compression bits. The same setup is used throughout. This removes
the need for a hypothesis on the mean of B₀ even when the residual
rank after observing X₂ is zero.

Let dⱼ be the actual energy of the last six rows in column j and
z = ⌊j/8⌋. Average the [direct prices](../../l3/rotation.md) at
dⱼ + H(z) over the 512 columns, with zero on earlier stops. The
table gives upper bounds on the mean before clipping. The six entries
of H apply on successive tile intervals cut at 0,10,22,30,42,62,64.

| H | Price | Three fresh passes | First passing |
| --- | --- | ---: | ---: |
| 0 everywhere | direct11 | .4886209 | .4925614 |
| 4000 everywhere | direct12 | .9161168 | .9235049 |
| 0, 8500, 17000, 12000, 3500, 12000 | direct12 | .9487233 | .9563743 |

The first row bounds B₀ because a zero response row qualifies for
the small-cell estimate and the table cap never binds at these
energies. The other rows allow some response energy. For example,
[exhaustion](../../Challenge.lean) is at most .9235049 **plus** the
reached mean of the positive part of the increase in the direct12
average on replacing 4000 by the actual response energies. Indeed
exhaustion is bounded by one-trial rejection. The same applies to the
[cap-40 bill](../../RetainedBudget.lean). No bound on that increase
is proved here. The L3 allocation and all later obligations remain open.

## Earlier comparisons used

Work first with the three fresh draws and their pass indicators.
By [the layout](../../StockFold.lean), tile z has the images indexed
by (30+i) mod 64 = z, with X₂ source row ⌊i/10⌋. Each contributes
its eight planes to the eight columns. Use these written estimates
separately on the original setup.

* [Grouped](../../universal/grouped.md) covers 90 products on rows
  12,13 and 16–22. [Innovate](../../universal/innovate.md) covers
  the 36 products on bands 4–9 of rows 23–28.
  [Planeall](../../universal/planeall.md) covers the 24 remaining
  products of those six rows. Thus 150 fixed products each have a
  comparison per plane to the full 128-word grid, allowing structural
  zeros. Each tile has n = 2 or 3 of them.
* On each of rows 0–5,10,11 use the three distinct bands of
  [Endtriple](../../universal/endtriple.md) and the additional band
  of [Fourthpair](../../universal/fourthpair.md). These choices can
  depend on the earlier data. The triple costs a factor 3 on its
  field comparison. Each balanced 64-word half of the fourth costs
  a factor 12. These are fresh comparisons as in
  [Ordinary174](../../universal/ordinary174.md).
* Charge each of the other 118 products at 14336 per plane, including
  all ten products of row 29. No law of these products is needed.

Use a common good submeasure before the L2 opening point, dropping
all passage indicators only when applying the individual comparisons.
The exclusions cost less than 2⁻¹³⁰ in total, even allowing
2⁻¹⁴⁹ for the 24 late images, 59·2⁻¹⁴⁹ for the triple comparisons,
76·2⁻¹⁵⁰ for the fourth bands and the two fixed-list exclusions
below 2⁻³¹⁸ combined. All comparisons here concern individual
nonnegative tests. None must hold conditionally on the other images.

## Three arithmetic steps

Run `python3 -B b.py` in this directory. The [checker](b.py) uses
integer and rational arithmetic. For the chosen table form P by
linear interpolation of the maximum of supporting candidate lines
at 50-unit knots. It checks increasing slopes, domination of the
next table value at every knot, range [0,64] and slope at most .004
through all energies used. Thus P dominates upward rounding.
The charge on the excluded mass is at most 64·2⁻¹³⁰.

**Selected products.** Cap each of the 32 selected plane energies at
6900 for the main calculation. Add .004 times its excess back.
Write η = 2³²/q, q = 2³²−99. Let Gₘ be the sum of m independent
uniform digit squares on [−8,7] with m/4 single weights and 3m/4
double weights, and let

    Lₘ = ηᵐ E[(128 Gₘ/m − 6900)₊].

The factor comes from extending the q representatives to all
eight-digit strings. By convexity the excess of the fourth product
is at most the mean of the excesses of its doubled halves. The
total charge on the column average is therefore at most
.004 (8/64) (9 L₁₂₈ + 12 L₆₄) < .000163. The factor 9 counts
all three entries of the triple at density 3.

**Openings.** Take the actual earlier data before the L2 point.
The opening at z < 30 has total weight 224. Apply Jensen to its 128
individual digit squares with their weights divided by 224. Each
resulting term uses 224 times one square. By the
[single-coordinate argument](../../../images/partial.md) with ten
variables, the corresponding field word is constant or uniform
outside a bad event of probability at most 9/q⁴. Indeed each physical
coordinate is a trace of a multilinear polynomial over the quartic
field by [the embedding](../../StockSource.lean). Choose a variable
with nonzero coefficient polynomial. It has degree at most nine in
the others and off its zeros the trace is a surjective affine map
on the last independent variable. In the constant case evaluate at
a Boolean vertex to get a packed input in [−16,16]. The digit
magnitudes are bounded by 8,1,0,0,0,0,0,0. The case is the same on
all eight planes of that word.

Write x for all other energy including the 224 bit allowance
on 10 ≤ z < 34 and H(z). For any h ≥ 0 use these three prices,
respectively on plane 0, plane 1 and each remaining plane,

    U(x) = (1/16) Σ_{i=−8}^7 P(x+224i²)
    max(U(x), P(x+14336)−7h)
    max(U(x), P(x+224)+h)
    max(U(x), P(x)+h).

The constant adjustments sum to zero over the planes even at
different x. For the nonconstant case add 64(η−1+9/q⁴) to the
average. This handles all dependence on the setup in the choice of
case. On tiles without opening simply use P(x).

**Uncertain positions.** Assign each of the eight selectable rows
a number aᵣ. In the local bound add aᵣ for each selected product.
Since every row has four selections, subtract 4 Σ aᵣ / 64 from the
global average. On each tile maximize the adjusted bound over the
subsets of eligible products. At a given size k the k largest aᵣ
suffice. In each column use

    x = H(z) + bit allowance + sum of n fixed energies
        + 14336 (number of other images) − (14336−6900) k,

where the other images include the k selected ones. The resulting
maximum is increasing and convex in the fixed sum. Jensen replaces
that sum by n times one fixed energy, averaged over the n choices.
Integrate each such term with η¹²⁸ times the law of G₁₂₈.
This is the only step using the fixed-product marginals.

For the subtraction on a submeasure, extend the good passing
submeasure to mass one with dummy rows of zero fixed energies and
any four eligible selections per row. The bound before adding aᵣ
on the dummy rows is nonnegative. The extended marginal comparison
still holds for increasing nonnegative tests F by applying it to
F−F(0) on the original good rows and then adding F(0). This also
handles structural zeros. The excess and opening corrections need
only the original passing submeasure.

The values of aᵣ and h in `_FITS` are in thousandths. Any choices
would give a valid inequality. The checker prints the gross charge,
subtraction, excess, opening correction and both totals in units
of 10⁻⁷ rounded up. [Stock.third_output](../../OutputLaw.lean)
applies to the positive price on the actual output and accounts
for the factor 1/.992. The arithmetic check assumes the cited
written comparisons. It does not formalize them.

The local search found [a finite-field rank model](https://arxiv.org/abs/1404.3250)
with independent entries and a [projected-norm completeness calculation](https://eprint.iacr.org/2026/2146.pdf#page=25)
with independently sampled projection cores. Neither provides the
needed shared-setup law. No probability estimate was imported from them.
