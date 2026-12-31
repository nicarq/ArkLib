# One input energy for all middle harmonics

For every request and rank, [exhaustion at L3](../../Challenge.lean)
and the reached [cap-40 bill](../../RetainedBudget.lean) are at most

    1 − q^(−1179642),    q = 4294967197.

The saving remains negligible. The [two orientations](../routes/interface.md)
also give the useful-scale comparison

    E G ≥ .33167,    either cost ≤ .66834 + E D.

The joint event D remains open. The .99 milestone would follow from
E D ≤ .32166. No original budget estimate follows.

## A signed harmonic estimate

Use the [joint proof](joint.md), retaining its independent choices of
middle and high sites on the same L2 masks, its simultaneous sign
reversal, high charges, low ceiling and convex guide. Only the middle
charges change. In one fixed raw middle cell let B be the total
squared energy of the input cells across the 30 rows. Extend the
[half-turn notation](../routes/e.md) to Tᵢ₀ = Mᵢ. At fixed B all
harmonics in the same cell share a constraint. We bound their signed
sum before taking a maximum over B.

In [f.py](f.py) each entry of _TERMS gives i,j,b,a, the last two in
billionths. Put w = i²+j². Either combined tap vector for iy ± jz
has squared norm wB across rows, by half-turn orthogonality, and
entries v of magnitude at most 16(i+j) by [second_digits](../../EarlyCells.lean).
Products of cosines C(v) = cos(2πv/256) give the expectations
conditional on supports. Average the two combinations and both orders.

* For b negative the checker verifies C(v) ≥ exp(bv²). Jensen and the
  .246 inclusion bound give E Tᵢⱼ ≥ exp(.246 b w B).
* Otherwise it verifies |C(v)| ≤ 1−bv². On the complete colex piece
  with 126 positions, put A equal to the combined energy in one row
  on these positions divided by w. The arithmetic mean bound on
  products gives an absolute expectation at most exp(−31wbA/126).
  This piece has mass at least 22/25. The logarithm of
  (3+22 exp(−31wbA/126))/25 is convex. Its endpoint bounds at 0 and
  14336 give an upper bound −aA throughout. Multiply across rows.
  For deleted energy fraction δ use the chord in δ to bound
  exp(−aB(1−δ)) by δ+(1−δ)exp(−aB). The weighted mean of δ is at
  most 1/56 by [rotation](../routes/e.md), so
  |E Tᵢⱼ| ≤ (1+55 exp(−aB))/56, also valid at B = 0.

This allows frequencies beyond the region of positive cosines. For
the lower estimates only negative multipliers are used. The checker
bounds the combined expectation at multiples of 32 through 30·14336
by outward exponential recurrence. Between knots positive exponential
terms stay below their chords. For −c exp(−rB) with c positive the
chord error is at most c(32r)²/8 by the second derivative bound.
The resulting ceiling applies separately to both middle cells.

Run `python3 -I -B f.py`. The checker minimizes the signed charge at
each pair of middle costs over all residues up to sign, using lower
cosine intervals for positive coefficients and upper intervals for
negative ones. It recomputes the pointwise intercept with the joint
high charges. Linear programming suggested the coefficients only.

| Rows | Table | Extra | Middle ceiling | Fresh billionths |
| ---: | ---: | ---: | ---: | ---: |
| 30 | 11 | 0 | 18133012 | 358725208 |
| 30 | 12 | 7200 | 46228433 | 971457492 |
| 17 | 11 | 0 | 14922803 | 289017522 |
| 17 | 11 | 224 | 15426195 | 299285271 |
| 17 | 11 | 5600 | 32343845 | 657430512 |
| 17 | 11 | 14336 | 84830903 | 2086595662 |
| 17 | 11 | 14560 | 86650255 | 2148924481 |
| 17 | 11 | 28672 | 223386777 | 10507051608 |

Divide by p = 1−.0047198061 for [first passing](../../OutputLaw.lean)
using [second_admission](../../EarlyAdmission.lean). The first row
bounds the standalone response overflow mean after this division.
The second gives at most .976065 when all extras fit. The actual
extras need not fit. As in [joint](joint.md), the G bound is

    (1−.961 · .358725208/p)(1−.4925614−3·2⁻¹⁴⁹).

## Letting another setup band vary

Start with [the free band 5 event](../routes/sparse.md). Keep the
point restriction. In band 6 allow eight degree-128 polynomials on
source columns 840 through 847 equal modulo q to 256 times ternary
polynomials cⱼ. Keep the rest of this band zero. At every odd 256th
root ζ require

    Σⱼ |cⱼ(ζ)|² ≤ 100²/8.

There are at least 2¹⁵⁰⁰ choices. To count them let each ternary
coefficient be the average of two independent uniform signs. Its
exponential moment at t is cosh²(t/2) ≤ exp(t²/4). At fixed ζ the
real and imaginary evaluation vectors are orthogonal of squared norm
64 by geometric summation. Thus the 16 real outputs have directional
moment at vector v at most exp(32‖v‖²/2). Integrate against an
independent standard Gaussian as in [shape](../../l3/shape.md).
The squared norm has exponential moment at t below 1/64, t positive,
at most (1−64t)⁻⁸. Taking 64t = 1−1/u with u = 100²/(8·64·8)
gives tail at most u⁸ exp(8(1−u)). Union over 64 conjugate pairs.
The number of nonzero coefficients is binomial with 1024 trials
and probability 1/2. Falling below 480 costs at most exp(−2) by
the same sign moment bound. The remaining probability is at least
1/16, each outcome of mass at most 2^(−1024−480).

The [stock layout](../../StockFold.lean) still has 17 possible rows.
The L1 image reads only the first four bands. At these eight columns
row 15 is in the zero L1 image and row 29 is past cell 30535.
Only rows 0 through 14 can contribute to band 6. For each such
row let y be the negacyclic sum of the eight products before the
factor 256. Parseval and Cauchy give

    ‖y‖² ≤ (100²/8) · 8 · 14336 ≤ 11974².

Thus 256y stays in the [representative interval](../../StockSource.lean).
Only planes 2 through 5 can contribute. Charge 14336 for each of
planes 2 and 3. The checker verifies for each possible scalar y that
the next digit has magnitude at most (|y|+136)/256 and the last
at most |y|/1912. By the triangle inequality and packing weights
at most two, the corresponding energies are at most

    2(11974+136√128)²/256² ≤ 5600,    2·11974²/1912² ≤ 224.

Band 6 starts eight cells after band 5 in each image. Its tile
parity differs from every band 5 tile and the opening occupies
only planes 0 and 1. The six extras in table order occur in
290, 28, 15, 171, 4 and 4 columns. The L2 outer and opening products
still read zero prefixes. The weighted fresh rejection bound is
254744144603/256000000000. Dividing by p gives less than .9999.

The event therefore saves at least
2¹⁵⁰⁰ q^(−1179688)/10000 ≥ q^(−1179642) on either cost by the
same first-passage transfer. The count uses no conditional uniformity
of the actual setup after observing X₂. All estimates are written
arguments with arithmetic checks. The local arXiv and IACR searches
gave no direct estimate for these simultaneous digit charges.
