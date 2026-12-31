# Pairing middle digits bounds the response cost

For any fixed request, let R be the contribution of the first six
physical L3 rows to the fresh L3 response. The **reached mean number
of coordinates of R outside [−528,495] is at most .478115273**.
Charge zero on earlier stops. This covers any shared setup and every
rank. It needs no hypothesis on the low digit distribution.

Fix all data before the L2 mask table, with any packed X₂ from logical
digits in [−8,7]. Let Eⱼ be the energy of the first six X₃ cells
in physical column j. For each row of the table below, take the
[direct price](../../l3/rotation.md) at Eⱼ + d. The bound applies in
each column separately, in billionths, including the factor 512. The
fresh cost includes the L2 pass indicator. The last column uses the
first passing L2 mask, with zero cost if all masks fail.

| Direct table | d | Intercept | Fresh | First passing |
| --- | ---: | ---: | ---: | ---: |
| 11 | 0 | 375696496 | 475858661 | 478115273 |
| 12 | 0 | 378364417 | 479247859 | 481520543 |
| 12 | 5000 | 745402609 | 921662483 | 926033181 |
| 12 | 5500 | 797469455 | 981019412 | 985671591 |

For R alone the last six rows are zero, so a small cell is available
in each column. No price hits the table cap. Average the first row
over the 512 columns to get the claimed sum of marginal probabilities.
The [second_digits](../../EarlyCells.lean) hypothesis holds at every
reached X₂. By [second_admission](../../EarlyAdmission.lean) and
[outputMean_step](../../OutputLaw.lean), passing from the fresh price
to the selected cost multiplies it by at most 1/(1−.0047198061).

With the original remaining rows, let Dⱼ be their energy. For instance,
[exhaustion](../../Challenge.lean) and the [cap-40 bill](../../RetainedBudget.lean)
are each at most .985671591 plus the reached mean of

    (1/512) Σⱼ [C₁₂(Eⱼ + Dⱼ) − C₁₂(Eⱼ + 5500)]₊,

where C₁₂ uses probability units. Both costs are bounded by a single
fresh rejection. The increase is open. The bound on R and the
[bound on the other rows](b.md) cannot simply be added because two
in-range contributions can sum outside the range.

## Two letters from one cell

Use the [physical addresses](../../columns.md) and the [packing weights
and sign reversal](../direct_baseline.md). Each column holds two cells
of each response plane. In a cell the weights wₖ are 1 at multiples
of four and 2 elsewhere. The low planes cost at most 28672. This
maximum can occur everywhere for arbitrary packed sources. In the first
29 blocks, fill each logical cell with −8 in positions 0 through 63
and at multiples of four, and zero elsewhere. Set block 29 to zero.
[pack](../../StockSource.lean) then gives magnitude 8 in every active
position. Each raw response sums an odd 29 · 31 terms of magnitude 8,
so the low digit is always −8 on passage. This example concerns
the local digit assumption alone.

In one middle cell, let y and z be the raw L2 responses at positions k
and k+64 modulo 128. Choose k with probability wₖ/224. Define

    Dᵣ(y) = cos(2π r y/256),
    Mᵣ = (Dᵣ(y) + Dᵣ(z))/2,
    Tᵣₛ = (Dᵣ(y)Dₛ(z) + Dₛ(y)Dᵣ(z))/2.

Over k and the fresh L2 draw, without conditioning on passage,

    1 ≥ E M₁ ≥ E M₂ ≥ E M₃ ≥ E M₄ ≥ 0,
    0 ≤ E Tᵣₛ ≤ E M₁ + 1/56      (r,s ≥ 1 and r+s ≤ 4).

For fixed supports, [laterMask](../../StockSampler.lean) gives
independent signs. A cosine of a signed sum averages to a product of
cosines. All coefficients have magnitude at most 16. This gives the
first line and, by expanding cosine products into sums and differences,
the nonnegativity in the second.

For the upper bound let B be the total squared energy in the 30 source
cells for this raw cell. Each tap has inclusion probability at most
ρ = .246 by the [colex count](../../l3/shape.md#the-truncated-support).
For |v| ≤ 16 the checker verifies D₁(v) ≥ exp(−v²/(13000ρ)).
Jensen over supports therefore gives E M₁ ≥ exp(−B/13000).

For either combination ry ± sz, temporarily extend the response
negacyclically so the second position is k+64 without wrapping.
This only exchanges the two signs on wrap. In each row the full tap
vectors for y and z have equal norm and zero inner product. Indeed
the half-turn rotates each pair of entries (u,v) to (v,−u), up to a
common sign convention. Thus the combined tap energy is L = (r²+s²)B.
Let A be the energy in one row after deleting taps 126 and 127,
divided by r²+s². Then 0 ≤ A ≤ 14336.

The complete colex part on taps 0 through 125 has mass at least 22/25.
On this part the average product of the 31 selected cosines is at
most the 31st power of their arithmetic mean by the [pair averaging
argument](../direct_baseline.md). Each combined tap has magnitude at
most 64, where 0 ≤ D₁(v) ≤ 1−v²/4096. Using 1 on the rest gives
the row bound

    3/25 + (22/25) exp(−31 · 2 A/(126 · 4096)) ≤ exp(−A/13000).

The logarithm on the left is convex. The checker verifies the endpoint
at 14336, and equality holds at zero. Multiply across rows. If L > 0
and the two deleted taps across rows cost a fraction δ of L, the
result is at most

    exp(−(1−δ)B/13000) ≤ exp(−B/13000) + δ.

For each deleted tap, summing its squares across k and rows gives L
by negacyclic rotation of the combined vector. Since wₖ/224 ≤ 1/112,
the mean δ is at most 2/112. This proves the mixed bound, also
immediate for L = 0.

## Price of the three planes

Choose one of the two middle cells uniformly and sample the pair
as above. Independently sample a high-plane site with the same cell
and position weights on the two high cells. Write Y for its raw value.
All three letters use the same proposal. Use

    m(y) = floor((y+136)/16) mod 16 − 8,
    h = min(8, floor((|Y|+136)/256)).

On passage h bounds the absolute high digit. Since the half-turn
preserves w, the weighted mean of 224(m(y)² + m(z)² + 2h²)
dominates the middle and high energy at each draw. As in the baseline,
the checker constructs an increasing convex linear interpolation F
at integer knots 0 through 256. It checks F(x/224) dominates the
table price at 28672 + d + x for every integer x from 0 through 57344.
Apply Jensen, then drop the pass indicator by nonnegativity.

For d = 0 use t = .007, otherwise t = .0065. Define

    J(h) = (cosh(t max(0,256h−136)) − 1)
           / (exp(30 · 56 · ρ (cosh(16t)−1)) − 1).

Then E J(h) ≤ 1 by the [high-site exponential moment](../direct_baseline.md).
The numerator is at most cosh(tY)−1. This uses the whole moment once
instead of paying a separate tail bound at each digit.

Run `python3 -I -B e.py` here. The [checker](e.py) verifies at every
pair of residues modulo 256 and h from 0 through 8 that the average
of F(m(y)² + m(z)² + 2h²) under simultaneous sign reversal is at most

    intercept + a(M₂−M₁) − b M₃ + c(M₄−M₃)
      + d₁(T₁₁−M₁) − e T₁₂ + f(T₁₃−M₁) + g(T₂₂−M₁) + j J(h).

The nonnegative coefficients in that order came from a linear program.
The checker recomputes the needed intercept using [cosine intervals
and exponential upper bounds](../../l3/certificate.py). It inverts
upper bounds at opposite arguments for lower bounds. Taking expectations
costs at most the intercept plus (d₁+f+g)/56 + j. The fresh law is
invariant under reversal of every sign, and h stays fixed. No conditional
independence of the letters enters the calculation.
