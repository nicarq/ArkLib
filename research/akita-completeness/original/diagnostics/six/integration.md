# Integrating the shared signs

Fix the earlier tape, points and reached X₂. Write dⱼ for the actual
nonresponse energy in column j. At L2 degree 128 the [fold](../../StockFold.lean)
uses no fresh mask for the opening, images or suffix bits. In the first six
rows let (c,t) = divmod(512r+j,3). Row r supplies plane t of raw source c.
For i in [0,128), put wᵢ = 1 on multiples of four and 2 elsewhere, total 224.
Use site i−sᵣ modulo 128 for row r, with each shift divisible by four.

Write F for the increasing convex majorant in [low_ceiling](../low_ceiling.py)
in probability units before rounding. It dominates the applicable
[rotation table](../../l3/rotation.md) at every attainable integer energy.
Use the average over j and i with weights wᵢ/(512·224) of

    F(dⱼ + 224 ∑ᵣ digit(t,Y(c,i−sᵣ))²).

Round upward to billionths in the calculations. Weighted Jensen bounds the
mean direct price by this average, since each permutation preserves w.
[SixSite.grouped](../SixSite.lean) checks the algebra for arbitrary such
permutations. One can extend the interpolant linearly at its ends. All
letters in the sum use **the same 930 signs**. Take zero on L2 failure.

[SixSite.both](../SixSite.lean) uses the original first-passing identity.
Any B bounding the fresh mean rejection with zero on L2 failure at each
reached history gives the following common bound for exhaustion and the
reached [cap-40 bill](../../RetainedBudget.lean).

    outputMean f r 2 (fun u p x => min 1 (W₂(x) · B(u,p,x)))

Here W₂ is the sum of 4,096 geometric weights. Both charges are at most
one-trial rejection. The theorem requires a price on each reached history,
which may always be 1 on untreated cases. No history is renormalized.
Exponentiating an average price by 4,096 would be invalid. The instantiation
with packed digits, the rotation comparison and all numerical certificates
below are written deductions. The Lean transfer is conditional.

## Fixed supports on the first replay

[fixed.py](fixed.py) and [fixed.cpp](fixed.cpp) use the first history and
the original Random(69) supports, with shifts 20r. Extend both lows and
middles periodically. The signed raw tuple lies in a fixed parity coset
modulo (16,16,256,256). After division of differences by two the reference
group has size 8²·128². For frequency h=(16a,16b,c,d) modulo 128 and
coefficient columns v of the four letters, set

    D(h) = ∑ᵥ dist(h·v,128ℤ)².

The squared Fourier coefficient is the product of cos²(πh·v/128),
at most exp(−π²D/128²) by integrating tan x ≥ x on [0,π/2).
The checker starts modulo 32, branching to all 16 lifts at each doubling.
Distances never decrease, so a box at 40000 can be closed immediately.
Over all 65,536 groups, D is at least 21280 for the four unit middle
frequencies and 40000 for every other nonconstant frequency. Parseval and
Cauchy–Schwarz bound the change in any mean by .008 times its root mean
square under the uniform parity coset. This argument needs no assumption
that the coset is filled.

Charge both highs at square 4 initially. Each middle digit is uniform
on the reference law and each low is uniform within its parity. Convolving
their square counts and maximizing over parities before averaging gives
mean ≤.731 and root mean square ≤1.768. For the high correction use
convexity to double one high square at a time and add one billionth for
rounding. The high letter has coefficient norm squared at most 32586.
The Rademacher tail at 256k−136 is at most
2 exp(−(256k−136)²/(2·32586)) by cosh x ≤ exp(x²/2). For k=3,…,8
multiply by the maximum increment from square (k−1)² to k² in the
doubled price. This gives **<.778** for the fresh price averaged over
all signs at these supports. [02](02.md) and [09](09.md) supersede the
fixed-support restriction for the selected history.

## Dense replay over all supports

[01](01.md) counts signs at fixed supports. [dense_supports.py](dense_supports.py)
also integrates all colex supports. Row 25 has constant value b in {−8,0}
per source. The sum δ from the remaining rows has magnitude at most 75
by summing the largest 31 magnitudes per row. Thus |Y| ≤ 323. Every L2
draw passes and both high squares are at most 1. Row 25 contributes b
modulo 16 because 31 is odd, so the lows depend only on δ.

Condition on all rows except 25. The two middle sites reverse the wrap
signs on exactly the taps in (min site,max site]. On a colex piece
with k free taps below n, z positions inside the interval below n and
g fixed taps inside, the number with h=g+t reversals is
binom(z,t) binom(n−z,k−t). Sum [the joint sign counts](01.md) against
these multiplicities, denominator 2¹²⁹. A relative shift is taken between
the two physical rows supplying middles.

* If both middle residuals satisfy |δ|<16 for b=−8 or |δ|<8 for b=0,
  the middle shift is respectively in {−1,0} or {0}. Indeed 136 plus
  an odd multiple of −8 is divisible by 16. Use Jensen to double one
  low square at a time. For each fixed low and pair of shifts integrate
  row 25, **then** maximize over the allowed shifts. Drop the residual
  restriction on this nonnegative bound. Only single low marginals remain.
* Otherwise charge both lows at 64 and double one middle square at a time.
  Given δ, the single count is binomial with 31 fair signs regardless of
  support. Maximize its mean price over b and δ, then multiply by the sum
  of the two exceptional probabilities. This uses no conditional
  independence between those two events or between lows and middles.

For a scalar residual use subset counting separately in each independent
row. Restrict to the first six complete colex pieces. If j of the
nonzero free taps are used, count their signed sums by descending
cardinality, choose the remaining free taps from the zeros, and give
every unobserved sign both values. Convolve the fixed nonzero signs too.
Divide by 2¹²⁹ and round down to multiples of 10⁻⁸. Convolve the row
subdistributions, rounding down after each product. The integer convolution
is bounded by 10¹⁶. Charge missing mass at the worst low or as exceptional.
Round endpoint prices upward and allow one more billionth for the convex
midpoint. These comparisons give the following ceilings on this one
earlier history.

| Row shifts | Upper price |
| --- | ---: |
| All zero | 1.106339955 |
| 0,20,40,60,80,100 | .952031832 |
| 0,20,40,64,84,104 | .951041606 |
| 0,0,0,64,64,64 | .951041596 |

Only the upper estimates are compared. [05](05.md) proves optimality
of pairing at 64 for the clean middle pairs. None of these replays gives
the mass of earlier histories under an arbitrary request.
