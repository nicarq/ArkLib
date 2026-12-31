# One active T₁ product controls both conditional means

Fix a request and a passing root mask. Choose any nonzero fixed X₁
row t < 60. Use the [128 cells](../../universal/mask.md) starting at
(448 + 128t) mod 1024, wrapping if needed. For each raw L2 response
cell average the low and middle digit squares separately with weights
wᵢ/224, where wᵢ = 1 at multiples of four and 2 elsewhere.

* Each cell's reached expectation is **below 21.601977 per plane**
  including L1 and L2 selection, charging zero on stops.
* At fixed reached X₂, average the conditional expectation of the
  **sum** over those 128 cells. For fresh L2 words, extend the digit
  formulas to every integer. The reached mass above 44, 47 or 50 is
  below 2⁻¹⁹, 2⁻⁹⁰ or 2⁻¹⁶⁸ respectively. On the last good set the
  conditional mean after L2 selection is below 50.238.

This reduces the [conditional mean](../../universal/mask.md) requirement
from four full products to one, including the wrapped group. In
particular, uniformly over requests and ranks, the reached probability
that **all eight** conditional selected means exceed 50.238 is below
2⁻¹²⁷. For nonzero input use the first nonzero fixed row before seeing
the setup. [The root exception](../routes/paired.md#obtaining-one-active-group)
costs at most 2⁻¹²⁸/(1−.0032792826). Zero input gives zero throughout.
This does not bound the realized sum on the returned mask. A single
controlled group leaves the other seven, the high plane and the
[simultaneous L3 event](../routes/interface.md) open.

## Exact reversal and the common shift

For one weighted site let U be the chosen row's contribution on the
uniform digit grid. All other rows contribute a common translation.
Write L(y) = ((y+8) mod 16 − 8)² and
M(y) = (floor((y+136)/16) mod 16 − 8)². These are the actual squares
on passage by [digit](../../StockSource.lean). Run
`python3 -I -B a.py`. The first row extends [the lift calculation](../routes/lifts.md)
to **all** colex ranks, signs and rotations.

| Grid average | L | M |
| --- | ---: | ---: |
| E maxₓ (F(x+U)+F(x−U))/2 | 43 | (47.97299745, 47.97299746) |
| E_grid maxₓ E_word F(x+U), also averaging sites | <21.500020 | <41.875208 |
| Actual fresh signs in all rows | <21.500020 | <21.500020 |

The first row also adds exactly for F = L+M. Its maximizing x may
depend on the signs. The second allows an arbitrary x depending on
the cell and site but common to every word. The last uses the true
translation law, uniformly over how the remaining source cells depend
on this grid. All rows concern a single site averaged by wᵢ/224.

For each [colex cylinder](../../l3/shape.md#the-truncated-support)
and output i, packed slot j reads tap (i−j) mod 128. Its negacyclic
sign is absorbed by the independent sign. [Packing](../../StockSource.lean)
gives 32 singles and 48 disjoint pairs (x+y,y−x) of uniform digits.
Count selected singles s, plus-only pairs a, minus-only pairs b and
doubly selected pairs d. The checker labels each tap absent, fixed
or optional. It enumerates the pair choices by their optional cost
and code a+32b+1024d, then fills optional singles by a binomial
coefficient. Since s+a+b+2d=31, codes never carry. This gives 3128
shapes of total weight 224·2⁹⁸.

The four signed laws are ±x, ±(x+y), ±(y−x), ±2x. In the last case
the two signs select either digit with equal probability. The checker
convolves modulo 128 since the difference is 2U. It encodes masses
as base 2⁴⁰⁰ digits in an integer, reducing powers of the base modulo
the 128th power minus one. Total mass 224·2⁹⁸·512³¹ fits in one digit
even after summation. It then maximizes over all 256 translations.

## Using the actual signs

Write Dₕ(v) = cos(2πhv/256). Conditional on the source and supports,
the characteristic of a signed sum is the product of Dₕ over its
entries. For an arbitrary common translation use the modulus of each
Fourier coefficient of F, doubled except at 0 and 128. With fresh
signs in all rows the characteristic is real, so only real parts
matter. Both constants are 21.5.

For h with j = min(h,128−h) in 1 through 7, every |v| ≤ 16 satisfies
|Dₕ(v)| ≤ D₁(v) since (j+1)|v| ≤ 128. For M the real coefficient at
1 plus the absolute real coefficients at the other such frequencies
is negative by [interval arithmetic](../../l3/certificate.py).
Their entire contribution is nonpositive on every fixed array.
For remaining frequencies bound other rows by one.

For each h < 128 still charged, use the product of |Dₕ| in the
chosen row. Its grid average at fixed shape factors over the four
types. Double selections use E |Dₕ(x+y)Dₕ(y−x)|. At h = 128 keep
the support average inside the absolute value. Its grid second
moment is the probability that two supports agree on every singleton
and on the parity of each pair, by independence of the digit parities.
Given the first support there are at most 2⁴⁸ such second supports.
Cauchy gives the bound 2⁻²⁵. This step requires the same translation
for all words. The checker sums the resulting positive errors,
rounding upward.

## Passing and concentration

For a fixed cell the resulting fresh bound is 21.5 plus a nonnegative
error depending only on that T₁ cell. Its grid mean is below .000020.
The [full product marginal](../../universal/marginal.md) applies at
every chosen row, before imposing L1 success. One cell uses 128 field
words, so multiply only the error by (2³²/q)¹²⁸. All earlier pass
indicators can be dropped on this upper bound. By
[second_admission](../../EarlyAdmission.lean) and
[first passage](../../OutputLaw.lean) divide by 1−.0047198061 for
selected L2 words, by nonnegativity. No conditional grid law after
revealing other cells is required.

For the sum of both squares cap the sum of errors at 85 since
128−43 = 85. The 128 errors are independent on the **full digit
grid** of one T₁ product, even across a row boundary. This uses
[foldParts](../../StockFold.lean) and the bijection of the full
eight-digit representative interval with digit strings. For excess
u and tilt t, the chord bound for the exponential on [0,85] gives

    (2³²/q)²⁰⁴⁸ [exp(−tu/85) (1 + .000040 (exp(t)−1)/85)]¹²⁸.

The checker uses (u,t) = (1,10), (4,12), (7,12). These are bounds
on the conditional means alone. Actual masks reuse signs across sites.
The [work on concentration for sampling without replacement](https://arxiv.org/abs/1309.4029)
suggested checking the replacement assumption. The count above uses
the truncated support directly and imports no paper estimate.
