# A necessary test for the signed shift estimate

Use [equation (1)](image_budget.md) with exactly the response split of
[Overflow](../OverflowLaw.lean). For a fixed output write
M(a) = E_b N and U = E_a (1−M(a))₊. For **every** common test and C ≥ B₀
the saving before clipping is at most U, by subtracting g(C−B₀)
from the actual test saving. A smaller C incurs the separate unit
exception. Thus the combined charge is always at least (1−40 U)₊.

## A certificate using shifts

For any subset of the scalar coordinates, lower bound each exact suffix
tail at integer shift s by αᵢ + β(s + 33/2)² with a common β ≥ 0. Only the
range [−2976,2976] is needed, from six masks of 31 signed taps on
letters bounded by 16. The center is the midpoint of the passing
interval with sign reversed. Summing gives M(a) ≥ L(a) where

    L(a) = ∑ᵢ αᵢ + β ‖R(a) + (33/2) 1‖².

No assumption on ranks or independence across coordinates is necessary.
If μ = E L and V ≥ Var L then for every t > 0,

    U ≤ E (1−L+t)²/(4t) ≤ ((1−μ+t)² + V)/(4t).

For 1−L ≥ 0 this follows by subtracting 4t(1−L) from the square.
Otherwise the square is nonnegative. This is an **upper** bound on
saving, hence a **lower** bound on the price. It tests whether proposed
sufficient conditions can work.
[Overflow.saving_moment and moment_cost](../OverflowLaw.lean) assume
the pointwise minorant, t > 0 and E (1−L+t)² ≤ 4tq. They conclude
U ≤ q and charge at least 1−40q including the ceiling exception.
The Gram calculation and the instantiation below are external to Lean.

## Computing both moments

Use whole columns, including all 128 rotations. Write dᵤ for the stacked
negacyclic rotation of response row h by tap i, where u = (h,i).
Each dᵤ has squared length eₕ independent of i. Condition on the six
supports. Since each has size 31, averaging the independent signs gives
the same mean squared norm on every support,

    31 ∑ₕ eₕ + (33/2)² × number of coordinates.

The nonconstant terms in the square are linear or multilinear of
degree two in the signs. Distinct monomials are orthogonal. The
conditional variance of the square is

    33² ∑ᵤ ⟨1,dᵤ⟩² + 2 ∑ᵤ≠ᵥ ⟨dᵤ,dᵥ⟩²

on selected taps, counting ordered pairs. Multiply the full linear
sum by the maximum single inclusion probability. Multiply the full
pair sum by the larger of its square and the maximum same-row pair
inclusion probability. Rescale by β². No uniform-subset substitution
is valid here. [shift_moments.py](shift_moments.py) decomposes the
actual 2⁹⁸ colex ranks into complete initial blocks with forced positions.
It computes all 128 single and 8,128 pair counts. In the pair sum each
relative rotation occurs 128 times up to a sign that vanishes on
squaring. As a control the checker enumerates all 576 pairs of reduced
signed masks and compares the bound 1504 with the variance 4352/3.

For a repeated packed image row with entries divisible by eight, the
checker computes the complete scalar law. For each complete block
multiply factors 1 + z (X^(2−v) + X^(2+v)) for v equal to the
absolute rotated letter divided by eight. Keep the requested degree
in z and include the forced sign factors. The resulting index has
origin 62. The base 2¹⁴⁴ exceeds all intermediate counts. Raising the
row law to the fifth power uses digits larger than 2⁶⁴⁵. Summing the
passing interval [−528−s,495−s] gives the complement of the required
tail. Minimize the residual after subtracting the quadratic over
**every** integer s separately at every rotation.

## Obstruction even when B₀ is below one half

A specific affine observation of the shared setup has the following
property. Fix the ordinary query, the L1 point and the first two
proposals as below. For **every** L2 endpoint, average over the remaining
setup and the **entire fresh L2 proposal**. On B₀ < 1/2 alone the
conditional expected combined charge exceeds

    (1/4) · (2/5) · 2⁻¹²⁹ = 12.8 · 2⁻¹³⁶.

For any C ≥ B₀ there, this is a lower bound on (1)'s integrand averaged
on that part, with no exception payment. For arbitrary C it applies to
the sum of (1) and the ceiling exception. Even the two allowances
together are just 2.5792 · 2⁻¹³⁶. Thus one cannot prove the required
bound separately on every partial setup observation, even restricting
the bill to histories with small unshifted cost. The shifts matter.

### The conditional experiment

Run [shift_replay.py](shift_replay.py). Use the [54-block request](dense.md)
and its earlier masks and points. In the base tape replace the marked
radix-16 words having all digits −8 except a zero in plane 2 by the
seeded digits in the script, retaining that zero. Condition on the same
types of earlier readings as in the [right inverse](dense.md). The
X₁ hash is unchanged. The new X₂ hash is
`83290459c1c94400b2b1008638c03d0d238a4b675e5f5c190da3a3683249ea9e`.
The driver checks the zero compressed inputs, the 2,710 fixed slots,
and the D₁ correction and pivot conditions on **this** X₂. Thus before
the next readings all 38,400 T₂ scalars are jointly uniform. The replay
checks one inverse image. Surjectivity follows from the pivot and
polynomial identities in the right inverse, independently of the replay.

For each X₂ column sum the largest 31 absolute letters per row.
The maximum is 298, so all L2 proposals pass. Specify just the mask
word in row 25 from the fixture. This occurs with probability 2⁻¹²⁹.
For j from 272 to 511 and h below 6, let (k,d) be the quotient and
remainder of 512h+j by 3 in [the fold](../StockFold.lean). For d=0,1
require all X₂ cells in source column k outside row 25 to vanish,
and row 25 to be nonzero. For d=2 require the largest absolute
coefficient from the prescribed mask plus the bound from the other
rows to be at most 119. The high digit then vanishes by
[Stock.digit](../StockSource.lean). Exactly 71 columns qualify.
Select the 34 with largest sum of squares in their six packed response
cells, breaking ties by smaller j. The script reconstructs every cell
and compares it to the original fold. These cells do not depend on the
other 29 masks or the endpoint.

Each selected column contains five images, with padding in row 11.
On each of the 115 T₂ products touched, specify all 128 field values
with digit −8 in the selected planes and zero elsewhere. The checker
verifies the legal representative interval. This extra affine observation
depends only on a predetermined mask, **before** the fresh L2 draw.
It leaves 185 entire products jointly uniform, and the other products
have rank zero. The conditioning is more detailed than just observing
the earlier folds. It need not arise from an intrinsic rank loss.

### Two contributions to the bound

On the specified mask event the selected columns give the exact suffix
law in the certificate above with five copies of pack(−8,…,−8).
These are upper bounds on U in millionths with t = .032, rounded up.
The column headings give β in billionths.

| Columns | Selected B₀ rounded up | 49 | 53 | 56 | 59 | 63 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 33 | .472063 | 50288 | 35516 | 33543 | 35549 | 52219 |
| 34 | .486368 | 23547 | 15146 | 14523 | 16037 | 26495 |
| 35 | .500673 | 9238 | 7548 | 8313 | 9258 | 13054 |

With 34 columns and β = 56/10⁹ we have 1 < μ < 1.003 and
V < .001007. Thus U < .015 and the price exceeds 2/5. This uses
no information about the other suffix cells. The comparison among
choices only concerns the certificate.

For the other columns use the uncapped [direct11](../l3/rotation.md)
bound on expected count with six zero rows. The opening and bit caps
are as in [the image calculation](image_budget.md). Within each column
the nonfixed image values are independent and uniform. Fixed images in
unused planes are zero, so counting additional grid squares only
increases the monotone energy bound. For n cells use the packed square
distribution in [prices.py](../../reference/prices.py) at density
(2³²/q)^(128n). Sum over the three classes
(n, other energy, columns) = (5,14336,80), (4,14560,160),
(5,224,238). This gives a remaining mean below .010023398,
without any independence across columns, openings or bit outputs.
Markov at 1/2 minus the selected baseline leaves probability greater
than 1/4 for B₀ < 1/2. This holds separately for each allowed L2 mask
tuple and endpoint. Multiplication by 2⁻¹²⁹ and the price bound gives
the claim.

### Scope

The extra observation alone costs q^(−115·128) on the earlier part.
Even five specified independent scalars there have probability below
2⁻¹⁴⁰. This calculation gives **no** lower bound near the budget on
the unconditional price and none on true exhaustion. The earlier
[forced-column example](forced.md) already ruled out arbitrary
conditioning at high B₀. Here even B₀ < 1/2 leaves an obstruction.
Any proof using this observation order must pay for the probability
of the observations that fix the shifts and the image values together.

[The matching upper estimate](shift_budget.md) integrates these costly
refinements back into the earlier affine part. It also specifies which
histories remain in equation (1).
