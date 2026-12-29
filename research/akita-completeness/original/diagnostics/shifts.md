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
