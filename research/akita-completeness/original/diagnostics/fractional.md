# Fractional tests on uncovered L3 histories

Keep [equation (2)](shift_budget.md). For each request average the
price D over passing, uncovered fresh histories with their original
weights. In all formulas a denotes the first six fresh L3 masks and b
the remaining six. At a completed output x write M(a) = E_b N(x,a,b)
and v(a) = 1−M(a). The required price is

    D = (1−40 U)₊,    U = E_a v(a)₊.

## Exact optimization and cost of grouping

Partition a by a finite label i. Set

    Vᵢ = E_a 1ᵢ v,    Pᵢ = E_a 1ᵢ v₊,    Nᵢ = E_a 1ᵢ (−v)₊.

[Overflow.best_gain and best_attained](../OverflowLaw.lean) show that
the largest linear saving ∑ wᵢ Vᵢ over every vector of real weights
in [0,1] is ∑ (Vᵢ)₊. Choose weight one exactly on nonnegative classes.
This solves the linear optimization for a fixed law. Fractional weights
can still help with excess thresholds on several different outcomes.

[Overflow.class_sum and gain_split](../OverflowLaw.lean) give the exact
loss of using these classes, at **every** rank.

    U = ∑ (Vᵢ)₊ + ∑ min(Pᵢ,Nᵢ).

Only classes containing both positive and negative savings lose
anything. If the classes are chosen after seeing x, the first sum
alone suffices whenever its price meets the budget.
[Overflow.equation_two_of_classes](../OverflowLaw.lean) checks this
implication with the same coverage predicate and zero on a failed
fresh proposal. It leaves the integrated class estimate open.
A proof can also retain any lower bound on the second sum.

## Weights fixed before further setup readings

Now x varies with an unobserved uniform random variable u, for example
the remaining points of an affine setup fiber. Fix the labels and the
weights before observing u. Write Z(u) = ∑ wᵢ Vᵢ(u). For **every** such
choice E Z ≤ ∑ (E Vᵢ)₊. The order of expectation and positive part
matters. A small right side obstructs even the clipped price used in
the fractional comparison. Indeed Z ≥ −65535 since N ≤ 65536, so

    1/40 ≤ Z + 65536 (1−40 max(0,Z))₊.

Split at Z = 0 and Z = 1/40. Thus if ∑ (E Vᵢ)₊ ≤ .024, the mean
clipped price is at least 2⁻²⁶. [Overflow.early_obstruction](../OverflowLaw.lean)
proves this without an independence hypothesis on the columns. The
[separate excess calculation](shift_budget.md) cannot lower this
price, since it replaces the total excess by a sum of positive parts.
This is a lower bound on a proof cost. It leaves the exact D and the
probability of the earlier observation unresolved.

## A conditional obstruction for the paired maximum

Use the [54-block affine slice](dense.md) through X₂. In the L2
proposal of [dense.fixture](dense.py) replace only word 25 (zero based)
by 452176661249311119162533500943612291754. This changes neither X₂
nor the linear map to the 300 images. The original right inverse
therefore still works. The response range is [−124,144]. The first six
rows of X₃ have squared norm 21,887,293 and maximum column energy 52,132.
The [driver](fractional.py) checks the support and sign encoding,
replays the folds and verifies the lift to 38,400 seeded field values.
The lift checks one point. Surjectivity follows from the right inverse.

Let T be the maximum of the six absolute signed sums in the
[paired test](balance.md), with separate intervals [0,63) and [63,126)
on each of the row pairs (0,3), (1,4), (2,5). Use a separate symbol
outside if any support reaches 126 or 127. Allow **arbitrary** weights
in [0,1] on the 64 classes, including nonmonotone weights. Fix them
before revealing the remaining images. This excludes weights that
distinguish sign vectors with the same maximum.

Group columns eight at a time. Suppose at least 53 of the 64 groups
each have joint rank 128n on their own image words, with n = 4 in
[80,240) and 5 elsewhere. Other groups may have any rank. No joint
rank across groups is required. This includes conditioning on all
the words of any 11 groups on the slice above, then choosing the
weights. Keep the same response rows. For every L2 endpoint,

    ∑ₜ (E Vₜ)₊ ≤ .023239 < .024.

Consequently even the best such fixed comparison cannot pay 2⁻¹⁴⁰
conditionally on this part. This includes the old w = 1 comparison.
It does **not** preclude a global proof by these tests. The fixed
L2 proposal by itself has mass 2⁻³⁸⁷⁰. No lower bound on D follows.

### Integer certificate

Run `python3 -B diagnostics/fractional.py` from the parent directory
with C++20 and 128-bit integers. The calculation is a written proof
with integer checks, outside Lean.

* Lower bound the joint overflow count on each class. Fix one
  column j and rotation r. For j < 272 omit all non-image suffix rows
  and pay a factor of 1/2. Conditional on the entire setup, a and the
  image masks, the omitted shift is symmetric by sign reversal of
  its own masks. At least half its mass preserves an existing overflow
  in the same direction. This allows arbitrary dependence of opening
  and compression values on setup. The remaining columns have only
  images and padding in the suffix.
* For each full group use the independent balanced digit grid for
  one column. As in [dense](dense.md), the density is at least
  (16(2²⁸−99)/q)⁶⁴⁰ > .9997. Keep just the first three colex cylinders
  there for each image mask, with total mass m per mask. The packed
  integer recurrence in [dense_law](dense_law.py) includes dependence
  within every pair of letters. It checks the transition polynomials
  by enumeration. Let φᵣₕ be this unnormalized one-row grid cosine
  transform at frequency πh/1024.
* Write Aₜ for the event T ≤ t excluding outside, gₜ for its mass,
  χⱼᵣₕ for the cosine transform of the six response rows with this
  indicator. Sign reversal makes both transforms real. Use the
  [interval Fourier formula](balance.md) for the periodic overflow
  count in column j, summed over rotations,

      64 gₜ mⁿ − ∑_{h odd, 1≤h<1024} k(h) ∑ᵣ χⱼᵣₕ φᵣₕⁿ.

  Periodic overflow implies actual overflow, so this direction needs
  no alias correction. To obtain outside, compute the same quantity
  with all a allowed, including the entire colex prefix, and subtract
  the result for t = 62. Subtraction is on the **same periodic event**
  before applying the density and symmetry factors.
* In units of 1/D₀ with D₀ = 2⁵⁴, the grid cosine error is at most
  three units by [fixed](balance_bound.py) and division. The shared
  [kernel](balance_kernel.hpp) uses the paired recurrence for χ and
  the full support recurrence for unrestricted a. The existing product
  error of 330000 units covers at most twelve factors, each within
  27000 units, including the new grid factors. For every odd h ≥ 41
  the integer test verifies |φᵣₕ| < 10⁻⁴. Since n ≥ 4, |χ| ≤ 1 and
  |k(h)| ≤ 1/h, the discarded error per scalar is at most
  ∑_{h odd, 41≤h<1024} 10⁻¹⁶/h. Add the retained coefficient and product
  errors as in `_error`. The total per eight columns per cumulative
  event is below 2.51 × 10⁻⁸. Subtract twice this allowance from each
  difference before taking its positive part.
* Price classes 4 through 18 and outside. Give all other classes
  their entire mass as saving, less than .007420 in total. In each
  priced class subtract the sum of the smallest 64−k group lower
  bounds from its mass and keep the positive part. This may discard
  different groups in different classes, hence remains an upper bound
  even when only k groups lack rank.

| Groups omitted k | Upper bound on linear saving |
| ---: | ---: |
| 0 | .009304 |
| 3 | .011206 |
| 6 | .014806 |
| 9 | .018181 |
| 11 | .023239 |
| 12 | .025935 |

At 12 this certificate stops deciding the comparison.

## Choosing a statistic by replay

Run `python3 -B diagnostics/response_test.py`. Freeze the lifted tape
at the seeded point above with zero L2 endpoint. Use 8,192 seeded
fresh proposals. The [independent count](response_test.cpp) matches
the physical replay on every proposal, including opening and bits.
All predictors use only the response R(a) from the first six masks.

For each n = 4,5 form an approximate suffix law from n copies of the
rotation-zero grid distribution above. Round down on the 48-bit grid
after each convolution, then normalize. For each scalar use the mean
overflow probability at shifts ±|R|, rounded down at 36 bits, and
sum to obtain P(a). This predictor omits opening and bits and uses
one orientation. Only the **choice of weights** uses this approximation.
The table shows observed means of w(a)(1−N) rounded down.

| Test | First 4,096 | Last 4,096 |
| --- | ---: | ---: |
| All | −4.616456 | −4.832764 |
| T ≤ 6 | −.080079 | −.038819 |
| Mean R² ≤ 7900 | .041503 | .047363 |
| At most 550 magnitudes above 240 | .077636 | .068603 |
| P ≤ 1 | .097900 | .095458 |
| Clamp 1.5−P to [0,1] | .087613 | .088795 |

These are diagnostics on one output. The response predictor merits
a proof attempt because it separates masks within a maximum class
and directly estimates the quantity in the optimal choice of weight.
The data establish neither a positive saving for this output nor a
tail bound for the full experiment.
