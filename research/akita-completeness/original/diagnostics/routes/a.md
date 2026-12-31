# Counting admissions with a common sign weight

The [dense replay](../breadth/stock.md) has **L3 admission above .065**,
including the full support law. Its rejection probability is below .935.
The earlier conditional tree charged 2.401237009 on one support tuple.
The bound here applies to the original [admission](../../Challenge.lean)
on the saved output, averaged over supports. It says nothing about that
particular tuple.

View each physical column as a vector of 12 cells of 128 integers.
Let D consist of the 400 distinct columns of the dense replay.
The following bounds hold with arbitrary dependence between columns
and for every setup rank. Each row describes a separate sufficient test
on **all** columns of one output.

| Permitted columns | Admission above | Exhaustion and cap-40 bill below on this output |
|---|---:|---:|
| Convex hull of D | .065 | 2⁻³⁹⁷ |
| Convex hull of D plus an ℓ₁ ball of radius 12 | .029 | 2⁻¹⁷³ |
| Convex hull of all signed negacyclic rotations of D | .029 | 2⁻¹⁷³ |

The [response](../../StockSource.lean) is linear. Every tap is 0 or ±1.
An ℓ₁ perturbation of 12 changes each response coordinate by at most 12.
Rotating all 12 cells by the same amount rotates the response with the
same negacyclic wrap. Thus it suffices to keep all responses for D in
[−528,495], [−516,483] or [−495,495] respectively. The same proposal
works simultaneously throughout each class. The bill follows from
[Retained.bill_eq](../../RetainedBudget.lean) because 40 times either
lower bound exceeds one.

## One weight for the entire union

At h = 3, [masks and laterMask](../../StockSampler.lean) give 12
independent masks. Each has a uniform support rank below 2⁹⁸ and
31 fair signs. There is no spectral test. Group the masks by block
index as (0,3), (1,4), (2,5), (7,8,9,10). For each group take two
sums S of its signs, one for tap positions 0 through 63 and one for
64 through 127. Positions refer to the physical taps before rotation.
Set ω = 2π/640. Use phase p = 20 on the pairs and p = 14 on the
last group. Let W be the product over the eight sums of

    (1 + cos(ω p S)) / 2.

Rows 6 and 11 are unweighted. The groups reflect the paired response
planes and four identical image rows of this output. Bounds hold for
any such grouping. For a physical response Y at a site of D and the
two positive failure thresholds t and u, use

    admission ≥ E W − ∑sites E[W (1{Y ≥ t} + 1{Y ≤ −u})].

Indeed 0 ≤ W ≤ 1. This discounts proposals with large common sign
fluctuations at a cost paid once for all sites. No independence among
failure events enters the inequality. Global sign reversal preserves W
and exchanges the lower tail with an upper tail at u.

To compute E W, let H count the taps in the first half of one mask.
On each [colex piece](../../l3/shape.md#the-truncated-support), count
free positions by the two binomial coefficients for the halves, then
add the fixed positions. For a group of size b put c = cos(ω p).
Averaging the independent signs first gives the group factor

    (1 + (E cᴴ)ᵇ + (E c^(31−H))ᵇ + c^(31b)) / 4.

Multiplying gives E W > .13056. The checker uses rational lower
endpoints for the two positive cosines.

## Weighted tails over all supports

Let r = 33/32, M = 640 and zₖ = r exp(iωk). For threshold t use

    Lₖ(t) = (1/M) ∑_{j=t}^{t+M−1} zₖ^(−j).

For any integer y the sum of Lₖ(t) zₖʸ over k = 0,…,M−1 equals
r^(y−j) for the unique j congruent to y in that interval. This
majorizes 1{y ≥ t}. Add the prices at t and u, then double the
interior terms k = 1,…,319 and take real parts to combine conjugates.

For each group expand each half weight in frequencies −p, 0, p
with coefficients 1/4, 1/2, 1/4. For one of the nine frequency
pairs let lⱼ denote the frequency for tap j's half. If vⱼ is that
tap's wrapped coefficient in Y, sign averaging at that position gives

    aⱼ = (zₖ^vⱼ exp(iω lⱼ) + zₖ^(−vⱼ) exp(−iω lⱼ)) / 2.

The mask transform is the mean of the product of aⱼ over the chosen
support. Compute elementary symmetric sums in ascending position
order by adding aⱼ times the preceding degree, updating degrees in
descending order. At the i-th smallest position j of the unranking
of **2⁹⁸**, before updating these sums, replace the prefix accumulator
P by aⱼ P + eᵢ, starting at zero and numbering i from 1. The first
term fixes j and uses all lower prefix choices. The second omits j
and takes every i-subset below it. After 31 updates divide by 2⁹⁸.

Multiply the mask transforms within a group **before** averaging the
nine terms. Multiply independent group results and the two unweighted
rows to get E[W zₖ^Y]. For k above 9 retain only the four identical
rows' weighted transform. Bound the remaining product in modulus by
its unweighted positive transform at r by the triangle inequality.
The four identical rows are evaluated at every frequency and rotation.
This saves repeating the high frequencies on every column.

| t, u | Upper charge through k = 9 | Upper charge for the rest |
|---|---:|---:|
| 496, 529 | .06480 | .00001 |
| 484, 517 | .10131 | .00001 |
| 496, 496 | .10085 | .00001 |

Allow a further .00010 for all numerical errors in each row. Subtract
from .13056 to obtain the displayed admission bounds.

## Numerical checks

Run `python -I -B a.py /tmp/l3base` with the
[breadth environment](../breadth/README.md) and its hash-checked
`1/third.i8`. To regenerate the file, run the following in this
directory with an empty destination.

```sh
mkdir -p /tmp/dense-input/1
(cd ../breadth && python -B -c 'from stock import Path, _layout; _layout(Path("/tmp/dense-input/1"))')
python -I -B a.py /tmp/dense-input
```

[Python](a.py) computes the scalar bounds and builds the inputs to
[the C++ sum](a.cpp). These are written deductions with a binary64
error allowance. No floating optimizer or Gaussian approximation enters
the bound.

* At scale 2¹⁰⁰ start from cos(π/5) = (1+√5)/4 and halve the angle
  six times using integer square roots. The cosine error stays below
  4 scale units since each half-angle map has derivative below 1/2
  here. The sine exceeds 1/128, so its square root calculation loses
  fewer than 1,100 units by subtracting squares. Each complex root
  multiplication then costs below 2,300 units including rounding,
  by induction while the computed norm is at most 2. All 640 roots
  have error below 2²⁴ units. Discount powers are floored at the same
  scale. Before conversion the total absolute price error over the
  642 components is below 10⁻¹⁸ by summing these errors. Their absolute
  sum is below .000002. The tap inputs have complex error below 2⁻⁴⁸
  after conversion, since r¹⁶ < 2.
* For a set of rows let B be its unweighted transform at r. The
  [prefix inclusion bound](../../l3/shape.md#the-truncated-support)
  gives B ≤ exp(c E), where E is the sum of all squared entries and
  c = .246 (cosh(16 log r)−1)/256. Expand the nonnegative excess
  factors and compare even powers at each magnitude with 16.
  The checker repeats all inclusion counts and bounds exp(x) by
  (1−x/1024)⁻¹⁰²⁴. Thus B < 50000 for the whole column and B < 15
  for the four shared rows.
* Binary64 uses nearest rounding with contraction disabled. The
  program checks arithmetic exception flags in every worker. Each
  complex addition or multiplication costs at most 2⁻⁴⁸ times the
  sum or product of the operand magnitude bounds, respectively, by
  the real operation count. Replace each tap by cosh(vⱼ log r) ≥ 1
  as a positive majorant. The recurrence has only sums, products and
  exact binary scalings. A monomial on one mask contains 31 inputs,
  at most 31 multiplications and at most 128 additions along its path.
  Even counting 400 error factors per mask and 500 more for combining
  all rows and group weights gives (1+2⁻⁴⁸)⁵³⁰⁰−1 < 10⁻¹⁰. By
  distributing the positive majorants this bounds absolute transform
  error by 10⁻¹⁰ B, including when the true transform vanishes.
  The added 10⁻⁸ in the high-frequency shared norm covers both
  components there.
* The positive envelope, price multiplication and summations need
  fewer than 600000 additional rounding factors per term, even for
  serial summation of all 51200 sites and ten frequencies. With the
  exact price input error above, a conservative total error is below
  51200 · 50000 · (10⁻¹⁸ + 10⁻⁸ · .000002) < .00010. Here the
  high-frequency price uses the sum of absolute components, so the
  complex transform norm bound can cost a factor two, covered by
  the 10⁻⁸ allowance.

## What remains

For any input, let m be the original probability of reaching L3 in
either larger class. The table yields an exhaustion and bill upper
bound of 1 − (1 − 2⁻¹⁷³)m, by charging one elsewhere. No lower bound
on m for arbitrary inputs follows. In particular this does not discharge
[Retained.Estimates.third](../../RetainedBudget.lean). A shared setup
can still place its mass on outputs outside the classes.

The local arXiv search on Rademacher sums returned a
[scalar tail comparison](https://arxiv.org/abs/1007.2137).
Neither that abstract nor the local IACR Denseon and Graphify matches
supplied an estimate for this common weighted union. The calculation
uses the finite identities above.
