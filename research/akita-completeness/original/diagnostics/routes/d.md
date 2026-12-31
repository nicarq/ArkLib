# Why two small half prices do not suffice

The two halves of an L3 proposal can each have standalone rejection
below .2856, and both sums A+B and A−B can nevertheless fail at distinct
sites with certainty **if one forgets how columns share taps**. This
holds even keeping the full joint mask and rotation law within each
column, independence between halves, and sign reversal of either half.
The probability that both halves alone pass exceeds .51.

This is an obstruction to using only these data. The example permutes
mask tuples differently across columns. The [stock response](../../StockSource.lean)
uses the same tuple throughout. Nothing here bounds actual exhaustion
from below or asserts that the example is reached. In particular, the
[mean estimate for the last six rows](b.md) remains valid. A proof
using the two separate prices needs more information, for example the
joint effects of specific taps across columns or the earlier output law.

## Cells and tests

Write A for the first six rows and B for the last six. The five strings
in [d.py](d.py) give the five nonzero physical cells of each half,
with character c encoding 7(c−2). Each has energy 10,143. The checker
inverts each sum and difference in [pack](../../StockSource.lean)
to verify that all logical digits are in {−7,0,7}. These digits and
their negatives fit in every response plane. Any such triple gives
a raw letter in [−1911,1911]. Eight such digits also fit the field
representatives. The [layout](../../StockFold.lean) allows five
nonzero cells in B everywhere. Use rows 7 through 11 for columns
below 80 and rows 6 through 10 elsewhere. Set all other entries to
zero. This uses only local digit constraints. It imposes no field
product, opening, or shared setup equations.

For one half let Xᵢ be its response divided by 7 at rotation i of
one column. Each of its five masks has the original [laterMask](../../StockSampler.lean)
law with 2⁹⁸ support ranks and 31 independent signs. Use these events
only to construct a coupling, without any change to the range test.

    Eᵢ = {Xᵢ mod 128 in [38,90]},   0 ≤ i < 64
    N = ∑ᵢ 1{Eᵢ},   pᵢ = Pr(Eᵢ),   Qᵢⱼ = Pr(Eᵢ ∩ Eⱼ).

Every Eᵢ is invariant under global sign reversal and implies a
magnitude of at least 266. The numerical check below gives

    pᵢ > .017,    ∑ⱼ Qᵢⱼ < 124 pᵢ².

For each tuple satisfying any event assign mass 1/N to each of its
events. By Cauchy the mass received by event i is at least
pᵢ² / E[N 1{Eᵢ}] > 1/124. Thus we can give each i a disjoint
class of probability 1/128 on which Eᵢ holds. For a finite version
pair each tuple with its global sign reversal. Replicate each event
vertex once per required pair, namely 2⁶⁴⁴/128 times. Join each copy
to every pair satisfying that event. The fractional assignment
proves the neighbor count for every subset, so Hall's marriage
theorem gives disjoint classes of whole pairs. Assign the remaining
pairs to another 64 equal classes without constraints.

## Two opposite failures

Sample two independent uniform mask tuples, one per half. Split each
tuple space into 128 equal bins of sign reversal pairs. Call the bin
indices a and b. Index the 512 columns by (h,k,s) with h in {0,1},
0 ≤ k < 128 and s in {−1,1}. The physical order is immaterial.
For each (h,k) apply a permutation of each half's tuple space,
respecting sign reversal pairs and their orientation, so that

* A bin 64h+i maps into class i of the first half.
* B bin (64h+i+k) mod 128 maps into class i of the second half.

This is possible for all i < 64 simultaneously because the specified
bins and classes are disjoint and equally sized. Complete each
permutation arbitrarily on the other pairs. Use the same permutations
for both values of s and multiply the B cells by s. One can distinguish the 256 column
pairs by signed permutations of the five A cells, with the matching
permutation and sign flips applied to those masks. This leaves the
response unchanged and uses only 256 of the 2⁵ · 5! choices. Every single
column still uses independent original mask tuples. The permutations
commute with reversing either half globally.

For any draws take h = ⌊a/64⌋, i = a mod 64 and k = b−a mod 128.
At rotation i both magnitudes are at least 266. One column has
absolute sum at least 532. In the opposite orientation the other
column has that same absolute sum. Both violate [−528,495]. This
also works for the centered test with threshold 512.

## Arithmetic

Run `python3 -I -B d.py` here with clang++ and C++20. This is a
written proof with an integer count and a binary64 error bound.
The two calculations use the [colex recurrence](a.md#weighted-tails-over-all-supports).
For the i-th smallest tap t in the unranking of 2⁹⁸, just before
processing t, replace the prefix accumulator P by P fₜ + eᵢ, where
eᵢ is the degree i elementary symmetric sum on earlier tap factors.
Start P at zero. The two terms respectively include and omit t.

* For the standalone sum take fₜ = z^(2+v) + z^(2−v) with v the
  wrapped tap value divided by 7. Read coefficients by substituting
  z = 2¹³⁶. The largest degree through 31 has total count bounded
  by 2³¹ C(128,31) < 2¹³⁶. Widen the blocks to 648 bits for the
  product of five masks, whose total is 2⁶⁴⁵. Exponent m gives
  response 7(m−310). Summing failures over all 128 rotations and
  multiplying by 512 gives .2855885 to .2855886 for either half.
  The union bound and independence give the joint standalone claim.
* For Qᵢⱼ use fₜ = cos(2π(kv+lw)/128), where v,w are the wrapped
  values at the two rotations. Divide P by 2⁹⁸ for each mask and
  multiply across masks. Fourier inversion weights this product by
  Wₖ Wₗ, where Wₖ is the sum of cos(2πkx/128)/128 for x in [38,90].
  The indicator is even modulo 128. [d.cpp](d.cpp) sums all l and
  doubles terms at k from 1 to 63 by simultaneous frequency reversal.
  Use Qᵢᵢ = pᵢ. After error allowances the largest verified upper
  ratio is between 123.814 and 123.815.

At scale 2¹⁰⁰ five half angles starting at cos(π/2) give c close to
cos(π/64) within two scale units. The map on nonnegative inputs has
derivative below 1/2. The recurrence uₙ₊₁ = 2c uₙ − uₙ₋₁ with flooring
gives the remaining cosines within 2¹⁸ units. Indeed, relative to
the recurrence at c with exact arithmetic the impulse at lag m has
magnitude at most m+1 by the sine addition formula. Replacing the
true cosine by c changes the nth cosine by at most 2n² units by
the same sine bound on the derivative. Set the two exact zeros
explicitly. Thus each cosine and W after binary64 conversion has
absolute error below 2⁻⁵¹.

All terms can be bounded in absolute error by replacing every cosine
and W by the positive majorant one. With these replacements the
normalized colex count is one per mask. In each distributed term of
a frequency product there are 31 inputs per mask and fewer than
400 arithmetic operations per mask along the term, counting the
symmetric sums and prefix. The outer sum has 65·128 terms.
With nearest rounding, no contraction and the checked exception flags,
the error in one Q is below

    8320 ((1+2⁻⁵¹)^12000 − 1) < 10⁻⁷.

The checker uses rational arithmetic after allowing this error in
each entry separately.

Local search returned a [tail comparison for sums on spheres](https://arxiv.org/abs/1602.07995)
and a [norm verification paper](https://eprint.iacr.org/2026/3335).
Neither abstract supplied a joint law across these columns. The
Graphify matches supplied no estimate used here.
