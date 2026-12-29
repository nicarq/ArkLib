# Uniform L2 images on a structured prefix

## Decision log

* **Target.** Keep [the original challenge](../Challenge.lean). The comparison in
  [reachability](../reachability.md) survives rechecking. For each fixed request,
  let μ₃ integrate over reached L2 outputs, including the tape and points.
  The exact tests are μ₃R₃ and μ₃T₃⋯Tₕ₋₁Rₕ for h=4,5,6. Here Rᵢ=(1−pᵢ)⁴⁰⁹⁶
  and Tᵢ applies [one fresh passing step](../OutputLaw.lean) with weight
  ∑ⱼ₌₀⁴⁰⁹⁵(1−pᵢ)ʲ. The tests are necessary and sufficient for given stage
  allowances. The allowances must work simultaneously for all requests.
* **Choice.** The maximum and third-exceedance premises fail on rank-one
  requests. Integrating the exact retry tail removes both premises but
  does not control T₃ by 40. Use [the retained law](../RetainedBudget.lean)
  to test the actual shortfall while keeping selected continuations below
  the threshold. The fresh third target is 2.5792 × 2⁻¹³⁶. The remaining
  three fields are unchanged.
* **Next question.** Could summing exact marginal rejection probabilities
  suffice after averaging all the image words on each earlier setup slice?
  The [seven-block construction](shared.md) only gave a fixed tape.
  Test this stronger method with the original uniform setup conditioned on
  linear observations through X₂, averaging the entire L2 proposal.

## A slice with all 300 images free

Run `python3 -B diagnostics/dense.py` from the parent directory.
The [fixture](dense.py) specifies 54 distinct pairs (g,s). For each set the
coefficient at 2048(512g+⌊s/5⌋) to 128^(s mod 5), and all others to zero.
[Stock.native](../StockSource.lean) produces a unit at offset zero in each
specified slot. The ordinary query and L1 endpoint are zero. All s exceed
4, so the root opening vanishes. The active root words and L1 words are
decoded by [physical.py](physical.py). Inactive blocks may take word zero.
Place these proposals first. Their ranges are [−1,2] and [−36,36].
The third replay proposal and zero L2 endpoint are only for a check.

Use the base tape in the fixture. Condition on the values of the following
linear readings, keeping every other degree of freedom uniform.

1. [The driver](dense.cpp) fixes degree-2048 slots for active root inputs
   and nonzero X₁ columns. These suffice for the images and for the product
   with the response in `aQuotient`, since masks preserve columns.
2. Fix the degree-256 slots hit by nonzero outer image digits, with the
   slice offsets in [Stock.outerProduct](../StockFold.lean). Both early
   stages have one outer row per slice. The union with step 1 occupies
   2,710 degree-128 slots.
3. Keep the entire formal D₁ opening product modulo q at its base value.
   This preserves both the reduced output and its upper quotient. D₀ is
   zero. At both stages the compressed suffix is zero in the replay,
   including the first bit strings, so compression introduces no further
   reads with nonzero multipliers. These observations fix X₁ and X₂.
   Their choice can be made successively, since each new multiplier is
   determined by the preceding observations.

On this affine slice, write X₂ as 30 rows of 1,024 polynomials. Each of ten
bands of tape gives 30 products modulo X¹²⁸+1. The following right inverse
works for **every** requested image difference.

* In bands 1 through 9 use 30 pivots each outside the fixed slots.
  [The polynomial checker](polynomial.py) verifies every pivot inverse
  modulo X¹²⁸+1. No irreducibility assumption is needed.
* Correct the change to D₁ using the degree-256 keys beginning at small
  slots 384 and 480, outside the fixed set. The opening has 28 nonzero
  multipliers of degree at most 80. The two chosen multipliers a,b have
  degree 80. For the negative change r of degree at most 335, take
  u = (a⁻¹ r mod b), v = (r−ua)/b. The inverse is checked and the
  lengths are at most 80 and 256 respectively.
* Add (hb,−ha) to (u,v) for h of degree below 128. This keeps D₁ fixed.
  Row 12 has zero multipliers at slots 385 and 481. On that row the map
  from h to the band-zero image change has 128 nonzero field pivots by
  elimination on the monomial basis. Solve for its residual.
* Row 12 vanishes outside the D₁ slots in band zero. Solve for the other
  29 rows with 29 unit pivots avoiding those slots and the fixed set.

Thus the image map is onto. Translation identifies all its fibers, so the
38,400 field words are jointly uniform **on this slice**. A deterministic
replay through the folds also matches a seeded target word for word and
preserves the two earlier witness hashes. That replay checks the code.
The right inverse establishes the distributional claim. It gives no
lower bound of interest on the probability of the conditioning event.

## Averaging all fresh L2 masks still leaves a marginal obstruction

For this slice and **every** L2 endpoint, with S the fresh L2 pass and
U the [marginal price](shared.md), the following inequality holds.

    E[1_S U(X₃) | slice, earlier proposals and L1 point] > 5 × 2⁻¹²⁸.

Here λ(x) is the mean number of out-of-range coordinates on one fresh
L3 proposal. U(x) = (1−40(1−λ(x))₊)₊. This is a lower bound on the cost
of using a particular **upper bound** for rejection. It supplies no lower
bound on the true shortfall, on the frequency of this slice in the whole
experiment or on exhaustion. The numerical constants below are checked
by `python3 -B diagnostics/dense_law.py` using integers and fractions.

### Reducing the number of coordinates

For a fixed source column, sum over 30 rows the largest 31 absolute
letters per row. The maximum over the 1,024 source columns is 323.
This bounds every coefficient in absolute value, so [L2 accepts](../StockSampler.lean)
all masks, including the first. Call k clean if in both source columns
k and k+512 the only nonzero cell is row 25, constant −8. For exactly
74 indices j in [272,512), both 171j and 171(j−1) modulo 512 are clean.
Indeed 171 inverts 3 modulo 512. The layout of [foldParts](../StockFold.lean)
puts the response digit d of column k in cell 3k+d. Thus each such j
receives two identical low cells and two identical middle cells in four
distinct rows among the first six. The two high cells may vary.

The opening occupies cells [3072,3312), images [3312,5712) and bits
[5712,5904). Rows 6 through 10 in these 74 columns contain five image
cells, each with one digit of 128 distinct words. Different rows here
use disjoint words since their cells differ by at least 512 and the eight
planes of a word are consecutive cells. Row 11 is padding. No independence
between columns or between rotations will be used.

### A family of fresh proposals

In L2 row 25 place seven disjoint adjacent (+1,−1) pairs in [0,36),
exactly two starting at multiples of four. Place +1 at each index 36
through 52. The recurrence in `count` either omits the last position or
uses the pair ending there. It gives 520,338 distinct supports. Each has
one prescribed sign word and rank below C(53,31) < 2⁹⁸. Hence their exact
mass is 520338/2¹²⁹. The other 29 masks stay unrestricted.

On a clean cell the response at index i is 136−16Cᵢ, with Cᵢ the signed
prefix sum through i. The low digit is −8. The middle digit is the
balanced residue of 9−Cᵢ modulo 16. Its first 36 entries are −7 except
for a −8 at each pair start. Its next 17 entries are the balanced residues
of 8 down to −8. The rest are −8. In [pack](../StockSource.lean) two
changes affect singletons and five affect separate pairs with a fixed
second letter −8. The absolute histogram is therefore common to the
whole family. Packed low and middle energies are 14,336 and 12,371.
The driver checks the four cells against the templates on the example.

### Lower mass for each of 128 rotations

Fix the fresh L2 masks in this family and one selected column and rotation.
The two high cells use separate L3 masks. Condition on them, leaving an
arbitrary integer shift. Negacyclic wrap signs elsewhere are absorbed by
the independent fair tap signs. The remaining nine masks are independent.
The following computation keeps a subdistribution for their sum.

1. For low and image rows retain three disjoint subsets of the colex
   prefix. Choose 31 below 126, or 30 below 122 with 126 forced, or
   29 below 121 with 126 and 122 forced. The last rank of each subset
   is below 2⁹⁸. In a known cell a tap on v contributes the two monomials
   of degrees 16±v. Multiply while tracking how many taps were selected.
   Normalize by 2¹²⁹. For each middle row retain just the first subset.
   Rotation removes two letters from the common histogram. Take the
   coefficientwise minimum over all feasible pairs of omissions. Each
   individual coefficient is then a lower bound for every family member.
2. First compute the image rows for independent uniform balanced digits.
   Packing gives 32 singletons and 48 independent pairs (U+V,V−U).
   The two coordinates of a pair are dependent. Track whether each tap
   is unavailable, optional or forced. For a pair transition selecting
   t>0 taps, enumerate both digits and all t signs with multiplicity
   256^(t−1), shifting the exponent by 16t. This gives denominator 512
   per selected tap. The checker compares the optimized transitions to
   exhaustive enumeration of all nine availability patterns. Normalize
   the row by 2^(98+9×31).
3. The row polynomials use digits of 144 and 400 bits. Even counting
   all subsets through 31 taps, C(128,31)×2³¹ and C(128,31)×512³¹ fit.
   The checker verifies the total signed mass and symmetry. Round each
   coefficient down to units of 2⁻⁴⁸. Convolve the two low, two middle
   and five image laws, rounding down after each product. The 104-bit
   radix exceeds the maximum convolution coefficient 2⁹⁶. Take the sum
   of coefficients outside the heaviest window of 1,024 consecutive
   integers. This is the minimum over shifts of the mass outside
   [−528,495]. It is monotone in every coefficient.
4. Sum over 128 rotations and multiply by 74. The resulting lower bound
   on the uniform-grid mean is 84846133906251/70368744177664 > 1.2057.
   For one digit of an actual uniform word, at least 2²⁸−99 preimages
   remain because the q representatives omit just 99 balanced strings.
   For the 640 distinct words of this one column the probability ratio
   to the grid is at least (16(2²⁸−99)/q)⁶⁴⁰ > .9997. Apply this factor
   separately to each marginal before summing.

Let A(x) count the selected overflows in expectation over the L3 row
masks. Thus A ≤ λ and A ≤ 9,472. We just obtained E[A] > 6/5 on the
slice for **each** family proposal. Pointwise A ≤ 1 + 9472 U, since
λ > 1 gives U = 1. Hence the slice average of U exceeds 1/47360 on
the family. Including its mass and using zero off it gives more than
(260169/47360) × 2⁻¹²⁸. The same argument works for the indicator λ > 1.

The inference rules out charging every such slice the third budget using
marginal overflow, even with all images free. For scale, fixing 2,710
specified tape cells alone has probability q^(−2710×128). No sum over
all similarly structured prefixes has been bounded.

## Counting overlap on the replay

Run `python3 -B diagnostics/dense.py --samples 4096 --groups 256`.
For one fixed X₃ the 4,096 independent proposals give 24,581 overflows
but only 2,269 rejected proposals. There are 1,566 proposals with multiple
overflows and the maximum count is 390. This is a seeded diagnostic.
It gives neither a certificate of admission nor a sampling estimate
for the original distribution of X₃.

For independent halves a,b of a fresh L3 proposal, let N be its overflow
count. Compare Eₐ min(1,Eᵦ N) for the two choices of which half to hold
fixed. For each of 256 outer draws use 16 inner draws and split them
into equal groups of the indicated size. The table gives the sum of
the clipped group averages weighted by group size, out of 4,096.

| Fixed rows | 1 | 2 | 4 | 8 | 16 | Unclipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–5, response | 2096 | 2238 | 2319 | 2372 | 2388 | 22516 |
| 6–11, remaining cells | 2228 | 2898 | 3483 | 3860 | 4042 | 26114 |

The empirical clipped mean is biased downward by concavity. Size 1 is
just the rejection count. The direction of the difference favors fixing
the response masks first. Only the population inequality is an upper
bound. The size of the correction is still unknown for arbitrary X₃.
