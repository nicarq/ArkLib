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
