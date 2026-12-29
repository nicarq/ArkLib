# Additional high images selected on the earlier affine leaf

Keep the hypothesis and conclusion format of [outerplane.md](outerplane.md) on the original fp32 experiment. One can also replace by means a selected subset of the **other 54** high T₂ products in the matrices. The condition on the subset can always be met by taking the empty set. It is a rank test on the actual earlier history, with no assumption on the pattern of F. In the case of full availability the exterior matrices retain only **120** T₂ readings. The full case need not occur, and the remaining exterior moment still needs a proof. With the stated moment the two joint bounds are exp(−91.16)<2⁻¹³⁰ and exp(−76.95)<2⁻¹⁰⁸ apart from the preceding external charges. Run [highplane.py](highplane.py) after outerplane.py and its dependencies.

## Choice of readings

Use the affine leaf of [outerbands.md](../universal/outerbands.md) with the prefix U of the first 256 big slots, all of X₂, its L2 selection and openings, the earlier observations there and all 120 low T₂ products fixed. The 54 candidates are the products in bands 4 through 9 on rows 12,13,16,…,22 of X₂. Choose a subset A by a deterministic rule using only X₂ and the fixed input and query, satisfying both of the following.

1. Variations in the six high bands preserving their combined contribution to the formal D₀ and all **unselected** candidates must map onto the selected outputs jointly. This is a prime-field linear test before observing those outputs. Indeed the multipliers of D₀ are fixed by the input and ordinary query. The other root corrections are available as in [response.md](../universal/response.md). No preservation of the original 126 is required in this test. Their existing conditional projection through all 54 lets one correct them subsequently.
2. If A touches X₃ row 9, include at least one candidate in that row outside M. Fix the first such product. There are 36 choices, each occupying eight distinct columns.

One may for example take all candidates on success of the full test and none otherwise. No probability for failure of the full test is used. Changes of the chosen subset are known even in the M marginal. On the good leaf the selected readings are independent fields, retaining all the other candidates and all previously stated earlier observations. Only the direction maps are used in making the choice. This distinguishes the condition from a rank test on the nine source rows alone. It also permits the preliminary M tests of [lastpair.md](../universal/lastpair.md), which use earlier maps and need no high-band values.

Write H for the retained exterior after omitting the 126 and A, including U and the two substituted fields when present. Before any unbounded estimate, use the good restriction for the seven lists on the original 174-product marginal as described below. Apply the existing comparison for the 62 donors and the two B₂ readings. The 64 others and A are now available on the positive integral. Remove any unneeded restrictions depending on them. The 48 response products at T₃ remain fixed because they use U and the first six X₃ rows. Denote the energy of the eight row-9 T₃ products by V.

## The price for V when row 9 is involved

If A does not touch row 9, keep the actual V. Otherwise we need an upper comparison at the Gaussian step and a lower comparison later. Both hold on common events in U. Throughout, all offsets contributed by the other products in row 9 may be arbitrary, as long as they are fixed in the specified product.

### Upper comparison

Extend the additional free products **off M** to the full radix-16 grids on a positive integral using the old density allowance for 300 products. As in outerplane.md, integrate the raw score at τ=t/10⁶ with quadratic Q=I−μΠ. For now hold the selected M products fixed. At the Gaussian linearization clip only the 1024 digit coefficients on the specified product to magnitude .25. The retained fraction is at least 1−10⁻¹² pointwise. In fact the input to Q has absolute entries at most 5952 on the whole grid, by 12 masks of weight 31 and absolute packed entries at most 16. Its image under Q has absolute entries at most 5952(1+1.48μ). Thus the translated digit coefficients have means of magnitude at most 2τ·124·5952(1+1.48μ) and variances at most 2τ·248 by the packing argument of [tilted4.md](tilted4.md), using Q≤I. The checker applies the Gaussian tail and union bound at τ=.096/10⁶.

For both of the following comparisons let B=8·224·514.5, a=8·224·1540−B and x=V−B. Thus |x|≤a and the absolute Fourier sum of x is at most W=8·224·16206 by [seedprice.md](../universal/seedprice.md). For even n, the Taylor terms through n−1 of exp(rx) give a lower polynomial. Add exp(ra)(x/a)ⁿ for an upper polynomial by termwise absolute comparison. The following bounds hold simultaneously at every rate from zero to each listed maximum.

| Maximum r | n | h | Upper bound on the absolute Fourier sum of either polynomial |
|---:|---:|---:|---:|
| .00009 | 54 | .00065 | 2⁴⁵⁵ |
| .000224 | 140 | .00105 | 2¹¹⁵³ |

For a common coefficientwise upper envelope use absolute convolution powers evaluated at the maximum r. The total is bounded by the upper polynomial evaluated at W. The grid expectation of the added term is at most

    exp(ra−n) (n/(ha))ⁿ E_grid[exp(hx)+exp(−hx)] < 2⁻⁴⁰

by maximizing |x|ⁿ exp(−h|x|). This uses the one-word grid moments of tilt9.py.

At any retained Gaussian argument and fixed other digits, the specified input has independent letters with individual linear tilts. Use the first upper polynomial at r=s'≤90·10⁻⁶, retaining exp(s'B) outside. For every nonzero frequency on the eight outputs, each of the eight columns supplies at least 64 independent uniform frequency coordinates on the original unrestricted U marginal by [imagehash.md](../universal/imagehash.md). The required setup addresses are distinct across these columns. The linear tilt characteristic increases in modulus up to the clip by the four-sign formula. Its mean modulus at .25 is ≤.36 by orthogonality and the collision bound in highplane.py. The offsets contribute only unit phases. No mask remains in this envelope. Markov and a union over the 36 choices of the specified product cost less than 2⁻¹⁸⁰ for a simultaneous absolute nonconstant error ≤2⁻⁶⁴ in the centered moment. The independent centered grid exponential is at least one. Thus extend the positive polynomial constant mode to the grid and restore the center, removing V on this comparison at cost at most

    (1+2⁻⁶⁴+2⁻⁴⁰) η¹⁰²⁴ M₃(s')⁸,

then extend the Gaussian argument and use the ordinary positive bound, including the clipping loss. Here and below η=2³²/q.

### Lower comparison on actual fields

Later we can reinsert the actual V on response branches at **any** rate 0≤v≤.000224. On a second event with failure below 2⁻¹⁸⁰ we have

    E_A exp(vV) ≥ (1−.00005) η¹⁰²⁴ M₃(v)⁸

on the unextended conditional fields. To prove this, use the second lower polynomial at r=v, retaining exp(vB) outside. For a fixed nonzero output frequency on V, the expected squared modulus of the characteristic averaged over the one specified true product is q⁻¹²⁸ on the unrestricted U marginal. Indeed two different inputs have a nonzero short difference at some digit cell at a distinct address. Such a difference is a unit on both signs by [grouped.md](../universal/grouped.md). A fresh setup cell at that address on an active output band annihilates the cross term. This argument uses just the specified full product, with other offsets already removed in modulus. Cauchy, Markov and a union over the 36 choices give simultaneous absolute nonconstant error ≤2⁻¹²⁸.

The constant term loses at most η¹⁰²⁴ times 2⁻⁴⁰ of the grid moment by the nonnegative Taylor remainder bound above applied on the true fields and extended to the grid, using exp(vB)≤M₃(v)⁸. Relative to η¹⁰²⁴ times the grid moment, deletion of the outlying words costs at most 1024·99·exp(2v·1540)/2³² by union and the per-word maximum. This proves the lower estimate. These two setup exceptions are charged on the original uniform marginal before any signed expansion.

## The M cells

Let nⱼ count the additional cells per column beyond the initial 62 donors, including the 64 and A. First perform the Gaussian estimate on columns outside M as above with the selected M readings fixed. At the selected M readings use conditional Hölder with weights ω and 1−ω as in outerplane.md. Put the updated raw quadratic in the first factor at reciprocal weight 1/ω and the low term y L_M in the second at reciprocal weight 1/(1−ω). If row 9 was involved the V price has already been removed. Otherwise V stays fixed in these readings. Integrate the first factor on the extended grid. Keep the second on its true fields, extending only if needed by the original M proof. The second conditional integral, raised here to 1−ω, enters the later M branch exactly to power one. Thus it restores the original M marginal, where the comparison of lastpair.md applies including arbitrary offsets from the other cells. There is no conditional law of low M residues given the full exterior asserted here.

Use all the new means in A of the quadratic formula of outerplane.md, where that letter denoted the raw response map. In the parameters there set

    wⱼ = 2τ(85/4)·3844 nⱼ                   outside M,
    wⱼ = 2τ(85/4)·3844 nⱼ / ω               on M.

Keep the same lⱼ, m, corrected q* and g(t) formulas. Indeed the local Hölder power cancels the reciprocal weight in the trace term, and changes the increment penalty on M to ‖δⱼ‖²/wⱼ. The maxima in the two completions of the square are over disjoint increments and combine into the single maximum of outerplane.md. The quadratic after the first maximization restricts to a matrix ≤I on M by its displayed formula, so the second determinant bound remains valid. One can uniformly replace ω by 1/2 in this **column parameter only**, decreasing the penalty and increasing the determinant bound. In the full case off M the counts are 80 columns with one extra cell and 416 with two. All sixteen M columns have two. The full-case upper g(t)<.24 covers all subsets. One copy of the high field density suffices per newly extended product.

Use the row subtractions, +U projector transfer and the two mask prices of outerplane.md on the resulting corrected matrices. Here U in the projector transfer is the fixed mask projection, unrelated to the setup prefix. The determinant's first-order term restores the centered trace for all newly averaged cells. Thus a₀ is unchanged and the centered T₂ energy in a₁ omits A as well as the 126.

## Restoring a common earlier law

This step avoids a union charge over selected subsets. In Jᵤ from outerplane.md take zero coefficients on **all 54** high candidates. The image score can still involve all 120 low readings. Before the unbounded estimates take the common seven-list restriction on the 174-product marginal in outerbands.md. Denote its acceptance fraction by G in [0,1]. It can be the minimum density ratio there. The integral of 1−G costs at most 2⁻¹⁷³, also on the earlier restricted submeasure. Discard only the H where E_A(1−G)>2⁻²⁶, at cost below 2⁻¹⁴⁷. On survivors no G is needed while averaging the selected high fields. In particular the rank choice above is made without imposing G on those fields.

Use the two-line transfer and interpolation of outerplane.md. After the pointwise mask integrations, the partition indicators and restrictions used only for the detached factor do not enter the earlier trace powers. At this stage restore separate response and image averages by the following inequalities.

* If V was released, distribute its constant moment using the same powers and rates as in outerplane.md. Convexity from zero permits the corresponding higher-rate moments on the response branches, since the weighted rates sum to s'. For any such branch with rate v>0 the lower comparison puts back the actual V on its unrestricted conditional fields at cost ≤1/(1−.00005). Retain the unused fraction of the original η¹⁰²⁴ density outside, since the positive-rate powers can sum to less than one. When V was not released the corresponding actual tilt is already present. The other response terms are fixed in A. This recovers a single actual response integral on which to use the original signed argument, after dropping unnecessary restrictions. In particular no rank-choice indicator is retained in that argument.
* In the separated type-one image average let x=2θ·54.25/(10⁶u) be the energy coefficient. Write D for the sum of the actual selected product energies minus the grid centers. On the true conditional fields

      E_A G exp(xD) ≥ 1−.00005.

  Indeed use exp(xD)≥1+xD. Under the unrestricted fields the shortfall of the center is at most 54·224·512·99/q by omitting 99 words in each scalar grid. The absolute linear bound is 1+x·54·224·512. Apply the conditional loss bound and highplane.py. The rest of this image score is fixed in A. Thus reinsert the missing centered energy and G at cost ≤1/(1−.00005). Every selected coordinate is a full field product, so the structural-zero energy saving used in noM.md never needs to be restored. Now drop the other restrictions and use precisely the original seven image lists on the 174 readings. There is no adaptive deletion inside a list estimate.

These operations are on positive factors. In particular the two conditional lower bounds need not hold for a joint product of V and G. All deterministic estimates of the separate restored branches are the original ones. The extra log including the clipping, Fourier and two reinsertion costs is less than .001. The stated absolute exclusions and this extra log fit the two rates in highplane.py.

The resulting condition is the same detached integral as in outerplane.md with the matrices, g(t), low-only image score and smaller H marginal specified above. It permits a different valid A on each H under the prescribed choice rule. To check the illustrative **full** geometry, run outerstats.py with the runs path followed by `--high`, and outercheck.py with the saved outputs followed by `--high`. These calculations substitute all high means. They do not test the required affine ranks, prove matrix rounding bounds or measure probabilities.
