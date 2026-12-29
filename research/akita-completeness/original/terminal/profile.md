# Averaging two, three or four L4 opening rows in the L5 precursor

This uses opening.md, earlier.md and original/precursor/range.md in the original ideal experiment. The estimates concern the actual unmodified first success. They are mathematical estimates with finite arithmetic checks.

## Result

Fix the input and query as in the precursor. Choose one m in {2,3,4}. Use F₃,B,V as in earlier.md, d₄=0 as in opening.md and L4 admission at least 1/40. Use the 560 known cells of original/precursor/range.md with the following modification.

* Omit cells 536 through 535+6m inclusive. These are the opening rows 4 through 3+m. Always retain the 512 actual selected response cells.
* Let E′ and e′ⱼ be the resulting total and column energies. Outside J=[24,24+6m) use the original bⱼ. For j in J use the original formula with e′ⱼ, n=4, t=tⱼ+1{j mod 6=5}, ℓ=7−n−t. Thus the omitted opening digit counts as an additional low or top plane in the comparison. Here t can be two and 1≤ℓ≤3. Call the resulting prices b′ⱼ.
* Require E′≤22,600,000 for m=2, E′≤22,250,000 for m=3 or E′≤22,000,000 for m=4. In each case require Σ b′ⱼ≤.0033 and max b′ⱼ≤.000235.

Jointly with these conditions the probability of reaching L5 and exhausting all its trials is **less than .62·2⁻¹³⁸**. This is a joint bound starting before T₃, with no division by the probability of the tests. These are separate alternatives. It does not pay for histories failing the remaining rank, energy, price or admission conditions. In particular rows 0 through 3 of the opening remain in the profile. The following maxima are checks of the modified scalar conditions only, in the two archival 48-source batches, rounding each price upwards in trillionths.

    m       E′           Σ b′ⱼ        max b′ⱼ
    2   22,506,712    .003271351603   .000219472299
    3   22,114,807    .003243775878   .000219472299
    4   21,736,482    .003231410411   .000219472299

## Reduction to a bounded function of the omitted opening rows

Write p=2³²−99, Q=p⁴, η=2³²/p. On the pre-T₄ affine leaf, d₄=0 gives uniform T₄. For the energy comparison add its 56 blocks to the m omitted opening outputs. For the range comparison use the positive polynomial of degree 52 in range.md, with the same p₀=.02812 and B=4096·.9927 p₀. A pointwise upper bound on exhaustion is the sum of the energy overflow indicator and the polynomial evaluated at L/p₀. L is the product-of-row-means Fourier majorant in that proof. Integrate over the actual uniform T₄. Replace E′ by its permitted ceiling in the energy term. The terms in J then need only the fixed response energies e′ⱼ, the omitted opening words and the T₄ lower digits. Any opening top plane in J is charged 896 before averaging. The n=4 power in b′ⱼ follows by AM-GM on the four response means. It is essential at this stage to retain the individual opening lower-plane factors Fν, with the same frequency ν as the T₄ factors. The constants C_g[ℓ] are applied only after all ℓ lower planes have been put on the comparison grid.

For clarity, here is how to discard dependence on the outside columns. Dominate the 56 field blocks by the centered grid with density η^(56·128). Bound their top planes deterministically throughout. For each monomial of degree r≤52 expand the sum of inside and outside contributions by the binomial formula. Outside J the T₄ lower digits are independent of the inside ones on this grid. The outside moment at each order is bounded by the corresponding moment of a sum of independent mean-one lognormals with variance parameter log(1.1) and weights b′ⱼ as in range.md. Increase the outside mass to .0033−Σ_{j in J} b′ⱼ and concentrate it into weights .000235 with one residual weight. This is simultaneous for each order by the convexity argument of range.md. If the inside weights alone violate the profile, set the entire upper function to zero since the joint event is empty. Otherwise this maneuver retains only the inside response energies e′ⱼ and the omitted opening words. No assertion of independence between the outside profile and the omitted words is made.

Call the resulting upper function, capped at one, H. This function already includes the first grid density. For fixed inside response energies, its expectation on m independent uniform field rows is at most
   A = η^(128(56+m)) [ compare(.0033,.000235)[0]/1.001 + energy_grid ].
Indeed replace those m rows by the centered grid, paying their own density. The lower digits are now independent across all positions, including different planes of one word. Each inside column uses exactly ℓ independent lower planes, hence its moments are bounded by the original C_g[ℓ] and D=1.1 of range.md, including Minkowski over g. Combine with the outside lognormals, then concentrate the full list of weights once more to get the indicated compare term. The energy_grid term uses 56+m top-plane charges of 896 and the 5(56+m) independent lower cells, as in the energy calculation there. It is below 2⁻²⁰⁰ in each case. Capping at one can only reduce this expectation.

## Comparison on the earlier setup fiber

Apply the first-success price 40 to this nonnegative upper bound, retaining the actual chosen masks as one presampled attempt, and then discard the L4 pass indicator and admission test. Inside response cells remain functions of the fixed proposal and its X₄ inputs. As in earlier.md apply V, B, F₃ in that order by integrating the last read first, giving independent centered T₃ grids and independent bit arrays at total price η^(96·128+768). No condition on any later rank remains.

For j in J the four retained X₅ cells come from L4 response columns floor(j/2)+64a for 0≤a<4. All these columns of X₄ have position mod 64 in [12,24). Thus all inside response energies stay fixed when varying the following disjoint groups.

* In each omitted row among 4,5,6, use all complete T₃ groups of seven within that row avoiding the listed residues in every cell of the group. Use the first five low planes as available in the characteristic calculation of earlier.md. There are respectively 95,125,125 such available positions.
* For row 7 use every occupied binary cell avoiding those residues. Its 144 positions have independent fair bits.

Freeze all other grid variables. This is possible jointly since all T₃ groups retained are complete and the comparison bits are independent across cells. In particular it keeps unchanged every high-plane translation entering an inside response column. The omitted opening rows are independent at a fixed common endpoint under this conditioning, and each of their 32 logical lanes is independent within a row. Their final packing is bijective over the field. Nothing in this step fixes derivatives or projections of the setup beyond the stated affine tests.

Use the endpoint calculation of opening.md with single-position exponents 16 and 4 respectively, as in earlier.md. Let Dᵣ be the per-lane chi-square bound and W=32Σ Dᵣ. For row 7 sharpen the recursion for k≥2 by replacing the square-root factor in the second term by
    min(M₀(k−1), M₁(k−1)).
In fact 0≤Z≤min(A₀,A₁) for the two child means, and the conditional variance bound is ≤2⁻¹²⁷ min(A₀,A₁). Taylor on this shorter interval gives a remainder bounded by binom(k,2)·2⁻¹²⁷ min(A₀,A₁)^(k−1), whose mean is bounded by the indicated minimum. For each axis class use the best of the tested rotations and reversals of the remaining endpoint axes. Relabeling the independent axes is allowed separately when bounding each expectation. No optimization over their sampled values occurs.

The script proves that the probability of at least two Boolean axes plus E[W on the remaining set] is below δ=2⁻¹⁵¹. Discard the former and W>1 at combined cost δ. On W≤1 the joint chi-square divergence of the omitted rows from uniform is bounded by exp(W)−1≤2W, by multiplicativity of one plus chi-square. For each point and fixed remaining translation the true average of H is therefore at most A+√(2WA) by Cauchy and H²≤H. Average this and add the discarded set. The point law is still uniform in this calculation because the L4 decision uses no L4 opening point and all preceding stages use other point coordinates. The bound is uniform in all the inside energies, including any point dependence retained by a looser comparison. The total price is at most
    40 η^(96·128+768) (A+√(2δA)+δ) < .62·2⁻¹³⁸.

Run python3 -B profile.py PATH_TO_original/precursor [recording_directory ...] beside law.py. The script uses the original verify.py compare calculation, and assumes the column moment checks in that directory. The endpoint bounds and the final inequality use rational arithmetic. Diagnostic printed logarithms do not affect the check.
