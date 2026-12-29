# Nonlinear charges for the earlier radius on each tile

Use nanchor and its prerequisites on the ordinary branch under weak lift. Its concurrent CP and single-row options remain available. The response comparison does not need to be affine in the squared norm. It can use a different step function for each of the 64 tiles. The checker here supplies the **earlier charge only** for arbitrary fixed step heights. Deriving the ordinary response prices at those heights still requires the response table, and the overall bound still requires addition of the earlier omissions and the other branches.

## Choosing a profile

For each tile u=0,…,63 fix fifteen nonnegative integers h(u,l) and a common positive denominator d. Let nₗ run through 11500,12000,13000,…,25000. Define

    Gᵤ(x) = Σ_{l:nₗ<x} h(u,l)/d
    X = Σ_{k<512} G_{floor(((3k+2) mod 512)/8)}(Nₖ).

Use strict exceedance. In particular Nₖ exactly at a knot uses the previous interval. Each k contributes only through its high digit destination. The low and middle planes are handled in their original columns.

For each interval of raw response costs in adapt or mixedpair subtract Gᵤ before taking the maximum over intervals. Subtract only those increments with nₗ at most the lower endpoint of an open-left interval. Subdivide the intervals at the knots if needed. Apply this to ordinary cells, donor opening cells and cells with no opening. All heights must be chosen before seeing the actual data. The earlier integral now contains 2^X instead of 2^(αS). The per-tile Hölder exponents are already accounted for in the response price. The subtraction acts on the final log price of a single factor. In particular charge it before multiplying that final log price by eight. The common opening majorants, the residual and phase choices, and all their normalizations are chosen with these modified interval prices.

Use X as the rank score throughout npower and nanchor. The new numerical cutoff below replaces the true S cutoff for these profiles. It also uses a restricted mask upper tail on the ordinary branch, just as there. The profile does not use the L2 point, any residual image, or any of the donor letters varied in that comparison.

## Conditional pricing

Use one side of one preceding grade threshold b and its d_s from npower. For a given k at fixed e let Uₖₗ(b') bound the local norm of the normalized mask probability Pr(G and Nₖ>nₗ)/d_s. Here b' is the endpoint energy knot of that k in ngrade. The normalized probability is ≤1 before any test. Use nanchorbase for g=5,6,7 or ngrade at g=8. In the true law use nactual without the CP factor. All test radii are fixed. Minimize the choice of dilation for each U separately.

At a putative strict upper-tail level of X with projected norm ≥2⁻ʲ at fixed e, take the probability measure in nanchor. Its expectation of the single indicator is at most min(1,2ʲ Uₖₗ). In the unweighted case use the probability measure conditioned on the event itself. Consequently an upper bound for the conditional expectation of dX is the sum over k of

    yₖ(b') = ceil Σₗ h(u,l) min(1,2ʲ Uₖₗ(b')),

using the appropriate tile u. These inequalities allow arbitrary dependence among k. In particular there is no union over activated columns.

At endpoint mark m the weighted energy sum is at most marks(m) of ncjoint. Replace b' by the lower endpoint a of each knot interval when computing the energy usage. For each k collect the pairs (w(k)a,yₖ(b')), using the weights 16,6,3 of ncjoint. The function hull first removes points dominated by an earlier point and then takes the increasing upper concave hull by removing the middle of any triple with nondecreasing slopes. Dominated points require only that the energy constraint is an upper bound. The hull begins at energy zero. Since one may allow convex combinations, the maximum total ordinate at the permitted usage is bounded by the total of the zero intercepts plus the integral of the slopes taken in decreasing order. Indeed within each k its own segments have decreasing slopes, and exchanging equal amounts of energy between a smaller and larger available slope never decreases the total. endpoint computes this by sorting rational slopes, counting identical terms with multiplicity, and rounding total ordinates upwards. Therefore the strict tail of dX above its returned ceiling has projected norm ≤2⁻ʲ. The mass-one starting bound is Jensen on each fixed e.

For the true restrictions take q=min(163,178−b−m). When q>0 retain dX≤true[q,m], and otherwise drop the mark entirely. The omitted probability for this single profile on its grade before the usual outside factors is at most

    d · 2⁻¹⁶³ + 15·214·2⁻¹⁷⁸,

where in this formula alone d means Σ_s d_s≤1. Indeed the marks have upper mass 2^(1−m) before introducing any mask weights. On the marks with q<163 charge each side by d_s times 2^(1−m−q), bounding probability one by 2⁻ᑫ when q≤0. Sum over the 107 marks. These are new allowances, one per distinct actual cutoff. Thus, for instance, a list of 256 such profiles costs less than 2⁻¹⁵⁴ before the external factors. No unbounded weight enters this omission calculation.

For projected levels j=1,…,163, clip at the true ceiling and take running maxima over m as in ngradecut, using the true ceiling alone at the final level. There is no need for a separate deterministic M-dependent cap since the prescribed profile is bounded even outside its band. Apply the geometric mark comparison and the M mass bound M[n] from nanchor at the lower knot n of the band. In the layer sum the exponent is now X/(a t), where a=8/g. Return the upper signed hundredth-bit logs J and H for the held integral and the true unweighted M mass respectively, including the grade. In the npower insertion the term is t J in **bits**, so divide the returned integer by 100 before using it. If shifting a fraction to the unheld true prior keep only the band lower bound in H as in npower. The residual likelihood still requires t(a−1)≤c or the log interpolation there.

## Running the checker

Use ntile.py after nanchorcheck and all ngrade tables. Its input is JSON with these entries.

* inc is the array h of 64 rows, each with fifteen nonnegative integers.
* den is the positive denominator of the **single-column** bit price.
* n is the lower radius knot, b the preceding grade threshold, and g the chosen power denominator from 5 through 8.

A single file prices one profile on one grade. To interpolate, keep the same profile and recompute changing g only. The default t=617/900 is the original held-row sum. All arithmetic after the single-pair tables uses integer or rational upper bounds apart from the outward logarithm and exponential conventions of ngrade. For verification of the old and current table structure and the elementary prior constants, run python3 -B nanchorcheck.py. Its log is also a compact list of the fixed-slope nanchor entries at s=500 for lower knots 15000,19000,25000. The earlier table-generation checks remain required.
