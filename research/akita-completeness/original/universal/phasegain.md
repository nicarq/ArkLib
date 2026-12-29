# Saving the true first harmonic on the ordinary L3 branch

Use the exact [challenge](../Challenge.lean) with any fixed input, query and returned root proposal meeting the [weak lift](suffix.md). With the ordinary and exceptional endpoints of [divisor.md](divisor.md), let M be the maximum translated norm N₊ of [mixedpair.md](mixedpair.md). The reached mass of

    p₃ < 1/40 and (exceptional endpoint or M ≤ 11,500)

plus the entire remaining retry term at p₃≥1/40 is **less than 2⁻¹³⁹**. The same bound holds for L3 exhaustion on this part, since a failing admission has exhaustion probability at most one. The ordinary complement M>11,500 and inputs without the lift are open. The comparison adds no measurements, filters or bytes to the proof.

We save the first harmonic in the middle plane when the other rows translate a donor sum away from its largest possible mean. Compute everything with the actual [three-column layout](../columns.md). The argument is written, with arithmetic checked by [phasegain.py](phasegain.py) and [phasetable.py](phasetable.py). It uses [MiddleTail.lean](../MiddleTail.lean) for the hinge inequalities. Run the prerequisites of [packed.md](packed.md), [cohort.md](cohort.md), [wholelow.md](wholelow.md) and divisor first.

## At fixed translations

Make the image and opening comparisons in [mixedpair](mixedpair.md) in their stated order. Use the first successful grade in phasetable on the two sets of six and the common five prospective donor masks. All parameters in the schedule are fixed at that grade. For the middle digit of the L2 response take p∈[0,1024) and j=(3p+1) mod 512. The donors are rows 24 through 28, plus row 29 for p<192 or row 23 for p≥704. Let m be their number, wᵢ the output weights 1,2,2,2 repeated, and Tₚᵢ the integer response contribution of **all other rows**. No other donor letters are read in T. Write

    Cₚ = (1/224) Σᵢ wᵢ Re(ζₚᵢ exp(2πi Tₚᵢ/256))

where ζ has modulus one. Choose its phase to be that of the first Fourier coefficient times the donor characteristic, with the convention for Fourier synthesis displayed here. This phase, including the mask signs and grid means, is determined by the donor masks. It is independent of the prospective masks in rows 0 through 11.

For the squared middle digit the real part of this coefficient is ≤−13, checked by the upper cosines in phasegain.check. In [maskgrade](maskgrade.md) the first harmonic and its conjugate were bounded by their moduli. Each independent letter coefficient before multiplication by the harmonic has magnitude at most two, since a packed letter occurs at most twice per cell. For output i the sum of their squares is 62m−nᵢ with nᵢ≥l for this grade. Hence the actual modulus is at least .993586^(62m−l) by the same two lower cosine checks. Writing

    dₘ = floor(224·26·.993586^(62m−l)),

we may subtract dₘ(1−Cₚ) from the side's upper mean μₘ. Indeed this is a lower bound on the loss against the absolute-value estimate, prior to taking the convex chord on nᵢ. All higher modes and variance estimates are unchanged. In particular, at a pair feeding j, the mean of the sum X is bounded by b−D with

    b = μ₅+μ₆,   c = d₅+d₆,   D = Σ_{p feeding j} dₘ(1−Cₚ) ∈ [0,2c].

## Preserving a decrease of the mean through the comparison

Let W be the sum of the two independent, unrounded comparison variables from packed. Then E W=b, Var W≥Var X by independence across sides on the grid, and E h_t(X)≤E h_t(W) at every squared hinge h_t(x)=(x−t)₊² by hinge_comparison and sum_hinge there. For any a≤min W, and any nonnegative combination g of a constant, the identity and squared hinges,

    E g(X) ≤ E g(W) − g(a) + g(a−D).

For t≥a the old hinge estimate suffices. Below a use E h_t(X)≤Var X+(E X−t)₊². The difference h_t(b)−h_t(b−D) dominates h_t(a)−h_t(a−D) by convexity. These are centered_upper, hinge_gain and saved_hinge in [MiddleTail.lean](../MiddleTail.lean). The linear term uses the mean bound. With a common shift v on all arguments the right side is nondecreasing and convex in v on the positive domain used here. For each fixed W≥a the derivative of h_t(W+v)−h_t(a+v) is twice a nonnegative, nondecreasing difference of positive parts. This also shows why the low-plane parity comparison still applies.

In [lag.middlecurve](lag.py) take a to be the smallest rounded atom minus one. Apply the estimate to the upper spline after the high-plane step with arguments in units of 50. Round W and each atom weight up only in the positive expectation. Use the original total mass one on the subtraction. The new bound is positive, since a≥D and the spline is nonnegative increasing with positive intercept. The same statements hold after these roundings since the added mass is nonnegative.

Use high, middle and low weights H=.14, M′=.70, L=.16 with the powers p,u of [adapt](adapt.md). For a fixed opening shift let Q(D) denote the resulting log₂ price with factor L/(pu), prior to the final arithmetic rounding. Then

    2^(pu Q(D)/M′)

is convex in D. In fact the vector over low-plane outcomes is the rounded middle expectation minus g(a) plus g(a−D) with the appropriate shifts. Each entry is positive and convex in D. The displayed expression is its probability-space norm of order M′/L≥1, so the triangle inequality and monotonicity give the claim. Use the low parity law with upward energy rounding throughout. The final upper powers and log evaluations can be made at just the endpoints in the next step.

Choose a slope β≥0 in bits per unit and a grid from zero to 2c of maximum step h=450. For D between consecutive endpoints we have

    Q(D) ≤ max_{grid s} (Q(s)+β(s−c)) + (7/80)(pu/M′)(hβ)² + β(c−D).

Indeed apply the convexity bound above and insert the endpoint bounds. The log correction is (M′/pu) log₂ of the moment of a centered two-point variable with span pu hβ/M′. Its natural log moment at t is bounded by t² times the squared span divided by eight, by integrating twice the variance bound under exponential tilt. Use t=log 2<.7. The grid upper values are computed directly, so no convexity of the rounding algorithm is assumed. Add the correction before forming the opening majorants. The last term is Σₚ β dₘ Cₚ with the same β on both sides feeding this site. Thus only a linear phase in fixed translations remains. All scores in the check are in bits, with the three β entries in millionths for j<80, 80≤j<240, and j≥240, respectively.

## Pricing the phase without charging the opening twice

Set τ=.30. In the opening split of mixedpair, the held rows receive the joint P as before. In the terms of rows 6,14,15 whose total weight 1−t=.17+2(.65/9) exceeds τ, include the phase exponential to power 1/(1−t). They do not receive P. Integrate the endpoint first in each such term. The phase is fixed at this step. The ordinary row bounds are uniform in the pre-point data, so the remaining charge is at most τ times the log₂ moment of the phase at power 1/τ by monotonicity on a subprobability space. Drop all other tests except those for the earlier marginal used next. One can work on the common dominating experiment of adapt, extending irrelevant data arbitrarily off the grid, with density factors paid outside. In particular phase averaging is **not** conditional on tests of M or on passing.

At p the low Z₁ cells in rows r<12 are exactly the ones at floor((1024r+p)/16) divisible by three. Retain only those with c=floor((1024r+p)/48) outside [129,141). The row sets and counts from phasegain.groups are

    (0,3,6,9)   160     (2,5,8,11)   336
    (1,4,7,10)  336     (0,3,9)      192.

Apply Hölder on these four parts with weights .19,.32,.32,.17. In each part use the first 2d indicated rows with d=2,2,2,1 respectively. Fix the donor masks. Expand the exponential in powers of the cosines then each power into characters. For a term, at fixed earlier history integrate the selected 2d prospective masks first. Their signs give a real characteristic per row and the masks are mutually independent. Drop all other phases by absolute value. The remaining product depends on just the 2d indicated low-digit grids. These have the joint upper comparison of [wholelow](wholelow.md) after a common L1 exception below 2⁻³⁴³. Within any part a fixed earlier cell is used at most once. If a is the second moment of the conditional characteristic on one independent grid, the term costs ≤1.001 aᵈ by Cauchy. This is the [cohort replica](cohort.md) for one frequency, with any nonnegative weights in the exponent. In particular every copy of a grid in a part uses the **same** summed pair of masks across its cells.

In the resulting auxiliary grid, for a cell of tilt q=βdₘ divided by the part weight and τ, write u=q log 2. At fixed summed masks the cosine average C has mean at most A and second moment at most V², with A,V given by the aligned upper quantiles of

    (Gˣ+3G²ˣ)/4,    √(diagonal + O₁),

in the notation of cohort, with G=.993612, x the total squared weight of the d summed pairs and the normalized off-diagonal quantity at the first harmonic. Thus use 1+u A+(exp u−1−u)V² as there. Multiply these positive polynomials over cells and use the same quantile argument for each monomial. Integrate 600 intervals with the deterministic remaining bound. The script uses .693147<log 2<.693148 and both roundings of the linear term in the safe directions. Since the powers and group counts are fixed, the grid density need only be paid once. No conditional law is asserted on the other X₂ rows.

## Accounting

The mask-grade failure and first-bin conventions are those of [packed](packed.md). The sum of ordinary main terms before common factors, including the last discarded grade, is <.541·2⁻¹⁴³. The factor four of adapt still covers the additional 1.001. The residual image parameters depend only on the prospective donor masks, so the single residual charge of mixedpair still applies. The exceptional branch keeps its own earlier schedule. The exact budget calculation in phasetable.budget with divisor.existing gives <.595·2⁻¹³⁹ in total, including the common low-grid exception and the retry cost. This proves the stated restricted bound.
