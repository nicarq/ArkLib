# Removing the upper spectral hypothesis in both L4 estimates

This removes the entire upper spectral condition of [balanced.md](balanced.md) for the rare and moderate rows of [unrestricted.md](../unrestricted.md). There is no bound to check on the largest or smallest eigenvalue of either sign, on marked or on unmarked grades. The trace of the square and upper compression still need probability estimates. This is a reduction of the conditional estimates, leaving both Lean fields open.

Use the unchanged experiment and exactly the 126 substitutions of [periodicrow.md](periodicrow.md), for any fixed request under the same weak lift, earlier comparisons, exclusions and p₃≥1/40. This includes both alternatives of [lastpair.md](../universal/lastpair.md). With the remaining conditions below, the two joint bounds are exp(−90.88) and exp(−75.60), sufficient even on doubling. After the checks of periodicrow.md run [maskpower.py](maskpower.py) with [balancecurve.py](balancecurve.py) and [tiltfield.py](tiltfield.py).

## What remains of the matrix tests

Use the original schedules of [roleprice.md](roleprice.md) for the matrices, at raw rate t₀, with α=.99. Keep all the same measurability and sign conventions. Write Vᵢ for the zero-diagonal signed residuals, Rᵢ=D Vᵢ D, and set

    aᵢ² = tr Rᵢ² / 2,     a₀² + a₁² ≤ T = 540+185 nγ/(1−γ)+90h.

Here h denotes the additional tail allowance of roleprice.md. This is the same paired square condition as before. For each old compression test write s₀=.525t₀ or .566t₀ as applicable, and keep the old right side, writing G=C+s₀W/(1−s₀f₀). Use just its smaller-argument consequence

    s* = min(s₀,.999/aᵢ),
    P D Rᵢ (I−s* Rᵢ)⁻¹ D P ≤ G P + 1.9 Q.

When aᵢ=0 take s*=s₀. Indeed on the previous hypotheses the inverse was positive at s₀ and the scalar function x/(1−sx) is nondecreasing in s up to the first pole. In this reduced test positivity at s* is automatic from the signed shift by 64. Every real eigenvalue of the symmetric matrix occurs in a pair, so its absolute value is at most aᵢ. There is no positivity hypothesis at s₀. A literal inverse above a pole could disguise a large positive direction as a negative one. The reduced argument avoids this issue using only the already retained square statistic.

For a distinction between the tests, in the unmarked comparison take identical residuals with off-diagonal blocks on rows 0 and 1 equal to 11 times the real orthogonal projection onto the third odd conjugate pair, all other blocks zero. The two pairs at ±11 give a₀²+a₁²=484. Compression vanishes since the designated plane is at the first pair. This violates the old bound 6. This algebraic example distinguishes matrix conditions only and makes no assertion on which histories occur.

## Keeping the old matrices at smaller raw prices

Write j₀ for the original step and j for the step used in the probability argument. Keep the intervals and opening split of roleprice.md. Use plan() of the checker for the central and auxiliary parts and cap j₀ at 80 on marked negative intervals. All j are at most j₀. Put t equal to the resulting raw rate, so t≤t₀. Use 34 in place of 39 for the primary grid test and keep the secondary rate 32. This changes only the analysis. Each preliminary test uses the step of the grade reached on success, with the earlier part fixed as in roleprice.md. Failed grid tests retain their own row probability factors. The proposed masks and their first passing rule are unchanged.

At integration of the 64 additional products in [outerplane.md](outerplane.md) use t for the exponential and the determinant trace. Increase the internal column parameters in the remainder and the quadratic to their values at t₀. For the remainder this follows by positivity. For the quadratic use the maximum over increments there. Their penalties decrease as the column parameters rise, with zero increments still required at zero parameters. Thus one may use the same matrices and the same diagonals as at t₀ throughout.

Apply the trace calculation of periodicrow.md with fixed(t₀) and coefficient t. Its interpolation uses t(1+δ(t₀))/.096, still below one. In [traceplane.md](traceplane.md) keep all old trace scores, distinct from the square roots aᵢ above. The interpolation gain is affine on each chord. For the central interval [x,y] with x>0 the checker uses the saving on q at each endpoint less c(y−x)²/4, where c is its quadratic coefficient. This is valid since the chord exceeds q by at most that amount. Use the previous lower bounds on q on every other part. The negative part may use larger subintervals with the Q clip at the left endpoint, which only weakens the clip. The checker uses widths at most two.

## Moving only the mask powers

Write c for the prospective L3 masks, β=31/128, p for the exterior power on M in [noM.md](noM.md), and yL for the log factor of the low score on M. The two matrix types keep their old *exterior* powers totalling 1/2 each. We change how Hölder is used on c inside that calculation.

At each endpoint of the convex interpolations of roleprice.md take

    u₀ = u,    u₁ = 2−u,     .66 ≤ u ≤ 1.34.

These are known before reading the pair in its M marginal. Indeed on bin m=0,…,15 of a₀²/T take the bounds

    A₀ = √(T(m+1)/16),      A₁ = √(T(16−m)/16).

Use either bin at a tie. Both aᵢ≤Aᵢ on this bin. No inspection of type one is involved. For each endpoint the checker chooses u minimizing an upper price on the entire bin. This choice depends only on the indicated rate, bin, endpoint parameters and earlier grades. Take the maximum price over bins. There is no sum fee because these prices will be used pointwise before the scalar comparisons.

In the two mask factors take Vᵢ/uᵢ with powers uᵢ/2. Keep the common qU at the chord endpoint, including the same U in both factors. Extract the constant diagonals outside as in periodicrow.md. For the variations keep the response and opening unchanged on both sides. The reflected side alone uses 2/u₁ times the image and binary variations. These assignments give the original average exactly.

Let v denote the upper contrast coefficient at this endpoint. For the physical coefficients vᵢ in [0,v], set

    δ = (u−1) v₀   if u≤1,        δ = (u−1) v   otherwise,
    v₀′ = (v₀+δ)/u,               v₁′ = max(0,(v₁−δ)/(2−u)).

Use vᵢ′Q in the respective mask factors. Both coefficients lie in [0,v]. This is a pointwise upper bound and its only possible excess in twice the weighted coefficient is at most (u−1)₊v. In particular v₀′ requires no type-one observation.

The log prices before multiplying by α, including the determinant and excluding the diagonal and mark charges, increase in each contrast with lower slope .90t. Indeed in the simple and angular bounds the explicit term −2 log(1−svkq) has derivative at least 2s with s≥.525t and kq≥1. In the detached option the optimizing clipped contrast charge of roleprice.md has derivative at least t min(Yq,4p₁) with p₁≥.225 and Yq>1. An option used at the upper coefficient remains valid at smaller ones. The extracted diagonal saving is 4αβt times the original average contrast. Since 4β≥.90, one can therefore evaluate both prices at v and use the saving

    .90 αt v (1−(u−1)₊/2).

If several endpoints are used, choose first vᵢ at each one by multiplying its upper v by a fraction fixed for the given type, so their weighted mean is the actual contrast of that type. Such fractions exist by the original chord inequalities, with zero coefficients when the upper mean vanishes. The type-zero fraction is measurable before M. Use Hölder on the masks with powers equal to the interpolation weights times uᵢ/2. This proves the simultaneous interpolation, including the multiplication by each actual mark and clip indicator. As before, a dominating chord on q suffices by positivity of U. The endpoint weights use only the earlier response statistics, which are retained before M. Different endpoints can use different u.

## The low score on M and the exterior comparison

At one endpoint let F₀(z) be the type-zero mask integral just described, including its indicators and exp(zL) but excluding all constant diagonal terms. Use z=2y/u there, and no low factor in type one. Write B₀ for the upper log price of F₀(0), and use the analogous bound B₁ in type one. In these bounds one can retain the actual contrast parameters vᵢ′ until using the preceding slope comparison. The mask price B₀ is measurable before the pair. At fixed prospective mask, [reflected.md](reflected.md) and lastpair.md supply the low estimate of noM.md for the prescribed donor on M. Let m(z) be its log upper price on the independent grid before the exterior power. This is used only on masks meeting the grade restrictions.

In the exterior branch of weight p put the normalized factor

    F₀(2y/u)^(u/(2p)) exp(−(u B₀/2 + p′ m(y/p′))/p),
    p′ = min(p,u/2).

This has M-grid integral at most one. When u≤2p apply Jensen in the grid with exponent u/(2p) and then use the bound at each mask. Otherwise Hölder on the masks gives

    F₀(2y/u)^(u/(2p)) ≤ F₀(y/p) F₀(0)^(u/(2p)−1).

Now use the bound at each mask in the first term. With multiple endpoints the product of these normalized factors at the endpoint weights still has integral at most one by Hölder on the grid. The field density is charged just as in the original comparison, once at the exterior power. Keep the type-zero requirements and any needed bin or interpolation choices only on the fixed variables of this marginal.

Explicitly, after the mask Hölder step one can first bound each type-one mask integral by its own price on the retained exterior. Extract the normalized factors above at power p, leaving the weighted log costs

    (u B₀ + (2−u) B₁)/2 + p′ m(y/p′)

at each endpoint. Apply the preceding upper bounds, including the diagonal terms and the contrast accounting, before applying Hölder in the exterior. Thus the normalized factors are the only new mask-dependent quantities to be integrated in the M branch. This order uses no indicator of type-one success there. In particular no bound on a conditional distribution of type-one observations given M is needed. In diff() the price p′ m(y/p′) comes from missing() of noM.py. The adjustment uses the larger of the two full activity prices after this change. All trace shifts and assignments of the actual T₃ scores now use their old exterior powers. No extra scalar weight occurs inside a signed Fourier cancellation.

## The determinant and the count

For a single sign abbreviate a=Aᵢ, U₀=uᵢ, f=a/U₀, w=2tf. Use σ=.2625 for simple and detached trials, σ=.283 for angular ones, s=2σt. Use trials with sf≤.987. This is just a numerical restriction on the choice of powers and trial for every bin, checked in single(). It guarantees existence of the Gaussian integral for the residual. The plane terms are integrated separately as in [velocity.md](velocity.md).

Follow [countlift.md](countlift.md) with the residual scaled by 1/U₀. The full symmetric interaction K=2tRᵢ/U₀ has tr K²≤2w², eigenvalue pairing and zero diagonal. Its row blocks H have the same symmetry. For the Gaussian shift in each row take r=‖H₋‖, the largest magnitude of a negative eigenvalue, with zero for none. This suffices since only H≥−rI is used. Use the original countheat grid for c since r≤w. Put

    X = w²−tr K₊²/2,       Z = 12·.18+1.35X.

Here positive and negative parts are nonnegative matrices. The Frobenius square of each part summed over blocks is bounded by that of the corresponding part of K. Indeed the block projection of K₊ dominates H on the block, so eigenvalue ordering suffices, and dropping off-block entries reduces Frobenius square. The same proof applies to −K. Thus Σ r²≤X by pairing and Σ c²≤Z.

Write d(y)=−log(1−y)−y and y=σw. The residual Gaussian log determinant costs at most

    d(y) (w²−X)/w² + σ² X/2.

Indeed the eigenvalue terms linear in K cancel. The quotient d(z)/z² is increasing on z<1 and has value 1/2 at zero. Use the continuous limit for w=0. Increasing a trial covariance to σ for the determinant is valid by convexity and zero trace. For the detached trial with different row covariances this follows by the Schur complement detailed below.

Here are the additional count costs before the activity fee. Use e(c) from countheat.md, E=.00104 and take

    ρ ≥ σ E max_{c=0,6.25} ((w+c)/(1+.283c))² / (1−y).

The maximum is at one of these endpoints since the ratio is monotone. The checker rounds this bound up and verifies it stays below one. In the extra determinant calculation of countlift.md use ρ in place of .01. For the term containing H² in that trace expansion, the inverse is bounded by 1/(1−y) on the positive part and one on the negative part. Summing uses the preceding block bounds. Including the smoothed count and its Lipschitz charge, the addition is at most

    12·.020 + .048 X + .63²(12w+√(12(12·.18+1.35w²)))/246
      + σ [128·.00065 Z + 2 E ((w²−X)/(1−y)+X)]/(2(1−ρ)).

All positive charges may ignore the cost-reducing powers on the marked rows. The total is affine in X apart from the Lipschitz bound already taken uniformly. determinant() takes both endpoints 0,w² with an upward bound for w itself. All terms before the endpoint maximization also apply with this upward bound as w in the definition of X.

For clarity on covariance changes, after the row substitutions the residual determinant of a diagonal covariance S is det(I−S¹ᐟ² K S¹ᐟ²)⁻¹ᐟ², with the mark scaling included in K. At S≤σI the underlying Gaussian integral is finite by sf<1. Fix every diagonal variance except one. By Schur complementation the determinant inside the negative power is a positive constant times one minus the varied variance times a nonnegative number, since K has zero diagonal. This proves monotonicity including the detached trial.

## The inverse on the plane

The needed compression of the scaled residual uses b=s/U₀, with ba≤.987. If b≤s₀ we have b≤s* and may use the retained bound directly, divided by U₀. Otherwise s*=s₀. Write r for the maximum eigenvalue of Rᵢ and −l for its minimum. Both magnitudes are nonnegative and r²+l²≤a² by pairing and zero trace. For −l≤x≤r,

    x/(1−bx) ≤ z x/(1−s₀x) + c,
    z = (1−s₀r)(1+s₀l)/((1−br)(1+bl)),
    c = (b−s₀)rl/((1−br)(1+bl)).

This is the chord bound in the variable x/(1−s₀x) for a convex fractional linear function. In the earlier case set z=1,c=0. Write A=1+k nγ/(1−γ), where k bounds the mass of U on each marked row, so P D² P≤A U+Q. The upper bounds on compressed coefficients in U,Q respectively are

    g = (z G + c A)/U₀,        gq = (z(G+1.9) + c)/U₀.

For r in a mesh interval take its upper endpoint and bound l using the lower endpoint. Each expression increases in r at fixed l, and at fixed r its dependence on l is fractional linear, so the checker takes both endpoints for l. Use 1+s gq for kq and A+s g for ku in the simple and detached bounds of roleprice.md. A smaller positive trial covariance can use the same compression bounds by monotonicity up to b. The detached inverse update on Q is unchanged.

For the angular calculation let M be the scaled residual times its inverse factor, thus M=(Rᵢ/U₀)(I−sRᵢ/U₀)⁻¹. Bound its spectrum by [−L,B] from a mesh for the scaled residual with endpoints r and −l as above, so B=r/(1−sr), L=l/(1+sl). For a unit vector x in P put z=xᵀMx≤gq. Then

    ‖(I−P)Mx‖² ≤ (B−z)(z+L) ≤ min((B+L)²/4,(B+L)(gq+L)).

The first inequality follows by averaging (B−λ)(λ+L)≥0 on its spectral measure and removing the component along x. The right side increases in both B,L. Use the upper endpoints on every rectangle for this bound and take K equal to the square root of the maximum. This replaces the midpoint bound of velocity.md since ζ lies off P. Use N=K√(1−.875²) and replace b₀+K there by max(g,f/(1−sf))+K. In particular the contrast condition for this trial is

    s v (1+s gq+s N 1024√b₆/6) < 1.

The old gradient and the scalar derivative estimates apply unchanged. These comparisons use only the original test at the selected detector rate, including its existing angular bound on the unmarked angular grades.

## Variations and numerical integration

Apply [residuebound.md](residuebound.md) before any signed comparison, at the original matrix schedules. The weighted average of the sums of the positive maxima on the last six rows is still at most one, since the factor 2/u₁ is paired with weight u₁/2. On either sign use 1.55 for the individual maximum and 2.65 for the range by the opening, image and binary bounds with u₁≥.66. The same estimates also bound the sum of maxima on each sign separately by 1.55 there. For the range use both signs of the image contrast. The first six rows are unchanged.

Use the calculation of periodicrow.md with these numbers in diagonal(). The corrections to the separate activities now use 59 in the angular integral and 81 in the simple ones, also when detached. This works even if the two signs choose different activities since 128t(3.45+1.55)≤59 and the simple activity charge retains factor 1−γn/12. The detached charge on the first six alone is still covered by 81/2. The zero-fee simple option at proxy .2625 pays the countlift.md fee for activity .320 and needs no slope correction. For a detached trial that fee is used on just the last six. The checker uses the factor α explicitly on the price within each trial, leaving diagonal charges at their full cost.

The radial quadrature in tiltfield.py uses the same positive integrands and clipping as [orbitplane.md](orbitplane.md). Write Q₀=4tq for the coefficient in B²=Q₀x, where x has weight exp(−x) on [0,∞). For a full field the logarithm before that weight is bounded by a polynomial in B² with nonnegative coefficients. At a shortened field of length j≤B it is bounded by the same polynomial at j² plus (B−j)√Y for the applicable clip Y. The angular trial uses only lengths ≤32. On each unit interval up to 240 one may choose any full option valid throughout, or any shortened option at an allowed integer j. For the shortened option use the tangent to √(Q₀Yx) at the midpoint, with midpoint value √((lo+hi)Q₀Y/2) and half-slope √(Q₀Y/(8(lo+hi))). In both cases the exponential including the radial weight is bounded in integral by the trapezoid, by convexity of the selected upper exponential. The choice uses both endpoints of a single option. On the tail use a shortened argument and the tangent at 240. Its slope √(Q₀Y/(4·240)) is less than one.

The checker rounds polynomial coefficients up in units of 10⁻¹². Products in their normalized evaluations round up. The shortened option subtracts j times a lower square root of Y and uses a lower bound on B² to determine allowed j. In the tangent use the upward rounded Q₀Y, which dominates throughout. Integer square roots give the upper midpoint and slope terms, restoring a unit on the left when subtracting the half-slope. For an exponential round the log up to a multiple of 1/10000. With h=1/10000 use the cubic Taylor polynomial of exp(h) as lower bound and add h⁴ for an upper bound by summing the positive tail. Repeating multiplication rounded outwards gives the fractional powers and bounds on exp(1). Integer powers for positive or negative logs follow by multiplication or division with upward rounding at scale 10³⁰. Negative integer arguments below −500 can be increased to −500. The final logarithm uses the existing upper routine. Floating point output does not certify any bound.

## Charges on the original law

The mask split changes no setup comparison. As in [allseed.md](../universal/allseed.md), retain the earlier exclusions and charge first passing at L3 by 40 using p₃≥1/40. Use the same opening screens, binary projections, primary and additional product integrations, M comparison, seven earlier image marginals and signed estimates. At the specified binary readings the residuals need only the retained observations, and the center uses just those fixed before the M pair. No new exclusion is needed for choosing powers. The number of distinct profile, opening, grade and step tuples remains at most 256 for both the original detector list and the new pricing list. The former controls the single residuebound.md charge below 2⁻¹⁴⁰. The latter fits the original [imagehash.md](../universal/imagehash.md) allowance. The current checker adds the same public costs, clips, internal exclusions and .001 log allowance as periodicrow.md. The other earlier restrictions and costs of that argument remain external as before. In particular this does not pay for failure of the weak lift, the two remaining matrix conditions or admission at L3.
