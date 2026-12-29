# Signed diagonal blocks in the six-direction comparison

Use [roleprice.md](roleprice.md) including its hypotheses, scalar cuts and schedules. The following replacement yields the same conditional bounds exp(−91.00) and exp(−76.05). It removes the trace test on the matrix with the positive parts of its mask-row blocks. The new price uses the original physical diagonal and squared block norms. The residual tests and these scalar controls still need probability estimates. Run [rowanchor.py](rowanchor.py) after the checks of roleprice.md.

## Replacement conditions

Use U,Q,P,D,u,v as in roleprice.md. For each matrix choose a real symmetric V commuting with simultaneous signed shift by 64 and real scalars eⱼ, with the same measurability rules as there. Require

    Cₖ* ≤ q(χ)U + vQ + V + ⊕ⱼ eⱼI,    diag V = 0.

Here the zero diagonal is in physical coordinates. In particular one can form the residual after subtracting q(χ)U+vQ, take eⱼ to be its largest diagonal entry on row j and set just the diagonal to zero to get V. No diagonal block needs a sign. On Sⱼ=Vⱼⱼ require

    tr Sⱼ² ≤ 8,    Σⱼ tr Sⱼ² ≤ 42.

Write n for the mark count, i=⌊100t⌋ in {3,…,9}, t the usual rate in millions. Require

    T=128 Σⱼ eⱼ + 3.3 min(v,15) ≤ tᵢ+15n,
    (t₃,…,t₉)=(83,87,94,97,100,101,103).

Keep the final three bounds of roleprice.md on R=DVD, dropping the first bound on tr R. On marked grades only one may also replace the last two bounds together by

    P D (R+sJ R²) D P ≤ (C+sJW)P+1.9Q,

where s=.525t and J is from roleprice.md. This gives exactly the same compression bound there by the inverse expansion. No change of the angular argument is needed since that argument uses no marks.

The fixed weight 31 pays 31t Σⱼ eⱼ. The zero diagonal gives zero trace after any row rescaling. The remaining issue is to replace a whole mask row by a Gaussian even in the presence of a signed diagonal block.

## Cutting a single row

Write S for its symmetric zero-diagonal block, x for its mask and τ for the row rate. Let m be a positive integer ≤64, A a uniform m-subset of the 128 sites, B its complement and

    k=128·127/(m(128−m)),   H=S_AB.

Take any center z and linear argument b. Put η=b+2τSz. Jensen gives

    exp(bᵀx+τxᵀSx) ≤ E_A exp(ηᵀx−τzᵀSz+τk(x_A−z_A)ᵀH(x_B−z_B)).

Indeed an ordered pair of distinct sites occurs in A×B with probability 1/k. The right side is only used inside the prospective row expectation.

At fixed A we use the product envelope of [envelope4.md](envelope4.md) at activity a=.250,.255,…,.320. Put g(y)=log((1+a cosh y)/(1+a)), z₀=adj(a) and

    Eₘ=.63 log(126/(126−m))+log((126−m)·123/((123−m)·126)).

In the last expectation one may integrate B first by the sum of g(y)+e y²/2 on its sites at their actual linear field y. The remaining law on A can be taken independent with mass 1/(1+a) at zero and a/(2(1+a)) at either sign. Pay z₀/12+Eₘ once for this row. Use e=.00082 if m≤10, or e=2/1230 for arbitrary m≤64.

To justify the assertion, take the two covering families of envelope4.md. In each, hold the optional anchor occupancies in A with their signs. Extract the activity on those sites before applying the cardinality estimate to the optional sites in B. If a family has N optional sites and required count r, this gives a common factor a⁻ʳ(1+a)ᴺ, the normalized independent anchor law and the normalized optional-site factors on B. The Fourier bound on the remaining count is independent of that count. Use F((126−m)a/(1+a)²) for the first family and F((123−m)a/(1+a)²) for the second. Relative to the original 126-site F the first costs at most the first term of Eₘ by [quartic.md](quartic.md). The second costs at most (126−m)/(123−m) times the first bound before taking logs.

For the quadratic correction in this application the ratio in quartic.md is at most exp(.073y²). Through |y|=2.8 it is at most one. Up to six the checker bounds (15+exp(|y|))/32 on intervals of width .01. Beyond six use |y|−.073y²≤1/(4·.073). Thus 2·.63·.073/(123−m) suffices for e. Missing optional sites in B may be filled by the normalized factors since these are at least one. Missing sites in A may be filled by independent centered variables since after integrating B the exponential is a convex function of the anchor variables. In fact its logarithm is linear plus convex functions of affine arguments for each fixed value at a pinned anchor. The same argument applies after averaging that sign. The two families now combine with effective pinned activity

    a′=(126−m)a/((123−m)(1+a)³) ≤ a.

If pinned in A, increase the normalized pinned probability to the ordinary one by convexity. If in B, increase the normalized g term and include its nonnegative quadratic correction. The increase in the constant log(1+a′) compared with the original pinned term is covered by the second term of Eₘ. This proves the product assertion, including when the specified count is impossible on some anchor values.

## Gaussian comparison at the conditional center

Use a separable quadratic envelope

    g(yᵢ)+e yᵢ²/2 ≤ Kᵢ+dᵢ yᵢ+p yᵢ²/2.

Use the tangent with upper curvature .283 at the base field of orbitplane.md for angular estimates, taking m≤10. Otherwise use d=0, K=0 and the simple scalar proxies of plainprice.py. For the rate .2625 with zero cost in that list, take a=.320 and add adj(.320)/12 on the row. The scalar inequality there with its 2/1230 term holds at this rate.

Assume 2pτ‖S‖<1. Choose z=(I−2pτ S)⁻¹(d+p b), so d+pη=z. In B the change in field away from η_B is τkHᵀ(x_A−z_A). The linear part of the quadratic envelope in that change cancels exactly against the centering at z_B. The extra term is

    p(τk)² ‖Hᵀ(x_A−z_A)‖²/2.

Linearize this positive quadratic with an independent standard Gaussian and use the same envelope on A, now with a field change linear in that Gaussian. The linear change again cancels, this time against z_A. Beyond the fixed costs the result is

    exp(Σ Kᵢ+dᵀη+p‖η‖²/2−τzᵀSz) det(I−(pτk)²HᵀH)⁻¹ᐟ².

The first factor equals the expectation at a Gaussian of mean d and covariance pI times exp(Σ Kᵢ), with the original linear and quadratic arguments, except for the missing factor det(I−2pτ S)⁻¹ᐟ². This missing factor is at least one since tr S=0. Thus the whole row can be replaced as in roleprice.md after charging the cut determinant.

For R₀=8, require y=(pτk)²R₀/2<1. This implies the previous invertibility condition by ‖S‖²≤R₀ and k≥128·127/64². Now ‖H‖²_F≤tr S²/2 and its mean is tr S²/k. Bounding a product of terms 1−xᵢ by 1−Σ xᵢ from below and using the chord of the inverse square root gives the following upper bound on the log of the average determinant factor,

    2((1−y)⁻¹ᐟ²−1) tr S²/(kR₀).

This argument is uniform in b, which includes all fixed other rows during the Gaussian substitutions. For a marked row use the same row Hölder step as in roleprice.md. With w=1−γ it gives the Gaussian substitute of covariance pI/w, the same mark saving and w times the single-row extra costs at τ=t/w. Indeed in this case the linear envelope is centered at zero, and raising the Gaussian estimate to w changes its linear quadratic exponent to that of the inflated covariance. The local determinant with exponent w can be raised to exponent one since tr S=0. Monotonicity of the final determinant under increasing the individual site variances still holds. Apply the Schur argument to one coordinate at a time, using its zero diagonal entry.

## Total extra price

The checker uses a common trial m for unmarked rows and another for marked rows. It sums Eₘ and the cut determinant costs using the squared block bounds above. It includes adj(.320) in every simple estimate. If Δ is this total cost, p=.283 on the angular estimate and .2625 otherwise, the checker verifies over all scheduled grades and steps

    (31t/128)(tᵢ+15n)+Δ ≤ ptA.

Since 3.3·31/128>3·.2625, this also gives the trace saving of roleprice.md, including in its chord arguments. For the heterogeneous simple proxies the cut price uses the larger .2625, valid by monotonicity of the cut determinant bound. This proves the claimed transfer.

## Diagnostic

Run [anchorstats.py](anchorstats.py) with the two runs directories used in roleprice.md. It takes the actual physical diagonal maximum on each row, then zeroes the diagonal. It uses the full substitution at .05 for t<.05 and .091 otherwise, by the earlier domination, checking T against 83 and 94 respectively. It applies the smaller non-tail limits throughout. On marked rows it checks the compression test at both 0 and .16 as coefficients of R². These cover sJ at the smaller limits, so the resulting comparison suffices even where the schedule allows larger limits. On the 126 records, the six ratios for T, tr R², the two compression tests, the sum of squared block norms and their maximum were below .936, .618, .770, .714, .740, .739. These checks use floating point. They do not establish the required probability estimates or ranks.
