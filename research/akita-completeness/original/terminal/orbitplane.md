# A response-dependent plane for L4

Use the hypotheses, joint events, two comparisons and energy split of [adaptplane.md](adaptplane.md). The new sufficient conditions below let the plane grow quadratically in the L2 response statistic and change its direction. They give joint probabilities below exp(−91.87) and exp(−76.55) respectively, still below 2⁻¹³⁰ and 2⁻¹⁰⁸ after doubling. **The residual matrix conditions remain unpriced.** Run [orbitplane.py](orbitplane.py), which uses [orbitfield.py](orbitfield.py), after the previous checks and the additional scalar checks of [sharedpoint.md](../universal/sharedpoint.md) and [maskshare.md](../universal/maskshare.md).

## Moving the plane

Keep |χ|≤36.25 by sharedpoint.md at the same 2⁻¹⁴² charge. Put x=max(0,χ) and take the rank-two real orthogonal projection U on the first conjugate pair with row amplitudes α proportional to

    (.625+x/21.75 repeated six times, 1.05, 1, 1, 1, 1, .53).

Normalize α to have Euclidean norm one. Use the same plane for both matrices. Any real unit vector b on it has entries αⱼ cos(iπ/128+φ)/8 on row j with a common phase φ. Thus

    max bᵢ² ≤ .17/64,   b₄=Σ bᵢ⁴=3 Σ αⱼ⁴/256,   b₆=Σ bᵢ⁶=40 Σ αⱼ⁶/8⁶.

On any x interval both b₄ and b₆ attain a maximum at an endpoint. For a=(.625+x/21.75)² and S,T the sums of the squares and 2k-th powers of the last six unnormalized entries, the derivative in a of (6aᵏ+T)/(6a+S)ᵏ has the sign of aᵏ⁻¹S−T. The squared projection mass per marked row is at most K=1.05²/(6a+S), largest at the lower endpoint. The first six squared amplitudes never exceed 1/6.

In the notation of adaptplane.md replace q(x) and the four right sides by the following values. Keep all order, block, symmetry and measurability conditions.

| Line | μ | q(x) |
|---:|---:|---|
| 0 | .454 | 14.85+.68x+.0235x² |
| 1 | .176 | 20.2+.925x+.032x² |
| 2 | 0 | 24.2+1.115x+.039x² |

    tr R ≤ A=145+20u,         tr R² ≤ L=245+65u,
    λmax(U D R D U) ≤ C=.60+.45u,     ‖R D U‖² ≤ W=5.5+3u.

## A scalar envelope at the plane

For a row take h=.250,.255,…,.320, p=h/(1+h), e=.00082 and z=adj(h) of dualcert.py for twelve rows. Use

    g(y)=log(1+p(cosh y−1)),     m=p+e,     β=p(1−3p)/24.

The log moment at arbitrary linear field v is bounded by z/12+Σᵢ(g(vᵢ)+e vᵢ²/2). This is [envelope4.md](envelope4.md) with the smaller cardinality correction of [quartic.md](quartic.md). The pinned activity is smaller than h, so raise it to h in its normalized term only. Pad the unused site. The Hessian is at most σI for σ=.283, since g″=(h cosh y+h²)/(1+h cosh y)²≤9/32.

For y≥0 one has g′(y)≤p y+4β y³. Multiply by 1+p(cosh y−1) and compare coefficients with p sinh y. The first two agree. At degree five use p(1/24+(1−3p)/12)≥1/120, and at odd degree k≥7 use kp≥1. Also g′(y)≥p y through y=2, since

    (sinh y−y)/(y(cosh y−1))

decreases to a value above 1/4 on this interval. The ratio decreases by the decreasing positive-series coefficient ratios 1/(2k+1), k≥1, as follows by pairing terms in the differentiated quotient. The endpoint follows from exp(2)>7.

Consequently at field B b, B≥0, the envelope summed over all rows is at most z+mB²/2+β b₄ B⁴. For B≤32 its gradient has the form mB b+η with ‖η‖≤4β√b₆ B³, because every entry of the field has magnitude at most two.

## Removing the large projections

On the original source with prospective masks c, keep ‖Uc‖²≤Y, where the applicable Y is the last one reached in this table.

| x starts at | 0 | 10 | 14 | 18 | 22 | 26 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Y | 50 | 44 | 39 | 34 | 28 | 22 | 16 |

At fixed earlier history a failed cut gives a projection ≥√Y cos(π/32) on one of 32 evenly spaced directions. Use the scalar envelope at the best tested integer B from 10 through 35, paying for 32 directions. Use the maximum b₄ on the indicated interval. At each positive lower endpoint l multiply by the sharedpoint.md bound on Pr[χ≥l] on the retained earlier source, using the best pure slope. This is valid since χ and U precede the prospective tuple. Each of the seven results is below exp(−102) before the factor 40 for first selection. Pay their sum times 40 once instead of the old plane clip. In subsequent mask bounds on a schedule interval use the Y at its lower endpoint throughout. This only enlarges the retained event. The clip on the earlier fixed statistic and prospective tuple survives the same comparisons as the fixed plane.

## Integrating the unmarked masks

In grade 8 take f≥√(L/2), s=2σt, J=1/(1−sf), with sf<1 as checked. The determinant cost is at most

    H=sA/2+(log J−sf)L/(2f²)

as in adaptplane.md. For B≤32 the log moment of B bᵀc+t cᵀV c is bounded by H plus the polynomial in B²

    P(B²)=z + (m/2 + t m²(C+sJW)) B²
             + (β b₄ + 8tJ βm√(W b₆)) B⁴ + 16tJ f β² b₆ B⁶.

Indeed apply the Hessian bound at the base B b to each row. With all other rows fixed, integrate a Gaussian field for its positive semidefinite diagonal quadratic and apply the linear envelope to the combined field. This replaces that row by a Gaussian of mean the envelope gradient at the base and covariance σI, at the additive cost of the base envelope. The Gaussian substitutes into the quadratic only, since the base field has already been used. Iterate as in [rowschur.md](rowschur.md). The last Gaussian integral is finite by sf<1. Its mean term divided by t is

    (mB b+η)ᵀ V(I−sV)⁻¹(mB b+η)
        ≤ m²B²(C+sJW) + 2mB√W J‖η‖ + f J‖η‖².

This follows by expanding the inverse on b and using ‖V b‖²≤W. The proof only requires the diagonal blocks to be positive semidefinite.

Linearize tqU by two independent standard Gaussians. Half their squared norm r has density exp(−r), with field amplitude B=√(4tqr). With the clip the field can be shortened to any 0≤j≤B at cost (B−j)√Y. On each interval of length three through R₀=240 use either the full field with B≤32 throughout, or a common integer j≤32 with j²≤4tqr throughout. In the latter case use the midpoint tangent to 2√(tqYr). Both resulting exponential majorants including the density are convex, so use the trapezoid rule from above. Beyond R₀ use a shortened field and the tangent at R₀, integrating the exponential exactly with R₀>tqY. Floating point selects candidate bounds only. The checker rounds up all polynomial coefficients after z and rounds down the subtracted j√Y by dividing jY by an upper square root.

For all grades also allow the previous adaptplane.md price with Y as above and .15u replaced by Ku. In grade 8 take the smaller of the two bounds. Use the same marked-row savings as before.

## Allocation

Use the schedules of orbitplane.py with the same index convention as adaptplane.md. The trace list consists of zero and the five slopes in maskshare.md at their average prices less 7.03. The pure list consists of zero and the seven entries in sharedpoint.md. The same chord argument works at fixed actual U and fixed V, taking interval upper bounds for K,b₄,b₆ and Y at both endpoints. The allocation and its averaged alternative are unchanged, using the new prices and retaining the same earlier marginal restrictions. The checker counts at most 256 schedule entries.

Through x=20 keep the two opening regions of adaptplane.md. For x>20 combine them and use the ordinary classification throughout. All steps there satisfy j≤60. At step 60 the log price for the whole retained opening is at most .622+.000001 by summing the two bounds of [open12.md](open12.md). Hölder with step zero gives the charge .622j/60+.000001 used there. Since x precedes the prospective point and tuple, this choice is made before either integration.

## Diagnostic

Run [orbitstats.py](orbitstats.py) with each of the two runs directories. Using the same hypothetical full substitution and q(x)−.9 for the last line as in adaptstats.py, the maxima of the four ratios on the 126 nonzero records were below .939, .732, .859, .672. This uses floating arithmetic on actual recorded binary cells. These records informed the choices of constants and give no probability or rank guarantee.
