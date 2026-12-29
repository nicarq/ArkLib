# Integrating the Z₂ energy in a centered matrix test

Use either Full opening version of rayproof.md and its earlier good histories. Keep the binary grid comparison and the designated X₂ donor b. This replaces all spectral and scalar tests in that note by the conditions below. They are still joint intersection tests on the frozen exterior. This argument does not establish their unrestricted incidence.

## Conditions

Use the same fixed x, P, B, B₀ and r as in rayproof.md. Extend P to the real projection which deletes x and its conjugate in the first group and is the identity elsewhere. Let Π select the first six mask rows. For all cases require

    largest eigenvalue of PBP ≤ f,
    x*B₀x + r/17 ≤ 23.55,
    J = ‖B−1.4Π‖_F² − 2(x*Bx)² − 4r ≤ 625.

Use f=5 in the eleven-donor case. For the one-donor case use f=7 but retain also the compression bound 5 within group one. These tests need no chosen leading eigenvectors. The norm of the remaining matrix is not being bounded by the Frobenius norm of its diagonal alone.

* In the one-donor version retain the same X₂ donor and 1.01 density of rayproof.md. Require the total packed middle and high energy of Z₂ to be at most 5100000. No further early conditions are needed.
* In the eleven-donor version there is no Z₂ energy test. Use the earlier comparison and high-norm exceptions of projection.md. In particular remove the m=11 autocorrelation and overlap exceptions of ../l3/earlier.md and the max Nⱼ>17000 overflow event of weighted.md. For the family and query in ../rank/variant.md these are already included in the 2⁻¹³⁶ budget of projection.md. On another request this version requires the same eleven-donor comparison and exceptions, and the marginal earlier spectral price specified below. The total earlier density for the energy estimate must be at most 1.05·1.01⁶.

The resulting L4 joint estimates have log below −93.53 and −92.11 respectively, apart from earlier comparison and history exceptions. This is a written proof using the same candidate sequence as before. No trial is drawn with a new distribution on the actual path.

## Centering and a linear energy price

Let E be the total packed Z₂ energy. Use the designated plane and positive residual H of colorproof.md. Interlacing in group one and its conjugate shows ‖H‖≤f and

    ‖H‖_F² ≤ ‖PBP‖_F²
            = ‖B‖_F²−2(x*Bx)²−4r
            = J + 2.8(224 E/10⁶−1152) − 768·1.4².

Indeed the eigenvalues after the largest in a complex block are bounded above by the corresponding eigenvalues of the compression, so their positive parts satisfy the same inequalities. In the Frobenius identity the single complex block loses one squared diagonal and two cross squared norms. The conjugate block loses the same amount. Finally tr ΠB=224 E/10⁶−1152 by the shifted weights in shiftcert.md.

Use smooth4.md in place of the scalar bound of plane4.md. Write q₀=(p+2γ)t. The trace estimate of shiftcert.md now gives

    tr H ≤ 47+2f+√896 ‖H‖_F
         ≤ 47+2f+29.934(47/2 + ‖H‖_F²/94).

For clarity the constant 47 comes only from the residual tail projection estimate. The tangent at 47 in the second line is valid even if the actual norm exceeds 47. Combining the heat and fourth-power terms, the coefficient of ‖H‖_F² is

    b = [p(1−3p)/2+(m−p)²]t²
        + [−log(1−w)−w]/(2f²) + q₀·29.934/94.

Thus one pays the known shift in the last line of the Frobenius identity together with 625, all multiplied by b. The remaining energy tilt is s=b·2.8·224/10⁶. The weight of μ−24 is the θ of rayproof.md. All slopes below are positive.

## One donor

For a requested energy slope s use the middle and high test pointwise. On the earlier comparison the 1024 low cells use disjoint donor digits at fixed prospective L2 masks. The parity argument of column4.md gives conditionally independent low digits uniform within their given parity classes. Their squared means are 22 and 21. The squared digits lie in [0,64], so their centered log moment at tilt x is at most 512x² by Hoeffding. For the conditional means the fair parity shifts are ±1/2 and independent within each aligned 32-position interval. Separate the four blocks by Hölder for another cost at most x²/2 per position. With squared weights summing to 416, a log price on the energy is therefore

    s(5100000 + 1024·224·21.5) + 1024·416·514 s².

No independence from the retained middle or high test was used. This is the function energy in the checker, before the earlier density.

## Z₂ at fixed prospective L2 masks and fixed non-donors

Use the eleven-row comparison grid. Let Nⱼ be the weighted norm at the pair j,j+512 with donor cells replaced by packed logical means as in weighted.md. Distinct response columns use independent donor digits. Use equal Cauchy powers over this grid for the two low planes together and the high plane.

Write W for the two-low-plane weighted energy of one column. The m=11 test gives E W≤9900 and E(W−9900)²≤990000. Here and below expectations in this paragraph are on the donor grid. Let sᵢ be the support count hitting the 32 physical singletons at output i. On the prospective mask law the event that some sᵢ>218 costs at most

    128 (binom(128,31)/2⁹⁸)¹¹ ((3+c)/4)³⁴¹/c²¹⁹ < exp(−100),  c=21/4,

by extending the nonnegative weights to the entire shell and using the elementary symmetric mean inequality. On its complement, Σ wᵢ sᵢ=56·341 since each translate of the singletons has weight 56. In the single-output Fourier estimate of ../l3/earlier.md the frequency lifts of ±1 cost G^(682−sᵢ), G=.993612. Interpolate on [0,218] by the chord. The deviation from 9632 is at most

    2·224·13.214 [(1−u) G^682 + u G^464] + 112·224 G^1364 < 168,
    u=341/(4·218).

Thus we may use μ₀=9800 there, still with centered second moment ≤990000 since the mean is ≤9800. Use μ₀=9900 on the rare support event. For X=W−μ₀≤19040 the Taylor remainder after the linear term divided by X² is increasing. The total low log price after the square root is at most

    1024 s μ₀ + 512·990000 (exp(2s·19040)−1−2s·19040)/19040².

For the high digit use 42325 h(z)²≤z²+27925 from ../Quadratic.lean. At one column the weighted raw centered response has covariance proxy of norm at most b=(85/4)·4·11·31² and trace (85/4)·11·12152 by the packing calculation of e4.md. Use the deterministic 31 bound for each mask operator norm. The Gaussian determinant comparison at 2s/42325 gives after the square root the log price

    1024 s (224·27925 + c·11·12152·85/4)/42325 + (sc/42325) Σⱼ Nⱼ²,
    c=1/(1−4sb/42325).

## Remaining earlier average

Jensen bounds the exponential of the last term by the average of exp(r Nⱼ²), r=512sc/42325. Retain the overflow cutoff. On the good pair spectrum use the .2625 proxy of ../l3/shape.md and the determinant estimate for one prospective proposal. Convex interpolation of −log(1−2r·.2625x) between 0 and 6000000 bounds its price by

    (1−2r·.2625·6000000)^(−31/6) .

For the bad pair spectrum add exp(−37+r·17000²). For rare support add exp(−100+r·17000²+1024s·100) to allow the higher low-plane center. These estimates do not require independence of the tests. The checker bounds the log of this sum by the good determinant log plus the two extra terms, using log(1+x)≤x and the fact that the good multiplier is at least one. This completes the eleven-donor log price for E, also before the earlier density.

The required bad pair price is the average over j of the earlier mass where tr Gⱼ>62000000 or ‖Gⱼ‖>6000000, at most exp(−37) before drawing the L2 prospective proposal.

On the family of projection.md the overlap and overflow exclusions are already charged in its 2⁻¹³⁶ bound, including the overflow bin with m=0. Retain the same earlier good indicators. To check the pair spectrum, use the same 64 single roots and 16 quartets and the same grade-specific unnormalized moments. For multiplier ℓ=1.8 or 1.125 and fixed upper contribution B, Markov at each eligible c gives

    exp(moment(c,q,μ,grade)/DEN − (6000000/ℓ−B)/c).

Use B=1440000 for every single frequency and 1485000 for every quartet. Sum the best bounds for each alternative and grade. The checker gives less than exp(−39) at each j. The raw and trace exceptions of projection.md are below 2⁻¹⁶⁰ per pair and the additional local comparisons there cost at most 1.01². This proves the required exp(−37) inequality. It uses the pair estimate as a marginal price only and incurs no 512-fold union.

## Joint integral

At a given lattice site and step use Hölder with energy weight a in {.2,.3,…,.8}. Use only weights with s/a≤.00002 in the one-donor case and s/a≤.00001 in the eleven-donor case. Both price bounds operate on the same original subprobability of earlier good paths followed by the independent binary grid. They can use different comparisons after Hölder. If energy is the log bound just proved and L is the function in rayproof.md, the joint multiplier before the earlier density is at most

    exp(a energy(s/a)) · [exp(−2θ)+exp((1−a)L(θ/(1−a)))].

This uses subadditivity of the power 1−a. The earlier density enters only once, since each individual density is raised to its Hölder power and both are bounded by the stated common factor. The minimum over step and weight is taken per site after integration over the earlier source, always using uniform deterministic upper bounds. Neither the step nor the Hölder weight is chosen by inspecting a realized history. The μ>33 bound, lattice tail and common exception are the same as in rayproof.md.

Run python3 -B shape4.py after the rayproof.md and projection.md checks. This also runs the exact scalar bound of smooth4.py.
