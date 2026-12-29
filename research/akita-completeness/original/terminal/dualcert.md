# A clipped L4 estimate from the realized spectrum

Use the ideal experiment and the observation and eligibility rules of free4.md. This is a written sufficient estimate for any fixed request. It does not prove the incidence of its spectral or comparison conditions. It replaces the earlier exponential average by explicit matrix inequalities. No high-dimensional integration over mask supports or sign patterns is left in these tests.

Run python3 -B dualcert.py beside free4.py, tilted4.py and their dependencies after the checks of signed4.md, envelope4.md and heat.md. All numerical acceptance inequalities in dualcert.py use rational enclosures. Floating logarithms only suggest roundings which are checked in the correct direction.

## Three versions

Require L3 admission at least 1/40. Use the separate binary suffix comparison of free4.md, e.g. B₂,V₂. On the comparison grid retain the actual binary cells as frozen exterior data. Use one of the following versions chosen in advance. T₃ requires only the signed correction test below and neither B₃ nor V₃. Keep earlier comparison failures in a common exceptional budget.

* Four uses the four free rows of free4.md. Form A with those rows replaced by the packed logical means −1/2. U is the first six opening energies plus rows 6 and 11. Require U+C₃≤939000.
* Full uses the entire T₂ grid, replacing all 2400 cells in A. U is the first six opening energies. Require U+C₃≤706000.
* Full with earlier donor uses the same full T₂ comparison. Require C₃≤0 and the earlier one-row X₂ comparison of tilted4.md with its indicated density and selection cost. No U test is required.

In A the output weight is √w as in e4.md. In each version intersect with the matrix tests below on the exterior. Then the joint probability of reaching X₄ and E₄≥25033103 with the indicated conditions is below exp(−92), apart from any earlier comparison errors. The statement on a binary suffix comparison is joint, so a downstream constraint may be dropped only after applying its pointwise implications. In particular no conditioning on reaching these tests is intended.

### Matrix tests

Work in **millions**. Set G=AᵀA/10⁶, and decompose G=LLᵀ+H with L having two columns, H positive semidefinite and HL=0. Let diag H have entries Dᵢ. Require the inequalities below for all unit vectors y in two dimensions. The last set J comprises positions 126 and 127 modulo 128.

    test                                       Four      Full
    ‖L‖² ≤ λ                                   24.9       25
    ‖H‖ ≤ f                                       6        6
    ‖H‖_F ≤ F                                   95       85
    Σ Dᵢ ≤ D                                   2865     2490
    Σ Dᵢ² ≤ V                                  8850     7000
    max Dᵢ ≤ l                                  4.3        3
    Σ (Ly)ᵢ⁴ ≤ k λ²                         .00121   .00116
    Σ Dᵢ(Ly)ᵢ² ≤ d λ                           1.83     1.43
    max (Ly)ᵢ² ≤ c λ                           .003    .0024
    Σ_{i∈J} (Ly)ᵢ² ≤ .0315 λ                    yes      yes

A natural choice takes the two leading eigenvectors scaled by square roots of their eigenvalues. Because w has period four, G commutes with simultaneous signed four-site shifts. On a conjugate plane of such shifts the two columns at consecutive sites of each fixed residue class rotate by an odd multiple of π/32. Therefore if the plane has eigenvalue μ and Pᵢ is the diagonal of its orthogonal projector, the fourth and weighted second sums for every direction are 3μ² ΣPᵢ²/8 and μ ΣDᵢPᵢ/2. This follows by summing the second and fourth powers of the cosines over 32 positions. Also max μPᵢ and μ Σ_{i∈J}Pᵢ suffice in the last two tests. An invariant plane can be used when there is more than one leading plane.

## From the tail to a minimum

At each eligible exterior and prospective mask tuple x, the later integral admits each of the upper bounds

    exp(−Rⱼ + tⱼ(xᵀGx−603))

at the reference opening energies 935496 and 705000 for Four and Full respectively. Include the indicated opening excess as described below. The tⱼ are in the new units and come from the nine low tilts u=40,50,…,120 millionths, s=.9u. The function rate in dualcert.py computes Rⱼ by rounding down the negative logarithm at the reference, checking its twentieth power. The original 40-fold selection price is already present.

In Four this is free4.md with the same substitutions and a separate calculation at every tilt. After the pointwise use of U+C₃ the point indicator may be dropped. In Full follow signed4.md with frozen binary suffix as above, charge the entire **next** suffix by 41664, and use H=135 for the carry bound of e4.md. The total price for regular protected openings uses M(4u)^(3/2) and for one Boolean coordinate M(6u) exp(344960u). The latter estimate is multiplied by at most 18/Q with Q the opening field size. The test using 1800 in the script permits a .01 relative addition, independently of the opening cutoff. As in tilted4.md, for the version with earlier donor, use that script's U(s,1310000) integral and its one-Boolean comparison instead. The upper bound for any one tilt is valid **at the same** fixed x after the point integration and all later comparisons. The common absolute exceptions remain outside the minimum. They total less than exp(−96) for Four and Full, and exp(−94) with the earlier donor, using its additional external comparison costs separately. In particular the very high U tail in that version is removed once, before taking a minimum. No new search chooses a tilt.

In Four and Full a permitted excess δ≥0 of U+C₃ over the reference increases each bound by at most exp(.000108δ). The displayed cutoffs cost less than one nat in Four and four in Full. Alternatively δ may depend on the pre-point exterior, with E 1_eligible exp(.000108δ)≤exp(1) or exp(4) over that exterior comparison, respectively. If δ depends on the point, in Full its Boolean contribution must be retained with the one-Boolean factor instead of using an unweighted average. For Four there is no premium on a one-Boolean endpoint. In the version with earlier donor the main term has at least three nats spare according to the final check.

## A two-dimensional lattice

Put T=.13 and p=Lᵀx. Multiply the integrand by

    exp(.031) (2/π) Σ_{z∈(2ℤ)²} exp(−‖z‖²/2+√(2T)zᵀp−T‖p‖²).

This factor is at least one by the translated Gaussian lattice estimate of envelope4.md. Write r=‖z‖²/2. For each site independently choose a tilt, rounded up to t by at most 10⁻⁶, decreasing R by .000603 for the centering. At that site the exponent involving p contains −(T−t)‖p‖². Bound it by its tangent at p₀=βλ√(2T)az where β=.243 and a=1/(1+2βλ(T−t)). Thus after factoring out the scalar term

    r(−1+4β²λ²(T−t)Ta²)−R−603t,

the remaining mask average is

    E exp(bᵀx+t xᵀHx),       b=√(2T)a Lz,       ‖b‖²≤B=4Tλra².

In particular Hb=0. This procedure picks a tilt for an entire site without conditioning on any component of x.

For r>370 take instead the trivial conditional probability bound with price at most 41, covering selection and earlier grid densities. Use t=0, β=.2625 and the linear moment bound of original/l3/shape.md in the same tangent calculation. This gives 41 exp(−r/(1+2βTλ)) per site. The denominator reciprocal exceeds .34. Pay exp(−.30·370) and sum the remaining exp(−.04r) over the lattice. Its sum is less than 64 by the integral bound (1+√(π/.08))². The use of the trivial bound is before removing indicators of the bounded events. All comparisons outside the displayed densities are charged separately.

## The heat estimate without quadrature

For each finite site and tilt, apply heat.md with C=2tH and the scalar mask envelope of envelope4.md. Use the same activity a₀∈{.18,.19,…,.30} for all 12 rows. Set p₀=a₀/(1+a₀), γ=1/1230 and w=2t·.283f<1. The compensated determinant is bounded by

    [−log(1−w)−w] (F/f)²/2,

by termwise comparison starting at degree two. The script bounds the bracket by its first 29 nonzero terms and a geometric remainder.

For g(x)=log(1+a₀ cosh x), one has on the entire real line

    g(x)−g(0) ≤ p₀x²/2 + p₀(1−3p₀)x⁴/24.

Indeed write wₙ for (2n)! times the coefficient of x^(2n) in the exponential of the right side. Then w₀=1, w₁=w₂=p₀ and

    wₙ = p₀(2n−1) wₙ₋₁ + p₀(1−3p₀)(2n−1)(2n−2)(2n−3) wₙ₋₂/6.

For n≥3 the two coefficients sum to at least 15p₀−30p₀²≥1 in the indicated range. Hence wₙ≥p₀. This proves the inequality by comparing coefficients with 1+p₀(cosh x−1). The increment of the pinned site is smaller and the absent site contributes zero. Adding the γ term and taking one-dimensional Gaussian expectations gives the upper bound

    adj(a₀) + (p₀/2+γ)(B+2tD) + p₀(1−3p₀)(kB²+12tBd+12t²V)/24.

Here adj bounds the twelve constant terms at zero including the envelope normalization. Its checker truncates the positive Bessel sum at 79 with the last term covering the remainder, and checks an upper logarithm against the positive lower exponential.

For the gradient h in heat.md, on an ordinary site hᵢ/bᵢ lies between

    low=max(0,p₀(1−(cB+6tl)/40)),      high=1/(4(1−a₀²))+2γ.

At bᵢ=0 the gradient is zero. For the upper bound use the Hessian estimate. For the lower bound g′(x)≥p₀(x−x³/40) for x≥0. After multiplying by 1+p₀(cosh x−1) and dividing by p₀, compare coefficients against sinh x. The cubic, quintic and seventh coefficients on the right are at most 1/8−1/40, (1/24−1/80)/4 and (1/720−1/960)/4 respectively, and later coefficients are nonpositive. The comparison passes to expectation for a Gaussian of nonnegative mean by oddness and subtraction of the two reflected densities. Use its third moment and monotonicity for the zero lower bound. At a pinned or absent site use [0,high].

Set d₀=(low+high)/2. The heat gradient term uses only h−d₀b and therefore costs at most

    t f B ((high−low)²/4+.0315 d₀²)/(1−w).

Adding the scalar, heat and envelope terms and taking the least over tilts and activities gives the per-site bound in dualcert.py. The sum groups equal radii, rounds each logarithm up to a multiple of .001, and adds the infinite tail. The script applies the stated spare factors and the common exceptions. These are joint estimates on the designated matrix and projection classes, without any inference from performance on samples.
