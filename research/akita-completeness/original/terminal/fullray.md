# Pricing the exact first-frequency Rayleigh form from the weak root lift

Use the five-donor comparison of fivepredict.md on X₂ rows 24 through 28, the Full exterior and notation of cash4.md, and the direction x of rayproof.md. Use the actual exterior binary grid, actual O₂ and the stipulated packed means on all T₂ cells. Write G for the positive Gram matrix before the shift, in millions. The statistic paid here is exactly

    Q = 3 x*Gx.

In particular it includes every low, middle and high digit of Z₂, all 512 positions, and every opening and binary cell. The remaining incidence issue concerns the excess of the leading eigenvalue over the Rayleigh form, the non-leading spectrum, and a price computable before drawing the five donor rows. There is no unpriced assumption on these rows in the exponential comparison.

## Interface

Write C, ℓ° for the supported linear log normalizer and raw linear statistic of fivepredict.md. The price P below uses only the non-donor cells, the prospective L2 masks, the L2 endpoint and the independent binary comparison grid. Put

    M = exp(Q−P+3ℓ°−C).

After dropping the L2 endpoint exception of donor4.md once on the original tree, E[1_good M]≤1.01² on the reached selected exterior. As in predict4.md put

    W=min(exp(104),exp(S+3(μ−23.2)₊)),     R=(W−1−exp(u) M)₊.

These are valid sufficient rows for the joint E₄≥25033103 price below exp(−92), with the same external comparison and earlier rank exceptions.

    U+C₃ cutoff      u       required E[1_eligible R] at most
       730000         4                  7
       720000         5                 35
       705000         6                535
       705000         6.5              268

Use the earlier-opening alternative of cash4.md at the reference cutoff if its requirements are met. The arithmetic in fullray.py includes the endpoint exception 2⁻¹⁴⁷. As a sufficient pathwise alternative at u=6.5 use S=0 and

    3(μ−x*Gx) + (P−3ℓ°) + C ≤ 76.1.

This gives R=0 pointwise. For a Schur test one can replace μ−x*Gx for μ>22 by ‖(I−xx*)Bx‖²/17−1.5·6β²/d² in the leading complex block under the complementary norm assumption of rayproof.md, provided the leading block does furnish μ. No such test is needed in the excess alternative. The new sufficient hypotheses still require proof on the earlier law.

## Opening and cyclic order

Use the definitions ω, γ, M₀, β, d², t, Kⱼᵤ, Lₖ and Yₖ of quad2.md, now with all columns 0≤j<512 and u=0,1,2 in Kⱼᵤ. Extend the digit formula off a passing trial by the unbounded high quotient. Write Hₖ=β Σᵢ γᵢ(hₖᵢ−8.5/256). Let oⱼ be the evaluation at ω of the appropriate packed O₂ cell on j<240, otherwise M₀. Similarly let vⱼ be the evaluation of the binary cell on 80≤j<272, otherwise M₀. In the following display take vⱼ=0 on j≥272. The actual amplitude is

    Aⱼ=(4+4β−2β·17/256)M₀+1.05 oⱼ+.53 vⱼ,
    Zⱼ=Aⱼ+Σ_{Kⱼ₀}Lₖ+Σ_{Kⱼ₁}Yₖ+Σ_{Kⱼ₂}Hₖ.

Then Q=t Σ|Zⱼ|² by direct evaluation, since the average output weight at one pure frequency is 7/4 and the direction's normalization is d. In the price, replace oⱼ on J=[192,232) by M₀, and denote this amplitude by A′ⱼ.

Set o=.079. Reserve in each of the five rows the two sets of k from donor4.md, ordinarily the two parity halves in [592,680). On a single Boolean bit use exactly its alternative faces. Every reserved cell affects Z₂ only at j≥240. This uses just the five complete grid rows, with no need for any other rows from the example in donor4.md. Outside its endpoint exception, fixing all other grid digits, the 40 opening cells at j in J are dominated by independent uniform radix-16 logical digits at density ≤1.015. Indeed the endpoint score is the same for each donor, and the five reserved inputs are independent across rows before any passing test.

Apply conditional Hölder in those reserved variables with weight o on the sum over J, weight 1−o elsewhere. In the former term use the opening comparison. Each independent opening amplitude has centered real-plane proxy 1.05²·112·85/4. Gaussian linearization at t/o gives

    d_O=1−2(t/o)·1.05²·112·85/4,
    P_O=o(log 1.015−40 log d_O).

Replace A by A′ and use squared-norm tilt t/d_O on J. This squared-norm expression is independent of the reserved digits, so it enters the other Hölder factor inside its power. Jensen in the remaining grid digits puts their expectation inside the concave power 1−o. Thus, besides P_O, one pays 1−o times the log moment of the new expression with all tilts divided by 1−o.

Take all 512 cyclic cuts. For each cut omit the first two consecutive columns in that order and multiply all retained tilts by 512/510. Each column occurs 510 times, so equal Hölder on these 512 exponentials is valid. Set

    ρ=(1−o)510/512,     Tⱼ=t/(ρ d_O) on J,   Tⱼ=t/ρ elsewhere.

For a cut integrate the pairs of donor columns with 3k mod 512 equal to j, in reverse cyclic order starting at the last column. Each pair occurs only in factors j,j+1,j+2, for the low, middle and high roles respectively. With the two omitted columns no wrap occurs into a retained factor. Conditional Hölder on the three roles with weights a=.28, b=.62, c=.10 therefore gives the product of the three nested mixed norms with low innermost, then middle, then high. Missing factors take value one. All six k in a given column are distinct. The resulting price is

    P=P_O + ρ Σⱼ Pⱼ.

## Per-column mean and middle variance

In this section suppress j. Use B for the five-mask donor map of fivepredict.md (separate from the shifted Gram matrix), z°ₖ for the raw response with donor logical values −1/2, and bₖ,Vₖ,Rₖ from quad2.md for Yₖ. The high mean is approximated by

    h′ₖ = β Σᵢ γᵢ z°ₖᵢ/256 − bₖ/16.

Indeed Hₖ=β Σγᵢ zₖᵢ/256−(Yₖ+Lₖ/16)/16 exactly. Use

    z=|A′+Σ_{Kⱼ₁} bₖ+Σ_{Kⱼ₂} h′ₖ|+.013

as a bound on the norm of the mean. The two errors .006 on the middle inputs and the two errors .006/16 on the high inputs are covered.

For each middle variable also use the following directional variance bound. Let Tᵢₗ and Xᵢₗ be the signed covariance and the remaining absolute error from quad2.md, and let Dᵢ be its diagonal bound. Write A for the real symmetric matrix with this diagonal and off-diagonal Tᵢₗ, and γ as a column. Put

    V′ₖ=β²[(γ* A γ+|γᵀ A γ|)/2 + Σ_{i≠l}|γᵢγₗ|Xᵢₗ].

This follows by maximizing the real quadratic form of Re(exp(iθ)γ) over the angle before adding the off-diagonal errors. Replace this bound by min(V′ₖ,Vₖ).

Fix T=Tⱼ and put d₀=1−2T·1925/a, s=T/(d₀b), ν=T/(d₀c). With B₁,B₂ now denoting the centered independent middle variables and y their deterministic translation including the high means, write

    F(y)=log E exp(s|y+B₁+B₂|²).

Use D(s) from quad2.md, with the new z and the two radii and variances at Kⱼ₁, and subtract

    Σ_i [(Vᵢ−min(Vᵢ,V′ᵢ))/Rᵢ²] exp(vᵢ)(exp(uᵢ)−1−uᵢ)

in its notation. This improvement is valid for each term involving just variable i with at least two powers of the linear inner product and any number of its squared norms. Use the variance on the axis of y on two powers, and the radius on all remaining powers. The other terms are unchanged. Thus F(y)≤s z²+log D(s). The same rule defines D(2s) with all exponents doubled.

## High integration

The exact gradient of F is 2s times y plus 2s times the tilted mean of B₁+B₂. Factoring out the squared mean makes the tilt denominator at least one by Jensen. Cauchy on the numerator and the preceding estimate at 2s give gradient norm ≤2s B₀ with

    B₀=z+√((V₁+V₂)D(2s)).

The Hessian of F at any argument equals 2sI plus 4s² times the tilted covariance of B₁+B₂. Hence for H the sum of the two centered highs,

    F(y+H) ≤ F(y)+2s⟨w,H⟩+s C₀|H|²,
    |w|≤B₀,     C₀=1+2s(R₁+R₂)².

This estimate is global, including nonpassing high values. The low-price calculation of quad2.md has already given the additive −a log d₀ and the coefficient b in front of F inside the outer high integral. Consequently the remaining log cost is c log E exp(ν(2⟨w,H⟩+C₀|H|²)).

Write H=Z+E by splitting the centered raw and the centered digit correction in the identity for Hₖ above. On the two high positions, real-plane proxy, variance and radius bounds are

    σ=2·(85/4)β² ‖Bᵀγ‖²/256²             for Z,
    V=Σ_{Kⱼ₂} (√Vₖ+√(β²·224·22)/16)²/256   for E,
    R=Σ_{Kⱼ₂} (Rₖ+β·7.5·114/16)/16           for E.

Use the independent raw digit signs, then triangle in L² within a given k and independence across the two k. The centered low variance used here is bounded by summing the two real axes. Z and E need not be independent.

Set w₀=.24, u₀=1−w₀. Apply |H|²≤|Z|²/w₀+|E|²/u₀ and Hölder with those weights. For the raw part Gaussian linearization gives

    x₀=2ν C₀ σ/w₀²,
    A₀=w₀[−log(1−x₀)+2ν² B₀²σ/(w₀²(1−x₀))].

For the second part put m=2ν B₀/u₀ and n=ν C₀/u₀². The vanishing linear term and the radius and variance bounds on each remaining power yield

    A₁=u₀ V(exp(mR+nR²)−1−mR)/R².

This completes the column price

    Pⱼ=−a log d₀+(T/d₀)z²+b log D(s)+c(A₀+A₁).

All denominators are positive for every mask. Indeed the three-frequency mean approximation at each logical entry is ≤2 by the bounds in quad2.md. Hence Rₖ≤β·7.5·114+β·170·2+.012. Also ‖B‖²≤2·5·31² and ‖γ‖²=224. The checker gives x₀<.987 even at these extremes.

## Evidence and limitations

Run python3 -B fullray.py after quad2.py, fivepredict.py and donor4.py. The point score is charged on the original law before proposal counts. The conditional calculation has shown E_grid exp(Q−P)≤1 at fixed non-donors, point, binary grid and masks. Now use the same prospective and donor comparisons as fivepredict.md, keeping their exceptional events outside exponential averages. This proves the M payment, not the excess hypothesis.

See [the joint numerical check](cashreplay.md) for the final statistic and its limitations.

The independent amplitude calculation matched three times the shifted direct Rayleigh value plus its known diagonal correction within .000003 on all 2240 fresh draws. The empirical 3μ−Q had mean −1.0694 and maximum −.1021. The empirical P−3ℓ° ranged from 72.5891 to 75.1073 with SD .4808. The deterministic test left side minus 69.6 had mean 4.8032 and maximum 6.4827. At u=6.5 no positive excess was observed. At u=6 there were 22, with pooled mean .7714. These checks do not prove the screen or expected excess at any fixed request.
