# Joint low and middle Rayleigh payment at five donors

This strengthens the class of paid scores in fivepredict.md by a direct nonlinear Rayleigh term. Keep its comparisons, density costs and remaining incidence condition R, using this M instead. In particular it applies on the comparison of ../universal/complete.md. This bounds an exponential moment for every fixed non-donor translation and every prospective mask. It leaves the relation of the paid score to the actual spectral statistic to be estimated. No tail bound for all original inputs is implied.

## Definition on the original data

Use ω=exp(πi/128), the packing P, complex numbers γᵢ=(Peᵢ)(ω), M₀=−Σγᵢ/2, β=5/8, d²=6β²+1.05²+4+.53² and t=3·1.75/(10⁶d²). The logical low and middle digits in each column k of Z₂ are lₖ and mₖ. For j=1,…,511 and u=0,1 put

    Kⱼᵤ={k<1024 : (3k+u) mod 512 = j},
    Aⱼ=(4+1.05+4β+.53·1{j<272}−2β·17/256) M₀,
    Lₖ=β Σᵢ γᵢ(lₖᵢ+.5),     Yₖ=β Σᵢ γᵢ(mₖᵢ+.5),
    Q=t Σⱼ |Aⱼ+Σ_{k in Kⱼ₀} Lₖ+Σ_{k in Kⱼ₁} Yₖ|².

This is three times the squared norm at the fixed frequency-one direction of rayproof.md in millions, with column zero omitted, the opening and binary cells replaced by packed logical means, and each high logical digit replaced by 8.5/256. The displayed expression defines the statistic directly. No comparison of the actual high digits to their replacements is assumed.

Take the mean-replaced raw linear term ℓ° and the exact sign normalizer C of fivepredict.md. The following price P₀ depends only on the non-donors and the prospective L2 masks. Then

    M=exp(Q−P₀+3ℓ°−C)

has reached selected expectation at most 1.01² on good comparison paths. Indeed E_grid exp(Q)≤exp(P₀) as proved below. For each support the remaining exp(3ℓ°−C) integrates to one in the signs. The L2 prospective and T₁ grid comparisons enter exactly as in fivepredict.md. The binary grid in the exterior integrates to one for this payment.

Thus for example at the reference opening and a=6 it suffices to prove that the earlier subprobability average of

    (min(exp(104),exp(S+3(μ−23.2)₊))−1−exp(6)M)₊

is ≤535. A deterministic alternative is S=0 and

    (3μ−Q−3ℓ°) + (P₀−69.6) + C ≤ 6

everywhere on those paths. In this alternative the first parenthesis contains the remaining discrepancy of the actual leading eigenvalue from the paid nonlinear direction and raw shift. P₀ and C can both be calculated before varying any of the five donor rows. No bound on this discrepancy or those two prices is required in the excess version.

## Ordered integration

Fix the prospective masks and non-donor data. The donor digit vectors xₖ are independent across k. Collect the two k with 3k mod 512 equal to j in group j. Group j occurs only in factor j as the low pair and in factor j+1 as the middle pair, reducing indices modulo 512. Omission of factor zero makes a chain. Integrate groups from 511 down to zero, using Hölder weights a=.32 for the low role and h=.68 for the middle role. At the ends use one for the missing factor. The result is the product of

    [ E_middle ( E_low exp((t/a)|Aⱼ+ΣLₖ+ΣYₖ|²) )^(a/h) ]^h.

In particular no interchange of mixed norms is made. The two low variables are independent of the two middle variables in each such factor.

By column4.md each centered logical low vector is subgaussian with proxy 22. For any complex phase the squared norm of the projection of γ on its real axis is 112. Indeed PPᵀ has diagonal 2 except for the two singleton intervals offset by 64, where the two corresponding squared cosines sum to one. The two Lₖ thus have combined real-plane proxy 2β²·22·112=1925. With

    d₀=1−2t·1925/a>0,       s=t/(hd₀),

Gaussian linearization gives the price d₀^(−a) times the h-th power of E_middle exp(s|Aⱼ+ΣYₖ|²).

## The two independent middle terms

Take the two k in Kⱼ₁ in either order. Let bₖ approximate E Yₖ within .006 and Vₖ upper bound E|Yₖ−E Yₖ|², specified below. Set

    z=|Aⱼ+b₁+b₂|+.012,   Rᵢ=β·7.5·114+|bᵢ|+.006,
    pᵢ=Vᵢ/Rᵢ²,    uᵢ=2szRᵢ,    vᵢ=sRᵢ²,    c=2sR₁R₂,    Eᵢ=exp(uᵢ+vᵢ).

Here |Yₖ|≤β·7.5·114. To see this, the sum of absolute projections of γ on any axis is ≤114 by the 512 equally spaced axes checked by quad2.py. The nearest axis differs by at most π/1024 and the Lipschitz constant is at most Σ|γᵢ|≤√(128·224)<170.

Define

    Dⱼ=1+Σ pᵢ(Eᵢ−1−uᵢ)
        +p₁p₂(E₁E₂ exp(c)−E₁(1+u₂+c)−E₂(1+u₁+c)+1+u₁+u₂+u₁u₂+c).
    P₀=Σⱼ [−a log d₀+(t/d₀)z²+h log Dⱼ].

Indeed expand the exponential after removing its deterministic squared-mean term. Terms homogeneous of degree one in either centered vector vanish by independence. For each other term of positive degree m in vector i, its absolute norm moment is at most Vᵢ Rᵢ^(m−2), by the radius bound. Bound complex inner products by products of norms. Thus the sum after the constant squared-mean factor is bounded by applying, in each variable i of

    exp(u₁x₁+u₂x₂+v₁x₁²+v₂x₂²+cx₁x₂),

the positive-coefficient rule 1↦1, xᵢ↦0 and xᵢ^m↦pᵢ for m≥2. This gives Dⱼ by evaluation and first derivatives at zero. All series are absolutely convergent by boundedness. This proves the price formula.

## Centering and phase-sensitive covariance

Use the donor matrix B, translations tₖᵢ and row vectors vᵢ of fivepredict.md. In this section use the scalar function m(u)=floor(((u+136) mod 256)/16)−7.5. Let hats denote normalized Fourier coefficients on ℤ/256 with negative phase. Put

    θᵢ=2π(tₖᵢ−Σ_l vᵢₗ/2)/256,
    Φ(v)=∏_{l:vₗ≠0} sin(16πvₗ/256)/(16 sin(πvₗ/256)),
    bₖ=2β Σᵢ γᵢ Σ_{l=1}^3 Re(m̂(l) exp(ilθᵢ)) Φ(lvᵢ).

Take G=.993612,U=.64 as in fivepredict.md. The total Fourier magnitude of m is below 28 and its amplitude at 128 vanishes since each step has even width. Its aliases have amplitude <.032 and its combined first through seventh magnitudes are bounded by

    (2.578,1.305,.881,.669,.541,.457,.396).

By the same marginal estimates the omitted terms cost at most β·170·28(15⁻⁵+G^(16·155)+U^155)<.006. For m² the constant is exactly 21.25 by the sixteen values, its total below 79, its first alias <.158 and the combined second magnitude <3.16. Its 128 coefficient also vanishes. Therefore, with xᵢ=G^‖vᵢ‖², use diagonal second moment bound

    Dᵢ=21.25+2 Re(hat(m²)(1) exp(iθᵢ)) Φ(vᵢ)
        +2·.158xᵢ+2·3.16xᵢ⁴+79(xᵢ⁹+U^155).

For distinct sites i,l the exact covariance contribution for the two true first harmonics is

    Tᵢₗ=2[(C₊+C₋) Re yᵢ Re yₗ+(C₋−C₊) Im yᵢ Im yₗ],
    yᵢ=m̂(1)exp(iθᵢ),    C±=Φ(vᵢ±vₗ)−Φ(vᵢ)Φ(vₗ).

This follows by multiplying the two real harmonics before averaging the centered donor digits. Use the following absolute bound Xᵢₗ on the remaining covariance. Apply the sum in fivepredict.md with the new amplitudes just listed. In item 1 use 28 in place of 41. Omit all terms involving frequency 128, retaining .001 for mixed first aliases. In item 4 delete the true first pair (already paid exactly), and use .032 in place of .03. The first true amplitude is below 2.547, giving the prescribed .001 bound. Item 5 uses the new combined magnitudes. Thus one may take

    Vₖ=β²[Σᵢ |γᵢ|² Dᵢ + Σ_{i≠l} (Re(conj(γᵢ)γₗ) Tᵢₗ + |Re(conj(γᵢ)γₗ)| Xᵢₗ)].

Retaining the signs in Tᵢₗ and Dᵢ matters numerically. Neither quantity is asserted to be positive separately after subtraction of its lower-order terms.

See [the joint numerical check](cashreplay.md) for the final statistic and its limitations.
