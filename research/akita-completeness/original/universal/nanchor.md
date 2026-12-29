# A common likelihood with different local witnesses

Assume weak lift and use npower on one disjoint grade side, one band and the ordinary endpoint. All notation for the prior, stopping comparisons, margins, omitted events and opening tests is as in ngrade, npower and ncore. The construction here permits a likelihood depending only on ζ=(ρ,e), the L1 prospective masks and independent point. The set of possible ζ is fixed before all image comparisons.

## Optimizing on the projected measure

Use the first residual likelihood of ncore with power c=Bd₀. The simultaneous Γ and row-12,13 adjustment of ncore is optional. More generally let s₀∈[0,c] denote the available power on the first likelihood in ncore, reserving the rest for npowerpoint. The exponent used below is t(a−1)≤c, with a=8/g and g in {5,6,7}. Here t is the weight of all held factors. Average the normalized positive measures of those factors with weights wᵢ/t to form ν, with the simultaneous price adjustments if used. Each of these measures is defined without imposing the side, M and S tests. Use their original common restrictions on bounded events. Write ν=ν_ζ dζ with dζ the *unrestricted prior* of the prospective masks and independent point. This notation disintegrates the density over dζ and does not renormalize ν_ζ. In particular ∫ν_ζ dρ has mass at most one at every e by ngrade.

Let A be the side event in npower including the true band, and A' its intersection with the same S cutoff as in ngradecut. The normalized mask probability cap is d_s. Use the uncut R=p_h(S) as there. For nonnegative moment slope s set

    Φ(ζ) = ∫ 1_{A'} R^(a−1) 2^(sS/10¹²) dν_ζ dξ.

One can price the held integral by

    J = a log₂ E_ζ Φ(ζ)^(1/a).

To see this, choose D=Φ^(1/a)/EΦ^(1/a). A zero denominator simply means the integral is zero. Otherwise it suffices to use D_δ=(Φ^(1/a)+δ)/(EΦ^(1/a)+δ) for δ>0 and let δ decrease to zero. Multiply **both** residual likelihoods of ncore by D_δ^(t(a−1)/c) before taking their powers s₀/c and 1−s₀/c. For the first likelihood this has mean at most one since its other factors have conditional expectation ≤1 at every ζ, and the joint residual comparisons may retain ζ. For the second likelihood, integrate the fresh L2 point with all earlier observations, residuals and padding fixed. This removes its original factor at cost one and leaves D_δ^(t(a−1)/c), again permitted by the joint residual comparisons of ncore. Apply Hölder in the measure with density the residual test to combine these estimates. No lower bound on s₀ is needed. Thus the main held integrals use (R/D_δ)^(a−1) times the S exponential. This multiplier is independent of donor letters and of the L2 point and is applied before their integration. The νᵢ used in Φ can therefore be specified in advance, after discarding all other restrictions as in ngrade. In particular they do not involve the chosen residual likelihood or its success indicator. The weighted arithmetic mean bounds the geometric mean of the held integrals, and this arithmetic mean is ∫Φ D_δ^(1−a)dζ. Its limit is (EΦ^(1/a))^a. The estimate does not discard an unbounded error as δ goes to zero. Each bounded rejection event has the same omission allowance for every positive δ.

Consequently use J in place of the held upper log of npower, with the identical outside prices and remaining R^Δ ≤ d^Δ. This includes the optional unheld shift of npower. For interpolation in (a,s) between two upper logs at the same final choices of νᵢ use the weighted geometric mean of the two D_δ functions, with weights proportional to the respective interpolation weights times (aᵢ−1). This has mean ≤1. Hölder gives the desired log interpolation in the fixed mixed measure. It suffices to have t(a−1)≤c at the final exponent only. The formulas for those upper logs are uniform in the choice of νᵢ with their assigned prices. The power-one endpoint uses no additional likelihood. Both side calculations may be added as in npower, using one residual allowance per distinct side and schedule.

## Pricing the projected moment

Put p_h(x)=Pr_ξ(A and S≥x | h)/d_s. This paragraph uses a normalized p, in contrast to the unnormalized R. For each x≥0 put

    Q(x) = E_ζ [∫ p_h(x)^a dν_ζ]^(1/a).

The expectation is outside the root. On A' with S≥x one has R/d_s≤p_h(x). Hence at each ζ the mass of this tail under

    dσ_ζ = 1_{A'} (R/d_s)^(a−1) dν_ζ dξ/d_s

is bounded by ∫p_h(x)^a dν_ζ. An analogous bound holds at strict thresholds, using the strict tail. If x exceeds the true S cutoff at e, use zero instead in the corresponding ζ. For clarity, writing r=s/(a·10¹²), Minkowski for the layer decomposition of 2^(rS) gives

    E_ζ Φ^(1/a) ≤ d_s [E_ζ σ_ζ(1)^(1/a)
             + ∫ E_ζ σ_ζ{S>x}^(1/a) d(2^(rx))].

Thus all the tail bounds and mass caps apply before taking the final a-th power, with slope s/a. This is just a finite sum of nonnegative increments.

Consider a single k at fixed e. Write Pₖ(h) for the conditional integral against 1_G dξ/d_s of either the one-pair tail or a capped positive part as in ngrade. The local upper bound needed is

    Uₖ ≥ E_ρ [∫ Pₖ(h)^a dν_{ρ,e}]^(1/a).

The expression on the right is the expectation **of** the norm. For each of these inequalities one may choose a different positive function Dₖ(ρ) with E_ρ Dₖ≤1. Indeed Hölder gives the desired bound from

    Uₖ = [∫ Pₖ(h)^a Dₖ(ρ)^(1−a) dν_{ρ,e} dρ]^(1/a).

These Dₖ are comparison functions only. They are never used as the residual likelihood. There is no union price, nor a need for common choices across k, thresholds or endpoint energies.

For M>n use the sum over k of the Uₖ via Minkowski. Apply the one-lane endpoint rule limit of ngradetail to each Uₖ directly before summing, since the root is already inside the endpoint average. This is M[n] in nanchored. One may clip the sum at one by Jensen.

For S fix e again. Let z_ρ=(∫p_h(x)^a dν_{ρ,e})^(1/a), with strict tail used throughout this calculation, and let q=E_ρ z_ρ. If q≥2⁻ʲ, use on that strict event the density (p_h(x)/z_ρ)^(a−1)/q relative to dν_{ρ,e}dρ dξ/d_s, zero where z_ρ=0. Its mass is one. For the k-th capped excess the expectation is bounded by Uₖ/q, by Hölder separately inside each ρ since (p_h/z_ρ)^(a−1) has conjugate norm one there. Therefore the strict tail above the ncount and ncjoint ceiling at j has q≤2⁻ʲ. This argument also allows the deterministic part of each hinge exactly once, since the test measure has mass one. Use j=1,…,149, then the identical true cutoff as ngradecut. Endpoint marks and the hard cap are unchanged. The assignment of the largest allowed masses in trim upper bounds the layer sum by the same decreasing rearrangement argument as ngradecut. Unlike npower, the index is j itself, and there is no extra power inside the endpoint comparison.

## A local likelihood from the outer masks

Let u_Q be the vector of means of the raw high response divided by 256, restricted to X₁ rows 0 through 64, at the eight high cells of the given pair. Take real and imaginary parts of all four frequencies in quartet Q, unattenuated. There are 16 quartets up to conjugation. As in ncurve and nquart, these rows have prescribed multipliers, so u_Q is determined by ρ and k. Conditional on supports its sign covariance has trace ≤51148 by the same calculation using the whole-quartet magnitude bound 114. In particular, for J₀=112000,

    E exp(‖u_Q‖²/J₀) ≤ (1−102296/J₀)^(−1/2) < 3.4.

Indeed linear Gaussian integration, the independent signs and the trace bound give the first inequality by the scalar product lower bound ∏(1−xᵢ)≥1−Σxᵢ. Use

    Dₖ = 1/2 + Σ_Q exp(‖u_Q‖²/J₀)/(32·3.4).

It has expectation at most one. For the energy test or the constant term, Dₖ^(1−a)≤2^(a−1). For each spectral summand use the corresponding Q, giving

    Dₖ^(1−a) ≤ (32·3.4)^(a−1) exp(−(a−1)‖u_Q‖²/J₀).

All affected low and middle cells in ngrade are already removed and charged at their deterministic ceilings. The high projection terms of ncurve and nquart at denominator c₁ therefore use their full denominator, with no affected split. For its intermediate denominator v<c₁ write V=4248 or 6904 as there. In addition to the previous centered, shift and inner-sign costs, the remaining term before outer-sign integration is ‖u‖²/(v−V). Here ‖u‖≤‖u_Q‖ for the single and attenuated projections and their conjugates. Replace the old outer-sign log cost by

    (a−1) ln(108.8) − (1/2) ln(1−102296·max(0,1/(v−V)−(a−1)/J₀)).

The script uses only positive denominators, with the threshold checked by integers. The ngrade order of the CP and single opening comparisons remains valid since these multipliers read ρ only. The Y envelope there uses floor 2⁻⁶, and the energy intercept includes (a−1)ln2 times the energy slope. Thus ∫Y Dₖ^(1−a) dν_{ρ,e}dρ ≤ .99 + 2^(a−1)/64 < 1.04. As in npowerbase the positive tail above the search interval is bounded by the cap times 2⁻¹⁶² in the normalized ratio. The lower end is now −25 on the quarter-bit scale, below the floor. One may also take the previously computed npowerbase bound with Dₖ=1.

## A uniform digit inequality

For the f entries in the F Jensen list use the following improvement of the uniform-grid log costs. A centered radix-16 scalar is a sum of four independent symmetric signs with weights A=1/2,1,2,4. The convex conjugate of log cosh on [−1,1] has series I(x)=Σ_{j≥1} x^(2j)/(2j(2j−1)), by integrating the series for arctanh and continuity. Its first ten terms I₁₀ form a convex polynomial in x². At an arbitrary y∈[0,1] put m=Σ_{j=1}^{10} y^(2j−2)/(2j−1). The tangent gives

    log cosh(Az) ≤ A²z²/(2m) + my²/2 − I₁₀(y).

Apply this for every sign in each of the 128 scalar coordinates. The log cost is p=128Σ_A(my²/2−I₁₀(y)), and the doubled transformed variance ceiling is v=⌈224Σ_A A²/m⌉. The choices y depend only on A and the candidate envelope. The packed orthogonal row computation of nquart and Gaussian integration now give at slope f/c₁ the price

    p + ln(c₁/(c₁−vf)) + 3 ln(q c₁/(q c₁−vf)) + f m₀²/(c₁−vf),

omitting the term with q for the scalar case. Here m₀ is the deterministic mean magnitude used in ngrade and q=25 or 1 for the quartet cases. Jensen on the list pays p only once. The zero marginal also fits. The unchanged grid extensions and small Fourier residual allowances of ngrade are still applied.

## Reproduction

With the npowerbase and ngradecut prerequisites regenerated, run

    python3 -B nanchorbase.py 29-1 29-2 29-4 29-10 23-2 23-4 23-6 23-8 23-12
    python3 -B nanchored.py 0 12 26 35 45 55 70 80 90 100 110 120 140

The outputs nanchored-b-g.json use the same rows, slopes and signed hundredth-bit units as npower. The dyadic mass calculation uses 384 bits, the integer powers of npower and upward rounding of s/a. The nanchor functions use only the ngrade assumptions, plus the common variables of ncore. No extra comparison of images through the full prior is implied.
