# A joint estimate for the Rayleigh square and the response energy

Use the eleven-row grid of [energyS.md](energyS.md). Hold the prospective masks and all other raw inputs fixed. Require the overlap and occupancy estimates of energyS.md, the second-moment cross estimates of [neartrace.md](neartrace.md), and the directional moments of [tiltsquare.md](tiltsquare.md) with bounds K,v,f. In particular the second-moment estimate on the two-digit energy in [earlier.md](../l3/earlier.md) is used. Require Nⱼ≤17000 for each pair with donors replaced by their means. These are sufficient hypotheses on a comparison, with no assumption of a particular native input or query. The comparison itself is not known for all inputs. The rank-one repeated case cannot simply supply these eleven independent rows.

## What this prices

Use Zⱼ,t from [fullray.md](fullray.md). Every contribution outside the three response digits must be fixed under the grid used here. In particular, an opening determined by these digits needs a separate argument, such as [adaptpoint.md](adaptpoint.md) on its specified rows. Set uⱼ=√t E Zⱼ with the expectation on this grid. Thus Q=3x*Gx=∑|uⱼ+Δⱼ|² with Δ as in [spreadH.md](spreadH.md). Let E_Z be the physical response energy at this level, including all three digits, using the unrestricted quotient on nonpassing paths. With r=.365 put

    A=∑ⱼ |uⱼ|²,    B=∑ⱼ (|uⱼ|−r)²,    P=∑ⱼ Nⱼ²/65536.

Let Cₖ be the signed mean correction from the frequencies ±1,±127 in energyS.md for the two low digits, |Cₖ|≤164. At 0≤s≤5.91·10⁻⁶ the grid satisfies

    .60 log E exp((Q+s(E_Z−10⁷))/.60)
    ≤ A + b + m(A−512r²) + nB
      + s [1024(9636.011+99.47)−10⁷ + ∑ₖ Cₖ + 1.05523 P].

[localtilt.py](localtilt.py) computes (b,m,n) for the supplied K,v,f and radius R≥max |uⱼ|. For the original directional v=2890, f=57750000 it gives

| K | R | b | m | n |
|---:|---:|---:|---:|---:|
| 1000 | .96 | 5.750 | .02850 | .03051 |
| 1000 | 1.72 | 5.789 | .02909 | .12552 |
| 10571 | .96 | 7.530 | .04554 | .05417 |
| 10571 | 1.72 | 7.716 | .04848 | .26206 |

Keep m exactly as displayed since its multiplier can have either sign. The larger K allows all eleven weight-31 masks. The table does not pay for small K or for v,f. The code also computes prices using the relaxed directional bounds. The **frequency-averaged** fourth-moment result of [fourprofile.md](fourprofile.md) on the Gram term alone does not prove any row of this table.

The radius 1.72 allows any fixed opening with the radix-16 bounds. The radius .96 suffices when all opening evaluations have been replaced by their packed means. Indeed |M₀|≤57 and each centered binary evaluation is bounded by 57. In u the two middle-mean contributions are each bounded by 31√C and their high corrections by one sixteenth of this, with C=tβ². The two high raw means contribute at most √(224C)·17000/256 by Cauchy on a common evaluation direction and the weighted pair norm. A centered opening evaluation adds at most 1.05√t·855. Use the constant terms of fullray.md. The estimates also apply to mixed replacements at the larger radius.

For the original eigenvalue term use

    3(μ−23.2)=Q−69.6−4.5·6β²/7.72715+3g,

where g=μ−x*Bx in [principal.md](principal.md). The gap g and any retained Gram terms depend on the same response digits. To apply this bound with them present requires a simultaneous pointwise upper payment or another joint estimate. Likewise the comparison density, first selection, pre-L2 tests and the distribution of A,B,P and ∑ Cₖ remain to be priced. No independence of these unpriced terms is implicit.

## Splitting only the high energy

Use conditional Hölder with unnormalized weights θ=.55 and .05, summing to .60. Give the second factor the upper digit energy alone. On one raw position its weighted mean raw vector y satisfies ‖y‖≤67. Use the high calculation of energyS.md at z=2s/.05. The coefficient of 1 at the largest s is below 99.47 and that of ‖y‖² below 1.05523. The same upper coefficients work at smaller s by convexity from zero. The y squared norms sum to P. All three digits still enter Q in the first factor.

## Tilting the independent positions

Write Wₖ for the combined energy of the two lower digits at k. Its conditional mean is bounded by 9636.011+Cₖ, its variance by 990000 and |Wₖ−E Wₖ|≤19209. Indeed it lies in [0,28672], its mean differs from 9632 by at most 164+4.011, and the second moment about 9632 suffices. For the first factor take the centered statistic

    Tₖ = (2√C ∑_d Re(conj(u_{j(k,d)})Yₖd) + s(Wₖ−E Wₖ))/θ,

in tiltsquare.md. For each k the linear combination uses the low, middle and centered raw projections L,M,X with coefficients of norms at most

    l=x₀+x₂/256,   m′=x₁+x₂/16,   x₂,      x_d=|u_{j(k,d)}|.

Here X is divided by 256. The centered high is exactly X−(L+16M)/256. The projections may use different directions. Put a=2√C/θ, b′=5.91·10⁻⁶/θ, σ²=42.5·112 K/65536. The following polynomials in the three x's have nonnegative coefficients and bound E|Tₖ|ⁱ for i≥2.

    H₂=1.2 a²[2464 l²+v m′²+σ² x₂²+2·112·.32 l m′
                    +2·112(.30 K+1.4√(2K))m′ x₂/256] + 6 b′²·990000.

Use the three cross estimates in neartrace.md and Young's inequality for Wₖ. For i≥4 let d be i rounded up to even and w=((d−1)!!)^(1/d). By the triangle inequality on Lⁱ, the projection estimates of tiltsquare.md and the moment bounds on Wₖ give

    Hᵢ = [a (w(√2464 l + σ x₂) + m′(f·886^(i−4))^(1/i))
             + b′(990000·19209^(i−2))^(1/i)]ⁱ.

Use H₃=.135 H₂+H₄/.54 by Cauchy and Young. The raw X has magnitude ≤114·682·7.5/256≤2280. Thus |Tₖ|≤14 even at R=1.72. The code uses rational upper coefficients, with each proposed radical checked by raising it to the required power.

## Two series and one scalar argument

Define Z=∑ Hᵢ/i!, D=∑(2ⁱ−2)Hᵢ/i! starting at two, stopping at i=72 with a factor of three on the last term. This suffices since both underlying absolute Taylor tails have ratios at most 3·14/73<2/3 from that term on. Then

    log E exp(Tₖ) ≤ Z,     δₖ² ≤ E(exp(Tₖ)−1)² ≤ D.

The first inequality uses centering. The second uses E exp(Tₖ)≥1 and that variance is minimized at the true mean. Substitute the power series of the squared difference. Let Z(x),D(x) denote the same polynomials with all three arguments x. Take ξ≥√D(r) positive, e≥√D(R) and use the coefficients aᵢ of tiltsquare.md with q=3/θ. Then

    F(x)=θ·1024 Z(x) + a₀ + a₁ ξ/2
          + D(x)[a₁/(2ξ)+∑_{i=2}^6 aᵢ e^(i−2)].

For the linear δ term this uses 2δ≤ξ+δ²/ξ. The sum of θ times the local log normalizers and the tilted-square cost is at most ∑ⱼ F(|uⱼ|)/512. Indeed for each monomial of positive total degree h in the three arguments, replace the product by the weighted average of their h-th powers with weights the multiplicities divided by h. Each role hits each j exactly twice as k varies. This reduction applies after forming the polynomials and requires no bound on variation of u from column to column.

On [0,R] majorize F by its tangent at r plus H(x−r)² choosing H for equality at R. The second derivative is increasing by the nonnegative coefficients. Round F′(r)/(1024r) up to m, adding (1024rm−F′(r))r to F(r) before rounding it up to b. The linear term uses 2r(x−r)=x²−r²−(x−r)², giving n equal to the upward rounding of H/512 minus m. This proves the displayed joint bound.
