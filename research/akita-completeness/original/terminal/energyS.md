# A joint energy estimate before the L3 mask integral

Use the original honest experiment on the fixed family of ../rank/variant.md with zero ordinary query. Write E_Z for the physical packed squared energy of the 3072 actual Z₂ cells in X₃. This note gives a bound on the earlier subprobability, including the selected L2 proposal. It needs no T₂, B₂ or V₂ comparison, no L2 opening and no independent copy of X₂. A subsequent independent grid may be integrated to one.

Use the good comparison histories of projection.md, including the eleven donor rows 16…21 and 24…28 and the exclusions in the first paragraph below. Then

    log E[1_good exp(s(E_Z−10,000,000))] ≤ L.

    s · 10⁶    7      10     14     18     21     24     27     30     33      36
    L        1.158  1.755  2.679  3.781  4.752  5.875  7.189  8.756  10.676  13.155

Interpolation with s=0 and between rows uses Hölder. For example, inside a product giving this term weight one third at s=7·10⁻⁶, the log price is ≤1.584. Remaining factors need their own prices on the original good measure. Run energyS.py after projection.py, phasegrid.py, mbudget.py, high4.py, trace4.py and their dependencies. There is no claim about unbounded prices on the complement. In particular any earlier exceptional histories must be removed while estimating a bounded event.

## Measure and exceptions

Use the purchased exclusions of projection.md for the root and donor comparisons, m=11 sparse-mask overlap and signed autocorrelation tests of ../l3/earlier.md, and max Nⱼ≤17000 in weighted.md, retaining only the corresponding good indicators. The max test concerns the raw pair with the eleven donors at means. These are already included in the 2⁻¹³⁶ estimate there when purchased together with L3 admission. If the L3 event used elsewhere is only a score threshold, retain the purchased exclusions explicitly in the common earlier event. Also remove the lowgrid.md strong-lift mask exception below 2⁻¹⁶⁷ and the high4.md occupancy failure, whose price is below 1.01 exp(−100) on the selected law. No point exception is added. In a statement for a different request the same proof applies if its eleven-row comparison, lowgrid.md strong lift, marginal bounds of projection.md and corresponding exceptions have been established.

Use the original L2 first-passing domination at factor 1.01 and the eleven donor grid of ../rank/donor.md at factor ≤1.01. Drop the passing indicator after extending the three digits with the last one an unrestricted integer quotient. All remaining X₂ cells are held fixed under this donor variation. At fixed L2 masks each raw response position k uses its own independent donor digits. In averaging estimates depending only on the retained X₂ cells and the prospective masks, unused donor-grid digits integrate to one, and the original marginal may be used after dropping the good indicators not needed in that estimate. Keep the earlier comparison exceptions up to their uses. These changes are not interchanges of conditional distributions on successful proposals.

## The two low digits

Write W as in ../l3/earlier.md at one position, d=341, G=.993612. Let sᵢ count the singleton hits, nᵢ=682−sᵢ, so nᵢ≥464. Write y for the weighted mean-donor raw vector divided by 256, with weighted norm defined by the square roots of the 128 logical energy weights δᵢ in wordprice.md. Thus at the pair j,j+512 the two squared norms of y sum to Nⱼ²/65536. Use Hölder in the donor grid at weights .55 and .45 for W and the high energy, respectively. Set w=s/.55. Before averaging over masks let Cₖ be the signed contribution to E W−9632 of the frequencies ±1 and ±127 in the unrounded raw word modulo 256.

The single-site estimate of ../l3/earlier.md leaves at most 112·224 G^(4d)≤4.011 beyond Cₖ. Its second moment calculation about **9632**, before the nonnegative extra terms for moving the center to 9900, is ≤990000. Since W−9632≤19040 and the exponential remainder after degree one divided by the square is increasing,

    log E exp(w W) ≤ w (9636.011 + Cₖ + w·990000 φ(19040w)),
    φ(x)=(exp(x)−1−x)/x².

Every term of Cₖ is a cosine of a non-donor phase with a coefficient and offset independent of k, at fixed donor masks. By the singleton chord in trace4.md their absolute coefficient sum is at most

    2·224·13.214 ((1−u)G^682+u G^464) ≤164,    u=341/(4·218).

This uses Σ δᵢ sᵢ=56·341 exactly. We retain the signs of these harmonics for a later average.

## The high digit

Use the centered raw term X and the rounding term R so the weighted high vector is y+X+R. Here X is the centered donor raw output divided by 256 and R has unweighted entries eᵢ+17/512 with e of high4.md. The centered raw digit proxy equals its variance 85/4. Hence X has subgaussian proxy with trace L=(85/4)·11·12152/65536, also its exact second moment, and norm ≤D=(85/4)·4·11·31²/65536. This uses the packing calculation of e4.md. By high4.md,

    ‖R‖≤8,     ‖R−E R‖≤8,    ‖E R‖²≤224·.054²,    ‖Cov R‖≤2.

The last bound takes K=11·31² there and then allows the maximum logical weight two.

A useful stronger first moment is E ‖X+R‖²≤77. To verify it consider one unweighted output with signed tap coefficients bⱼ on independent centered logical digits. Here Σ bⱼ²=nᵢ and Σ |bⱼ|≤682. To estimate E Xᵢ eᵢ expand e in its Fourier series. In each term with one centered digit inserted omit that letter from the characteristic product. Frequencies ±1 retain cost at least 460, and on that digit use

    |E d′ exp(2πi bⱼ d′/256)| ≤ 2π |bⱼ| (85/4)/256

by subtracting the constant, where d′ is centered. At ±127 retain the same cost but use E|d′|=4. For every other frequency except 128 retain cost ≥1356. Indeed for residue magnitude at least two each of the 341 original taps uses a physical singleton or part of a pair. A singleton or a sole occupied half of a pair pays at least four per surviving nonzero letter. Two occupied halves give one zero and one doubled coefficient of residue magnitude at least four modulo 256, paying ≥16 before deletion. Even if the deleted letter was the doubled one this leaves ≥4·(341−2). At 128 at least one odd tap in each of eleven rows kills the frequency even after deleting one letter. Therefore the absolute covariance per unweighted entry is bounded by

    2·.1612·682·(85/4)·(44/7) G^460/256²
      + .004·682·4 G^460/256 + 1.806·682·4 G^1356/256.

Use the high4.md diagonal second moment for e with |E e|≤.02. Adding the resulting R second moment and twice the last covariance across the 224 units of weight to L gives the claimed 77.

Put z=2s/.45. Use Cauchy on the linear and square fluctuations inside the high integral. For the square use B=2‖X‖²+128≥‖X+R‖². Taking only the exponential remainder at this larger argument gives

    log E exp(z‖X+R‖²) ≤ z(77+Δ),
    Δ=[exp(128z+2zL(1+2zD/(1−4zD)))−1−z(128+2L)]/z.

This is the Gaussian determinant comparison on X as in e4.md, using the true E B in the subtracted term. For the linear fluctuation, another Cauchy between X and R, and the variance remainder at 4z·8·67, give

    log E exp(2z ⟨y,X+R⟩)
    ≤ z·224·.054²/.04 + z [.04+4z (D+4 φ(4z·8·67))] ‖y‖².

Here ‖y‖≤17000/256<67. No independence between raw values and their rounding was used.

## Returning to the earlier source

Write u for the sum of the per-position constants 9636.011+w·990000φ(19040w), 77+Δ and 224·.054²/.04. Put τ=.15 and

    r = s·512 [1.04 + 4z (D+4 φ(4z·8·67))]/(65536 (1−τ)).

The checker rounds u and r upward. After paying s(1024u−10⁷) use Hölder with weights τ on the phase term and 1−τ on the pair term. For the first cost use phasegrid.md with t=1024·164s/τ and n=4 from the pure low Z₁ rows on the strong lift. Jensen uses the fixed donor mask coefficients and offset for each harmonic. Hold those masks and integrate all other signs with v=0, b=.25 and H=1. The attenuation estimate applies to 127 as well since 2·127=−2 modulo 256. No T₁ contribution to coverage is required. Drop all factors except the pure low Z₁ ones before using lowgrid.md. The density is ≤1.05·1.01·1.000000005. The support chord with a₀=.257 is checked in mbudget.py.

For the pair cost Jensen gives the mean over j of exp(r Nⱼ²). Use the marginal profiles of projection.md at each j before proposing the L2 masks. For the upper spectral bound Λ there we use

    Pr[tr Gⱼ>62000000 or Λ>x] ≤ tail(x)

on the common earlier subprobability, where tail() sums over all grades and all three types of frequencies. Indeed Markov at each allowed c with the moments of projection.md and the single or quartet conversion factors gives exactly the lines in energyS.py, including the fixed contributions 1440000 or 1485000. The density is enlarged to 1.05·1.01⁶. The additional 2⁻¹⁶⁰ covers the local errors at a **single** j since 18·(2⁻¹⁷⁸+1.01²(2⁻¹⁸⁰+2⁻¹⁸¹+2⁻³⁸⁰⁰+2·2⁻¹⁷⁰)) times that density is smaller. The marginal calculation is applied to bounded tests before the resulting tail prices are used.

With tr Gⱼ≤62000000 and Λ≤x, the original prospective mask proxy V=21/80 of ../l3/shape.md, Gaussian linearization, and the chord of the negative logarithm give at any 0≤a≤r with 2aVx<1

    E[1{Nⱼ≤17000} exp(r Nⱼ²)]
      ≤ exp((r−a)·17000²) (1−2aVx)^(−62000000/(2x)).

Use a=min(r,(1−V·62000000/17000²)/(2Vx)). This minimizes the bound and its value is nondecreasing in x by the log series at fixed a. Round upward in each bin. Charge trace failure in the final overflow bin, along with every remaining spectral tail, at exp(r·17000²). With upper endpoints x from 3,000,000 to 16,750,000 by 250,000 the bin masses are successive differences of the **upper tail profile**. This is valid by summation by parts on the exact nondecreasing price before rounding. The logged bound in pairs() includes that overflow and is before the 1−τ power.

Finally add .02 for the two earlier factors of 1.01. All remaining logarithmic roundings are checked against a lower exponential. None of the pair, phase or endpoint hypotheses justifies treating an actual selected mask as uniform conditional on the other observations.
