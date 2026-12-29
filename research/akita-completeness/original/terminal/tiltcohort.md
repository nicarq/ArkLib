# A linear projection alongside the split trace

Use the repeated-block hypotheses of boost.md with m=2, counting only t=5,…,64 in each residue. Retain its good events, the exclusions of extprice.md, and the pre-L2 tests E₂≤180M and ‖A₂ᵀA₂‖≤800M. Adopt the split of rowschur.md, with a=54.25 E_X/10⁶ and c₂ the original selected L2 masks. Let w have thirty 128-coordinate blocks. Blocks 16 through 29 are one common deterministic vector of squared norm at most .073, fixed before setup for each returned root mask. All earlier blocks may be functions of X₂ fixed before the prospective L2 draw. Require ‖w‖²≤N, or clip the earlier coefficients to make it so. Set ℓ=⟨w,c₂⟩. Then on the original unnormalized submeasure

    log E 1_good exp(.096(a−1090)+4.896ℓ) ≤ K.

    N        K       u₁     u₂
    1.8    16.991   22.28  22.31
    1.6    16.310   22.42  22.45
    1.5    15.970   22.49  22.52
    1.4    15.630   22.56  22.59
    1.2    14.949   22.69  22.73

Consequently the hard test λ≤23 of rowschur.md can be replaced by λ−ℓ≤u₁, or λ≤24.1 of rowtier.md by λ−ℓ≤u₂. Indeed the positive part estimate with slope .096·51=4.896 costs at most exp(10.09)+exp(K+4.896(uᵢ−λ₀)), by boost.md and the new bound. This is a trade, with tighter thresholds where the projection is small. It neither bounds the incidences of the new residual tests nor proves the remaining spectral or opening hypotheses. This applies also if the event is reduced by conditions involving other data, dropping them for the upper bounds. Integrated comparison grids still require their density factors.

An example projection uses the g of linear4.md, replacing rows 16 through 29 of X₂ by the constant packed logical means, computing Σ gᵢ z°ₖᵢ/256 as a linear form on the prospective masks, and clipping the common block at √.073 then the remaining vector at the available radius. The repeated blocks are identical because every row contributes through the same negacyclic multiplication followed by summation over k. This targets the raw high contribution to the pure first-frequency Rayleigh quotient. All clipping, mean substitutions, quotient errors and other contributions remain in λ−ℓ. No numerical approximation to g or to the eigenvalue is needed by the bound.

## Comparison on a tilted submeasure

Dominate selected L2 by the fresh proposal for nonnegative integrals on passing trials, charging log .01 once. Keep earlier setup data and X₂. Put β=.2625, d=4.896 and replace each independent mask law P by

    ν_b(c)=P(c) exp(d⟨w_b,c⟩−βd²‖w_b‖²/2).

By l3/shape.md its mass is at most one. Pay G=βd²N/2 outside the joint integral. Use the opening comparison of extprice.md before Hölder and then weights .70,.14,.16 on W,H,images. The image estimate drops the conditional mask mass at fixed setup and X₂, since T₂ is formed before the mask. The high estimate at z=.096·54.25·10⁻⁶/.14 uses u=.525 z·800M/42325. In the auxiliary Gaussian integral with g standard normal, average first over ν. In addition to the existing Gaussian quadratic exponent, retain the linear term βd√(2z/42325)⟨A₂w,g⟩. Completing the square adds at most G u/(1−u) to the high log price since ‖A₂w‖²≤800M N. Include that surcharge with weight .14. We conservatively leave the earlier .01 inside the high bound and .011 in W.

For W perform the cohort.md and boost.md comparisons. The chosen mask rows are distinct in each part and at least 16 because the first occupied position is 15808+128·5≥16·1024. Drop unused conditional characteristic factors by mass at most one. All used ones are evaluations of the same function on their own grid only, so AM–GM for the two early factors and the joint marginal comparison still hold. The factor |φ|² now uses two independent tilted masks with their **difference** acting on the common grid. This identity holds also for complex φ. The Fourier series with absolute coefficients still sums to the indicated positive-grid exponential, integrated against the product submeasure. The odd Cauchy split remains valid, including its constant term.

## Transport of the separate grades

For D independent pairs the original difference law is the sum law of cohort.md by sign symmetry. Under the tilt any event of original mass at most 2⁻ᵏ has mass at most

    exp((p−1) βd²·.073 D) 2^(−k(1−1/p))

for every p>1, by Hölder applied to the 2D likelihood factors and the directional bound at pd. Taking A=βd²·.073 D/.693 and k≥(√A+√j)² suffices for mass ≤2⁻ʲ by p=1+√(j/A). Here log 2≥.693 follows, for example, from the first three positive terms of the atanh series at 1/3.

Apply this **separately** to the low valuation, both overlap tails and each of the eight harmonic upper grades in cohort.md. Their quantiles may then be aligned by the same layer-cake argument on the submeasure. This does not assert a quantile for a sum of dependent grades. On dyadic interval j use all component bounds at index k rounded up. Beyond the first k>600 use the absolute maxima including that entire interval. With s=.096·54.25·10⁻⁶/.70 and R=17/20, the log bounds at (8Rs,3,128), (8s/R,4,128), (8s,4,128), (16s,4,64) are 10.071,10.210,8.174,11.722. Their weighted total is 9.8465625 before .011. Run tiltcohort.py with cohort, extprice, signtier and their dependencies on PYTHONPATH, after the base checks of boost.md.
