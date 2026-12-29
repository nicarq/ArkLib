# Paired sites for larger residuals at L4

Use the same original experiment, exclusions and hypotheses as in [traceplane.md](traceplane.md), with the changes below. These conditions apply even with only the initial 126 T₂ substitutions. The two joint bounds are exp(−90.84) and exp(−75.89), still sufficient on doubling. **Probability estimates for the residual tests are missing.** Run [balanced.py](balanced.py) after the preceding checks.

## Adjusted tests

Use ε=.01, α=.99 in the decomposition of traceplane.md. In the notation of [roleprice.md](roleprice.md) write u=nγ/(1−γ), and retain h for the extra tail allowance. For each sign require

    tr Sⱼ² ≤ 20 for every row,
    λmax(R) ≤ f,      f=6 if n=0, f=10 otherwise.

Write avg for the half sum across the two signs. Require

    avg (Σⱼ tr Sⱼ² + 17 ‖DΔ‖²) ≤ 72,
    avg tr R² ≤ 540 + 185u + 90h.

Let L,C,W be the original limits of roleprice.md and f₀ its upper square root of L/2. For s=.525t and, on unmarked grades using the angular comparison, also s=.566t, put

    J₀=1/(1−sf₀),    J=1/(1−sf),     M=R(I−sR)⁻¹.

Use only rates with sf₀<1, as in roleprice.md. Require on each sign

    P D M D P ≤ (C+sJ₀W)P + 1.9Q.

Only for the angular estimate also require ‖MP‖²≤WJ₀² or the following weaker bound for some b≥0,

    ‖(I−Q)MP+bU‖² ≤ WJ₀².

Indeed the gradient error η of [orbitplane.md](orbitplane.md) has Qη=0 as in roleprice.md. In the notation of the angular proof, for the unit base direction c in U, ηᵀc≥0 by the lower derivative inequality there and its field cap. Thus the cross term against mB c+w with w in Q can only increase on adding bU and dropping the Q output. The weaker norm bound then suffices by Cauchy.

These tests suffice by the exact inverse expansion on P. The upper bound on M for the gradient error is fJ≤f₀J₀. This recovers every former compression and gradient allowance. Possible polynomial upper bounds for M and M², used below, are

    R+sJ R²,    R+s R²+s² R³+s³J R⁴,
    R²+2s R³+s²(3−2sf)J² R⁴.

Indeed in the scalar expansion for (1−x)⁻² the remainder after 1+2x is x²(3−2x)/(1−x)². Its coefficient increases for x<1.

## A nonuniform cut

Follow the row proof of [rowanchor.md](rowanchor.md) on S. Group the 128 sites into pairs at separation 64. By the signed shift symmetry, each pair's diagonal two-by-two block vanishes. The total squared row norms λᵢ of the 64 pairs sum to tr S², and each is at most half that sum by symmetry across the cut isolating that pair. Order pairs by decreasing λᵢ. Partition this list into consecutive groups of sizes x₁,…,xₘ as in plans(). Sample one whole pair uniformly and independently from each group to form A. Here m counts pairs and the cardinality overhead is overhead(2m) of rowanchor.py.

For two distinct pairs from groups i,j use weight

    kᵢⱼ=2/(pᵢ+pⱼ−2pᵢpⱼ)  if i≠j,      kᵢᵢ=1/pᵢ,      pᵢ=1/xᵢ.

Multiply every block of S_AB by this weight to form H. An unordered pair of pairs is separated with probability 2/kᵢⱼ. Thus the expectation of the cut bilinear term equals the full centered quadratic as required by Jensen, now with H replacing kS_AB in rowanchor.md.

There are constants A₁,E₁ such that

    ‖H‖²_F ≤ A₁ tr S²,     E ‖H‖²_F ≤ E₁ tr S².

For bᵢ=maxⱼ kᵢⱼ the expected square is at most the sum of λ entries weighted by bᵢ throughout group i. Indeed each off-diagonal block pair has expected multiplier kᵢⱼ relative to the two orientations together. For the maximum, count the squared rows of the sampled pair with coefficient bᵢ², replacing λ there by the first λ of that group. Thus take the coefficient bᵢ² on the first entry only. For either coefficient list the largest prefix average times the total bounds the weighted sum by summation by parts. For the maximum list one may first subtract any d≥0 at the first entry and add d/2 to the resulting bound by the individual cap. This gives cut().

The rectangular map H intertwines the signed shifts by 64 on its two paired lists. Hence every positive eigenvalue of HᵀH has even multiplicity. At row rate τ and proxy p put y=(pτ)² A₁·20/2. For y<1 the cut determinant to power −1/2 costs at most

    1/(1−(pτ)²‖H‖²_F/2)

by multiplying only one copy of each eigenvalue pair and using the product lower bound by one minus the sum. Thus the chord and log estimate add at most E₁ (pτ)² tr S²/(2(1−y)) to the row log. The checker also verifies the centering inverse condition using ‖S‖²≤20/2 by eigenvalue pairing. The old scalar estimates apply since 2m≤10 in the angular calculation and 2m≤64 otherwise.

## Comparing the prices

Use the same pairwise allocation, basing the center's price on its own data and comparing both prices with a common trial at each endpoint. For proxy p and s=2pt subtract the full old determinant allowance

    pt(145+20u) + (log J₀−sf₀)L/(2f₀²).

Add α times the sum of the new paired determinant bound

    (log J−sf)(540+185u+90h)/(2f²)

and the paired cut costs including the activity fee as in rowanchor.md. This is valid because the other upper terms before the contrast and mark savings are nonnegative. The checker uses the same rounded old log value as roleprice.py. The two marked rows when present need only their individual 20 limits for the extra marked cost.

In the negative part one further saving is available. In the q interpolation of detached() the derivative before trace savings is at least t min(Y,2·.2625 kᵤ)≥.525t, with Y=55. Therefore subtract 2αβtq, β=31/128, already at the upper q endpoints by the same monotonicity argument used for v in traceplane.md. Each negative upper endpoint is at least q(0). Use this lower bound in place of 9.9 on that part. The other adjustments and fixed column multipliers are unchanged.

The unmarked cut cost and the diagonal cost can share one allowance. Use the same trial partition on both signs and let z be its coefficient on the unmarked block square sum. For d the averaged ‖DΔ‖², after including the Hölder powers the combined variable cost is at most

    α z (72−17d) + .127 t² d/ε.

Use the larger endpoint at d=0 and d=72/17. The constant .45 cost per row in the diagonal proof is separate. This comparison uses only the paired test, without any sign-by-sign assumption on either sum.

The checker includes .15 more log per summand than traceplane.md and prints the smallest remaining log margin. It uses the smaller saving across the admissible determinant options at each rate. This proves the bounds using the totals of traceplane.md.

## A center using only the 126 guaranteed substitutions

Here are two choices for the original positive comparison. Apply [outerplane.md](outerplane.md) on the guaranteed 126, with no additional rank tests. Use the actual count weights in both matrices and form C₁*=2C*−C₀*. Choose C₀* by mean substitution in the following additional T₂ cells and the corresponding unweighted diagonal centering. One may add any multiple of U determined by the center data at the specified grade and ordered mark labels. The labels index the separate estimates and are fixed before each mask average.

* If F[20:29] has a nonzero row, substitute all remaining images on bands 8 and 9. Indeed the first case of [lastpair.md](../universal/lastpair.md) retains the full first 256 big slots and can also fix the other four high bands. The projection varies only bands 8,9 with its exterior correction. The other products therefore remain fixed.
* Otherwise substitute all remaining images on bands 0 through 3. In this case the M comparison uses only low directions and its exterior corrections. All high bands can be fixed.

In both cases the corresponding rank exceptions concern the same earlier maps as in lastpair.md. None requires uniformity after conditioning on any extra varying readings. The center may use this retained information because the zero-sum shifts remove its mask price before the earlier scalar comparisons. The center energy a₀ itself remains unchanged. No further condition on the F rows is introduced.

## Diagnostic

Run [balancedstats.py](balancedstats.py) with the two runs directories used in roleprice.md. The script evaluates each center on all 126 records, independently of which activity case applies. It uses the smaller limits for both tail choices, t=.091 and .05, and the three profiles in their listed order. Add α(a+x)U to the center, taking a=(.2,.2,.05) and x=0 in the first case. In the second take a=(.38,.46,.22) and use seven bisections on [0,.23+.46u], keeping the lower endpoint when the trial compression ratio for the center is under .965. The script tests the selected value directly.

It checks the spectral caps by Cholesky factorization. For marks it checks a common upper matrix, adding the maximal x times U or its physical diagonal according to sign, and then tests the marked principal block of the inverse of I minus that matrix divided by ten, multiplied by γ, against I. This is the Schur test for the marked bound. The compression calculations use the polynomial bounds above and the gradient calculation also allows a direct solve.

The maxima of the six reported quantities were below .094 for averaged ‖DΔ‖², .841 for the averaged tr R² ratio, .996 for the compression ratio, .948 for the gradient ratio, 58.84 for the combined test with limit 72 and 18.38 for the block test with limit 20. These are floating-point geometry checks. They establish neither rank nor residual probabilities.
