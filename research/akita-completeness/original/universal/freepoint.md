# Keeping early openings in the phase integral

Use the honest reached law, weak lift at a fixed returned root proposal and ordinary query, and the full centered statistic χ=X+ℓ of [linearcombo.md](linearcombo.md). Take the prior exclusions for the positive comparison in [activity.md](activity.md), including the 43-row opening checks. As in [rawlinear.md](rawlinear.md) remove the late B₁ defect on the original bounded event using [clipb.md](clipb.md). Use the earlier law alone, with no trace, image, Z or V tilt. At either sign of λ the following bounds hold for the log of the integral of exp(λχ), for every input.

| abs(λ) | log bound |
|---:|---:|
| 3 | 18.11 |
| 3.2 | 22.74 |
| 3.3 | 26.16 |

Consequently the additional exclusion |χ|>38 costs less than 2⁻¹⁴² by Markov and summing the two signs. Run [freepoint.py](freepoint.py) after [slopeprice.py](slopeprice.py) with its dependencies. The claim is on a subprobability. In particular a marginal used with this estimate must still have the stated exclusions or be compared to such a marginal.

## Donor rows

Use the prospective comparisons of rawlinear.md, including release of the 45 late T₁ products and upper and late readings. Extend the 45 products to digit grids, charging their density and the L2 stopping factor in .013 as in linearcombo.md. Write

    u_b=L(mean X₂[b]),    e_b=⟨u_b,c₂[b]⟩,    Q_b=‖u_b‖²,
    ℓ=Σ_b e_b,    t=.2625 λ²/2.

Hold all masks and everything except the five entire grid rows b=24,…,28 fixed. In these rows put m=L(M₀) as in [payphase.md](payphase.md). Split just the grid integral by Hölder with weights w=.90 for λX and 1−w for λΣ⟨u_b−m,c₂[b]⟩. The latter costs at most

    5 λ²·31g/(2(1−w)),     g=(85/4)·16·128B/1024,

including its weight. This follows from the centered proxy norm in payphase.md, independence between the grid rows and squared mask norm 31.

On X use [renyiphase.md](renyiphase.md) at this w. With the energy coefficients removed, its envelopes and score cap still apply as in the cutoff proof of linearcombo.md. Keep the first harmonic sum at the original scale. Its coefficients depend only on the five donor masks. The remaining exponent comprises the harmonic error and w times the conditional variance charge L(d₀) of renyiphase.md. Now integrate donor masks weighted by exp(wL(d₀)+λΣ⟨m,c₂[b]⟩). With z=kA²/1.265 as there use weights wz/6 and 1−wz/6 on the random covariance and mask linear terms. The tilt-six result gives the same covariance fee in cov(w,abs(λ)), which includes the harmonic error. Add

    5t‖m‖²/(1−wz/6)

for the linear term by the prospective mask estimate. The normalized donor law depends on no earlier variables.

## Other masks

Use T=K(1.5)/.20 at abs(λ)=3 and T=135 otherwise, with K from scores(). Put r=⌈1000 K(abs(λ))/T⌉/1000, v=1−r. Pad to rT as in [slopeprice.md](slopeprice.md). Split the whole remaining integral with weights r times the three class proportions for the first harmonics and v for the other contributions. Use the phase prices of activity.md or raised() of slopeprice.py at the larger T. Let n be the true count from activity.md raised to at least 20. Use the seven additional mask factors only when n>20.

As in payphase.md, on a mask with unused phase weight U apply the normalized exponential at λ/(v+U) in those unused classes. Use the same linear slope on the v branch and assign the compensator entirely there. Mask integration then costs t Q_b/(v(v+U)) inside that branch. This factorization precedes the split and uses masks still fresh at fixed grid and earlier observations. Drop unused normalized characteristics before releasing the earlier grids. Use these rates on Q_b.

| Rows | U used | Rate |
|---|---:|---|
| 0 through 11 | 42r/64 | response |
| 12 and 13 | r | early |
| 15 | 43r/64 | partial |
| all remaining non-donors | 0 | raw |

Split row means by cell counts as in rawlinear.md. In the v branch charge suffix(13 raw/16), grid(10 raw/16) for the remaining late blocks, and .25 raw for the screened interior openings. Use price(response,n) from [projectedmean.md](projectedmean.md) at fixed first 640 big slots, after the opening step below. Then charge the first 256 slots by grid((9 partial+(min(112,2n)+9) raw)/16) for early T₁ as in activity.md. There is no V tilt here. The T₀ density and L1 stopping charge fit .05 inside this branch. The phase branches keep their .071 allowance.

## Sharing the opening price

Each nonscreened opening contributes a squared projected 32-cell mean divided by 32, times its rate. Bound the sum of rates by A+C where

    A=(n−1) early,    C=2 raw+partial.

Indeed among the first 64 openings select up to n−1 active openings, leaving at most one further active opening among the first 65. This accounts for one raw rate in C. Indices 65 and 109 use the other two rates. Complete any missing weights by zero vectors. The selection uses only the prescribed rows and the returned root mask.

The A contributions depend only on this fixed data and the prospective L1 point. In the v exponent move fraction r(A+C)/A of them into every phase exponent with multiplier v/r. This fraction is at most one and the weighted total exponent stays unchanged. The total rates **inside** the v exponent and inside each phase exponent are now all v(A+C).

In a phase class retain this extra positive weight on the point throughout the Y and interior opening steps. The pointwise density in [prioropen.md](prioropen.md), extended in [variablephase.md](variablephase.md), holds given the point and exposure on the required good set. After using it and dropping the indicator, the exposure can be integrated out. The initial row-14 offsets have already disappeared by the squared characteristic estimate. Neither the retained low Z₁ columns nor the early product factors use the point. Thus the added weight can be integrated separately on the fresh point. In the v branch use the unrestricted point integral at fixed X₁ after the suffix, late and screened opening comparisons and before the T₀ step, exactly as in rawlinear.md.

In both cases use Jensen over openings with weights proportional to their new rates, then over lanes with the diagonal weights of projectedmean.md. The constant and derivative-exception bounds of rawlinear.md apply unchanged. Since r+v=1 the combined charge is just

    opening(v(A+C)·.29376/(67·op·224),67).

All choices are deterministic at the indicated stages. No conditioning on an arbitrary successful later history or union over n is involved.

## Using only earlier observations

One can instead use [complete.md](complete.md) on the positive law, charging its 2⁻¹⁸² original exception once. Its successful comparison supplies precisely the upper and late values and the 45 raw products needed above. No Y₉ or V readings are needed. Keep the first 32 slots, T₀, formal D₀ and B₀, the upper root reading, X₁, L1 observations and formal level-one readings until the stated releases. After the suffix and late steps no late product is needed. For the remaining estimates the early T₁ readings use the first 256 slots. The response.md comparison with 640 slots can be used for the root variables by restoring the true earlier marginal before varying T₀. It does not hold the first 640 slots fixed through release of the late products.

With this choice every extra indicator needed in the proof may be taken measurable at H₀ of [leafplane.md](../terminal/leafplane.md). In particular the tests of complete.md use the earlier direction maps and T₁ readings. The opening and low-grid tests use T₀, the L1 masks and point, and X₂. The five-mask tests use the L2 masks. Retain the ordinary L1 and L2 stopping restrictions needed by the prospective comparisons. The χ marginal of this restricted earlier law is unchanged on adding independent substituted fields. Other restrictions need not be included in this scalar estimate.
