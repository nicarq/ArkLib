# Upper tails for the 198 images and the original response

Use X, r and the original reached law of second.md. These are the normalized centered contributions of the 198 covered images and the other 102 images, respectively, with x_D = X+r. Here are unconditional joint upper bounds, with no normalization by reach.

| z | Pr[R2 and X≥z] in ppb | Positive-part threshold s used |
|---:|---:|---:|
| .30 | 3153362 | .25 |
| .40 | 329146 | .35 |
| .50 | 71849 | .40 |
| .60 | 20523 | .50 |
| .70 | 8511 | .55 |
| .80 | 4199 | .65 |
| .90 | 2451 | .70 |
| .99 | 1680 | .75 |

For example, the original multiplier reaches five with r≤.20 on reached probability at most 20523 ppb, because that intersection requires X≥.60. This is an upper bound on the intersection with that condition on r. The full event remains unestimated at this scale.

## A local nonnegative comparison

Give the same weights u=1.79w and normalized slots V_i as in second.md. Let X₀ omit at most 64h of split rounding in X. For s≥0,

    (X₀−s)₊ = (Σ u_i V_i−s)₊ ≤ Σ u_i (V_i−s)₊.

This uses only Σu_i≤1. It is the inequality in CoveredTail.cover. Structural zeros give zero on the right.

Let P be any polynomial convex from s upwards and let z≥s satisfy m=P′(z)>0, d=P(z)−m(z−s)>0. If v≤x+e and e≥0, then

    (v−s)₊ ≤ P(x)²/(4md) + e.

For x≥s the tangent m(x−s)+d is positive and its square is at least 4md(x−s). This is CoveredTail.tangent. The polynomials used here are products of monic linear factors whose roots in thousandths occur in known_set and res_set in covered_tail.py. All Taylor coefficients of degree two or above at s are checked nonnegative, and the code chooses the best of six values of z by the resulting denominator.

On the 140 whole or split comparisons take x=v=V_i, e=0 on live sources. The offers have degree at most eight. Use the signed grid moments from reduction.md, the earlier density and first-passing factor, and pay any accidental-zero convention as an exception. On the other 58 comparisons use for x the normalized quadratic surrogate from general/README.md,

    x = h Σ b(X_j)/(1000u),       e = h k Σ J(X_j)²/(1000u),

with the band-specific k and the eight standardized energy deviations X_j of pricing.md. Include also h |a(−4816/400)|/(1000u) for each zero convention on a plane, bounded by the same six-digit indicators as second.md. Thus v≤x+e including those corrections. The degree-three polynomials on x give degree at most twelve in the energies after squaring. Apply exactly the same full and restricted Fourier comparison rules. In particular the six-digit indicators have zero restricted mass. On the 22 new slots take the least of the available grid bounds with both fees included, then maximize over allowed placements and selected counts. On the 36 windows choose by grid expectation only, before observing the output. Use the maximum of one and the following three ratios to scale the former 140 ppb charge.

* Full unweighted mass over 2^75.
* Two-sign restricted mass over 48.
* Weighted full mass including the ten-row factor and early factor over 30537415881180805870269.

These are the norm ceilings from interiors/price.md and pricing.md. Dividing the nonnegative tests by this common maximum gives the previous comparison conditions. The bound is on successful branches, with the original omitted exceptional sets charged by their probabilities. For the indicated nonnegative sum multiplied by a common deterministic constant at least one, the same scaled fee covers both the Fourier costs times that multiplier and the omitted mass once. This uses the original decomposition into fees and omitted masses. It does not assert an uncapped estimate of arbitrary size on a failed comparison.

Write A(s) for the sum of the three grid and applicable Fourier columns and error in covered_tail.log, using the exact internal values before rounding. The error column also covers the 2^(−76) earlier rank allowance and 2^(−190) for any accidental-zero convention on the known groups. On the good part we have bounded the integral of (X₀−s)₊. On the complement the omitted mass is included in A(s). Consequently, if 0<z−s−64h≤1,

    Pr[R2 and X≥z] ≤ A(s)/(z−s−64h).

This is the first table and uses no hypothesis on r. In the remaining formulas use E(s)=A(s)+64h.

## Transfer to the original response without a new experiment

Put K=γ S/g, d′=1.000421 and

    Y = (E_raw[P | reached prefix] − β₀V)₊ / S.

Thus 0≤Y≤1 and the original D is K·m(x_D)·Y. Define two initial, one-proposal-per-level statistics, both with all actual stop indicators and tape reuse.

    R   = E_initial [ ((P−β₀V)/S)₊ ],
    R_b = E_initial [ 1_{r>b} ((P−β₀V)/S)₊ ].

The indicator in R_b is evaluated before the raw L2 proposal. No independence of its event and the raw price is used. Conditional Jensen and the established first-success comparison through L1 give ∫Y≤d′R and ∫1_{r>b}Y≤d′R_b.

For b≥0, t=s+b≤.8 and c=1/(1−t) we have

    ∫D          ≤ K d′ [c R + (5−c) R_b] + 5Kc E(s),
    ∫min(1,D)   ≤ K d′ [c R + (5−c) R_b] +   c E(s).

Indeed, when r≤b set a=c(X−s)₊. On the reciprocal branch m−c≤m a, since c(1−t)=1 and x_D−t≤X−s. At m=5 this holds by x_D≥.8. When m=0 it holds trivially. Hence mY≤cY+5a. Also min(1,mU)≤cU+a for every U≥0. If mU≤1 multiply m−c≤m a by U. Otherwise cU≥c/m≥1−a. Apply this with U=K Y. On r>b simply use m≤5. These are PooledCost.HingeCharge.excess, raw and clipped.

In the first line an omitted history can cost up to 5K and in the second up to one. The respective hinge multipliers 5Kc and c dominate these costs, so the single combined allowance in E(s) suffices. Both lines are estimates for actual reached integrals under precisely the original law. Only the second uses the unit cap. For joint H3 it suffices since the conditional y of residualrank/response.md is at most one and the aggregate image offer is nonnegative. Thus y≤A+D implies y≤A+min(1,D), even on a failed comparison when the image charge is one. This does not change the definition of D.

## Conditional numerical tests

Using .003867508 + L20 + Δ82 from refined.md, here are sufficient upper bounds on R, in ppb. The middle columns assume upper bounds on the image sum L20+Δ82 and on R_b in the same units. All rows use the original raw statistic R. No bound on R_b or the image sum is inferred from the X tail.

| b | Image sum | R_b | Using original D | Using unit cap for H3 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 17479 | 28939 |
| .05 | 0 | 2500 | 12365 | 21913 |
| .10 | 0 | 2500 | 10604 | 19886 |
| .20 | 0 | 5000 | 10604 | 13354 |
| .10 | 50000 | 2500 | 6602 | 10277 |
| .20 | 50000 | 0 | 6602 | 10330 |

Each entry takes the larger of this test and the original uniform-five multiplier test. The unrounded calculations and all tested threshold choices are in covered_tail.py and covered_tail.log. The two statistics R and R_b still need upper estimates for all admitted requests.
