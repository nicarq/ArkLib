# Retaining cancellation inside each packed pair

On the same event as [the prefix estimate](prefixprice.md), apply [pairprice.txt](pairprice.txt) to the same packed energy, with the same rounding and cap. The three-image option of [spectrum3](spectrum3.md) applies because the high-frequency event and its bound are unchanged. The checker also covers the fallback to fewer than three images with the padding and .00005 allowance of [scorewide](../universal/scorewide.md). This is a column estimate. The seven image charges and response averages must be recalculated before transferring it to the earlier experiment.

| Energy | Three slopes | With pair cancellation |
|---:|---:|---:|
| 45,000 | .112227248 | .103895560 |
| 51,500 | .455300381 | .426482322 |
| 55,000 | .866027864 | .816628041 |
| 60,000 | 1.920458043 | 1.824431151 |

The largest cap tabulated at price ≤.975 is 56,000. Run [pairprice.py](pairprice.py) with assertions on to verify every table entry. It uses [colexpair.py](colexpair.py) at the frequencies where the three-slope comparison was applied. All other steps are unchanged.

## Optional pairs in one cylinder

Use [Stock.pack](../StockSource.lean). A magnitude a>8 always belongs to a unique pair with a second magnitude b of the same parity and b≤16−a. The sign of the physical coefficient is immaterial to its signed transform z. Let yₐ=1+vₐ be as in the prefix estimate. For each such a choose 0≤εₐ≤vₐ/10 satisfying, for every possible b,

    εₐ (1+30 y_b/95) ≤ yₐ+y_b − max(2, |zₐ+z_b|).

This is possible since the right side is nonnegative. The script uses a rectangular upper bound on the modulus, with a zero saving if rounding obscures the inequality. Set εₐ=0 for a≤8.

For a cylinder choosing k among n optional sites, require k≤1 or 30(n−k)≥95(k−1). When both sites of a pair are optional, select both or neither as usual and combine the two ways to select exactly one **before** taking absolute values. The resulting polynomial is majorized coefficientwise by

    1 + βu + γu²,    β=max(2,|zₐ+z_b|),   γ=yₐ y_b.

To bound the coefficient of degree k we may replace this pair by (1+(yₐ−εₐ)u)(1+y_b u). In fact if A_j are the coefficients for the n−2 remaining sites, the gain is

    (yₐ+y_b−β−εₐ) A_{k−1} − εₐ y_b A_{k−2} ≥ 0

with negative indices zero. For k≥2 use (k−1)A_{k−1}≥(n−k)A_{k−2}. For any product H on l sites of the single and pair factors in use, (1+u)H′−lH has nonnegative coefficients. On a pair this is β≥2 and 2γ≥β, true since yₐ,y_b≥1. On a singleton it holds because its weight is at least one. The product rule then proves the assertion, and taking the coefficient of degree k−2 gives the stated inequality. The argument applies in any order of replacements. [PrefixRatio.pair_saving](../PrefixRatio.lean) checks the final coefficient comparison given 95 A_{k−2} ≤ 30 A_{k−1}, A_{k−1}≥0 and the saving condition. The polynomial recursion and numerical certificate are separate. Forced sites outside the optional polynomial still cost at most their own y.

## Accounting for the last seven positions

For one rotation call a pair eligible when both positions are below 121. In the three-slope polynomial use y′=y−ε at the larger member of every eligible pair, and y′=y elsewhere. All cylinders with n≥121 allow every such change. On a smaller cylinder meeting the above condition at most m=min(31,121−n) changes on a support can be unavailable. Each unavailable pair uses a distinct site in [n,121). Otherwise use m=31. Since y′≥1, the extra multiplier needed for that cylinder is at most (1+max ε)^m.

To bound its extra contribution relative to the three-slope denominator, the n optional sites all have slope r. Put U=Σ(y′−1) there. The mean product of k distinct factors is at most (1+U/n)^k. This follows by equalizing any two factors of fixed sum, which increases their product and leaves the sum of singleton terms unchanged. Alternatively expand in nonnegative increments and use that the inclusion probability for l specified sites is at most (k/n)^l. Either way exp(kU/n) is an upper bound. The optional denominator has log at least rU/(1+rB). Dropping all other denominator factors, the cylinder costs at most

    (1+B)^(31−k) exp(max(0, (k−nr/(1+rB))B)).

Multiply this by the cylinder mass and ((1+max ε)^m−1). Add the sum of these penalties to K₁ from the prefix comparison, then take the twelfth power. The estimate is uniform in the rotation.

## Averaging the savings

For each magnitude let L be the original log bound at slope r and N the corresponding bound with v replaced by v−ε. Use H,d of the prefix estimate. Let T be the sum of N over the twelve rows, Y the sum of L−N on excluded pairs and X the sum of δL over all sites. Every site with positive δ is excluded from pair savings, so the exponential factor is bounded by exp(T+Y−X). Over all rotations

    0≤Y≤84 max(L−N),     E Y≤(14/128) Σ(L−N),
    0≤X≤12dH,             E X=(d/128) ΣL.

Indeed an excluded pair uses one of seven positions, and each member visits those positions in seven rotations. By the chords of exp on the indicated intervals, with ρ,μ in the script rounded up and down respectively,

    exp(Y−X) ≤ (1+ρY)(1−μX) ≤ 1+ρY−μX.

Take γ no larger than (μdL−14ρ(L−N))/(128N) at each N>0. The script checks that zero N implies zero L. The averaged exponential is then bounded by exp(T)(1−γT). The same derivative and convexity check as in the prefix proof works even for negative γ. Use N in the amplitude interpolation and the original H in the domain check. Taking the minimum with the earlier conditional bound at each energy is valid on this same spectral event.
