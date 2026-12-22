# A sharper bound for the original multiplier

Let R be the reached integral of the sum of (h z_i)₊ over the 102 positions left by pricing.md, h = 3/1030124260072. Every line in this table bounds the integral of m(x_D) by the indicated intercept plus t R. One may also use the constant five.

| t | Intercept | a | b | c |
|---:|---:|---:|---:|---:|
| 5 | 1.156585386 | 1/14 | 3 | 15 |
| 5.25 | 1.098523526 | 1/25 | 11/5 | 103/10 |
| 5.5 | 1.065828433 | 3/250 | 31/20 | 19/2 |
| 6 | 1.045256744 | 0 | 1 | 8 |
| 7 | 1.031896821 | 0 | 1 | 45/8 |
| 9 | 1.028387970 | 0 | 1 | 5 |

These bounds use the 198 earlier and new covered images. They concern the same ideal experiment, assignments, structural zeros and original centered multiplier as pricing.md. Each inequality holds for every fixed admitted request. R itself is unknown.

## A pointwise shift

Write x_D = x + r. With a,b,c in this table, PooledCost.ShiftedReserve.quadratic proves

    m(x+r) ≤ 1+a+b x+c x² + t r₊.

The checks are a ≥ 0, b ≥ 1, c ≥ 5, t ≥ 0 and

    (b−1)² ≤ 4(c−1)a,     (b−t)² ≤ 4c(a+4t/5−4).

The left inequality covers the reciprocal for negative x. For positive x up to .8 use 1+x+5x². The second inequality pays for reaching the multiplier five at .8, and the line between the endpoints covers the whole intervening reciprocal. The zero branch is allowed throughout.

For the variable x sum the actual centered normalized prices X_i = h z_i on the 198 covered images, keeping the original whole and split groups. Give a split half half the centered price on twice its energy. Put its optional rounding allowance into r. On structural zeros use zero. On active sources use the unaltered centered price at each energy, placing in r the possible corrections from replacing an accidental zero plane by zero deviation. This definition of x need only apply on the same good events as the earlier comparisons. On the exceptional set use m ≤ 5.

For each group, half-group or single covered residual introduce a positive number s_i as below with Σs_i ≤ S₀ = 3/40. Use an extra zero summand of the remaining weight if necessary. Put λ = b/(2c S₀). By PooledCost.ShiftedReserve.average,

    1+a+b x+c x² ≤ 1+a−b²/(4c) + Σ_i (c S₀/s_i) (X_i+λ s_i)².

The intercept is nonnegative. This construction allows every summand to be compared separately and preserves the linear term before averaging. All shifts in the table are at most two.

## Pricing the shifted squares

Choose s_i at least the root mean square of X_i on its own independent reference digit grid. Its grid first moment is nonpositive from the upward-rounded center. Thus the square contributes at most c S₀ s_i (1+λ²), including the option of a structural zero. Put d = 1.003291 and ρ₀ = q/(q−99·1280) for the common early and reference density upper bounds. Exact checks in shifted.py give the following upper bounds for the sums of s_i.

* The 132 whole and eight split images contribute at most .039509303. Use the square roots of the group moments in multiplier.py, with the factor h, and half the corresponding amount for each doubled half. These sums are dominated by twice the reported positive bound including its density. The original uniform comparisons of halfrows/halves.md apply. All potential accidental zero planes or zero halves here have reached probability at most 140·8·2 d ρ₀ 16^(−64) in total on their local good sets. This uses a zero digit in every word of at least one whole half. Pay five times that probability separately.
* The 36 newly covered window positions of interiors/price.md contribute at most .020636530. Use s_i = .135 w_i on each original slot of weight w_i. The sum of these weights is the known weight from pooledcost/narrow/multiplier.md less the share of the earlier 140, giving 7046323044/46095619198.
* The 22 images of rows.md contribute at most .014734000. Take respectively (981,509,491,475) millionths by band, maximizing over the physical row choices before summation. These choices depend only on the root.

The total is below S₀. The 36 weights are fixed by slot despite uncertainty about physical placement. Padding can use the same upper image count and deterministic weights, so it requires no selection based on prices. The sum of the reference terms after density is bounded by d ρ₀ c S₀² (1+λ²).

For either set of residuals write X = h Σ a_i(X_j)/1000 as in pricing.md. An accidental zero plane can change the normalized contribution by at most h |a_i(−4816/400)|/1000. Use a separate nonnegative test for each such plane, paying t times that bound on a zero digit at the first six words. On the nonzero-source local exposure add these charges to the nonnegative shifted square. A true structural zero needs no correction. Only the six-word test enters the zero fee, so a one-component character contributes no mass there. The eight possible rounding allowances per earlier split row together contribute at most 9·64 h.

For the 22 positions apply the two character bounds of rows.md to the shifted square. With N and R denoting the full and one-sign mass rules of pricing.md, use

    N ≤ c S₀ (N(X)+2s_i)²/s_i,
    R ≤ c S₀ (4 R(X)+R(X²)/s_i).

After adding the six-word costs as in pricing.md, the extra amount rounds up to 2716 ppb in the multiplier integral.

For the 36 positions use the comparison families of interiors/price.md on the same local tests. Divide the combined square and zero fee by w_i to obtain the unweighted test. It reads at most eight words per monomial by expansion, including the separate six-word indicators. The input is nonnegative everywhere. The constant term is therefore eligible for the existing density comparison. Its weighted total full Fourier mass with ten physical choices and d is below 2^73. The earlier selected mass ceiling used in faces/price.py is strictly larger, with ceiling 30537415881180805870270 in faces/price.log. For both one-component signs together the unweighted mass is below .302601 for every placement, less than the allowance 48 in deficient/factor.md. In particular the two restricted-mass comparisons in interiors/price.md apply. These are the same per-character bounds, orientation sums and exception sets as before. No claim on longer projections is needed. The 140 ppb allowance from pooledcost/narrow/multiplier.md includes all of those comparison errors and earlier exceptions. Use five times that allowance to permit m = 5 on any of the exceptional sets. The shifted price is used only on successful comparison branches. The extra grid contribution of the zero tests is at most 131 ppb.

Summing and rounding upward, the excess beyond the reference plus the constant intercept is at most 3548 ppb. The first table uses the unrounded arithmetic from shifted.log. Applying the squared-energy alternative of pricing.md at its hypothetical value Q_J ≤ 500000 gives ∫m ≤ 3.248926653. For the earlier slope-six pooled price this would give ∫D ≤ 7.835304915. These last numbers are conditional. PooledCost.ShiftedPooled.priced checks the integration for any compatible affine upper price and multiplier integral, retaining the multiplier ceiling on the error term alone.
