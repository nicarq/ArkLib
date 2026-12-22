# Improving only the upper comparisons

Using the original reached law of rows.md and the same 22 additional images, we obtain

    Pr[H3] ≤ .003867508 + L20 + Δ82 + ∫D.

The **132492 ppb** left for the last three terms is a sufficient cutoff. All three retain their original definitions including the centered sum, early selection and the positive part outside the raw mean. The difference from cubic.md comes entirely from upper comparisons on known or successful branches. The positive excesses of the 22 covered slots were already zero by selection.md. Misses on the twenty end slots retain their original charges and all old exceptions remain paid. The reserve inequalities of reduction.md are used unchanged.

## The 140 whole or split comparisons

Take the normalized centered quantity v for a known comparison as in reduction.md. Use the new upper offer

    B(v) = p + c g(v) + (3/10) Q(v)²,
    g(v) = Σ_{j=1}^{13} v^j + 2v^14,
    Q(v) = −.000381 − .00116v + .0646v² + .081v³ − 1.219v⁴ − .664v⁵ + 4.649v⁶.

These decimal coefficients are exact. Through 1/2 we have (1−v)g(v)−v = v^14(1−2v) ≥ 0, giving the reciprocal inequality. For −1≤v≤1/2 it implies B≥0 since p≥c/2. At v≤−1 group each odd power with its succeeding even power and retain the extra v^14 to give g≥0.

On [1/2,4/5] we must cover the deficit c v^14(2v−1)/(1−v). It is at most .031·(4/5)^4 v^10(2v−1). The difference of (3/10)Q² and this upper bound has **strictly positive coefficients** in powers of v−1/2, checked by exact binomial expansion in refined.py. This establishes the reciprocal comparison up to 4/5. Here B is nonnegative, the rising line follows by GridSupport.low_rising, and the upper line is negative.

For v≥4/5 subtract either required line of reduction.md from B. All coefficients from degree two onward in powers of v−4/5 are positive. The difference is convex there. At each point j/1000, 800≤j≤899, its tangent is positive at both ends of the next interval of length 1/1000. Its coefficients in powers of v−9/10 are all positive. Thus both lines are covered on this ray. Since the rising line starts positive here, B is again nonnegative.

Use this polynomial only on the whole and split comparisons that have the **full** independent grid comparison. Either B or the offer of reduction.md may be chosen by reference expectation on each fixed placement. No realized prices enter the choice. The degree-fourteen grid integral is evaluated by repeated binomial convolution, using the original rounded centers and all group weights. Its value covers the structural-zero offer p. Apply the same whole-group density, early factor and accidental-zero allowance as in reduction.md. The saving here is at least 3484913 trillionths.

## Successful comparisons of the other type

For residuals use e for the *entire* old high term H(v′)+7e′. This stays unchanged. Instead of the cubic of cubic.md take

    g(v) = v + 4v²/3 + u(v−1/4)(v²−a v−b),
    u = 4/[3(1+l)(1+t)²],     a = 2l t + (1+l)t²,     b = l t².

Choose l≤9/8 with v≥−l on the actual band and weight, a≤1/2 and 1/16−a/4−b≥0. The choices t=1/100,3/50 or the earlier l=9/8,t=0 suffice. The minimum v is checked on the full 14337-point energy grid as in cubic.md. The low comparison follows from

    (1−v)g(v)−v = u(v+l)(1/4−v)(v+t)².

Above 1/4 the last quadratic in g is nonnegative by the two inequalities on a,b, so the original offer is covered there. Hence p+c g(v)+e meets all the reserve conditions. This is PooledCost.TiltedResidual.comparison with the old offer supplied by GridExisting.full. The proof is algebraic. This cubic uses only the same twelve-word comparisons as cubic.md.

For each placement keep only combinations obeying the old full Fourier allowance with early factor, and both the absolute and one-sign comparison bounds. Choose by the grid mean plus both Fourier fees of pricing.md. The structural-zero offer remains covered, and a zero plane on a live source is still paid by 7e′. The weighted full norm with earlier factor and ten-way choices on the 36 window positions is at most 30450063925329207206309, below the earlier cap. The one-sign bound is below .058. The supports and the exceptional histories used in the established comparisons do not change. The savings relative to cubic.md in trillionths are at least 643864 for the 36 windows, 443848 for the twenty end successes and 403921 for the new 22. The code retains the earlier worst placement and subset rule in computing the differences. The unrounded sum, together with the improvement on the known groups, exceeds 4976548 trillionths.

Any further comparisons from suffix.md, repair.md or seven.md can keep their own cubic offers and savings. Thus every conditional ppb line there also decreases by at least 4976 by the preceding result. For example the two diagonal cases give .003860466 + L20 + Δ10 + ∫D.

## Consequence for the shifted diagnostic

Use the shifted test of reduction.md with B = .003867508 + L20 + Δ82. Each entry is a sufficient upper bound on R(v) in ppb under the indicated additional assumption on the image sum. None is an estimate of the actual raw tail.

| Image upper bound in ppb | R(0) | R(.00001) | R(.00002) | R(.00003) | R(.00004) |
|---:|---:|---:|---:|---:|---:|
| 0 | 10604 | 8545 | 6486 | 4426 | 2367 |
| 25000 | 8603 | 6536 | 4468 | 2401 | 333 |
| 50000 | 6602 | 4527 | 2451 | 375 | — |
| 75000 | 4601 | 2518 | 434 | — | — |
| 100000 | 2600 | 508 | — | — | — |

The exact arithmetic is in refined.py and refined.log. Only the shifted residual inequality was added to the Lean pool for this refinement. The known-group polynomial certificate, moments and application to the setup law remain outside the Lean kernel.
