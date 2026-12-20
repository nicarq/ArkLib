# Keeping the original response multiplier

The [pooled response D](../residualrank/response.md#the-response-multiplier) uses the centered [group prices](../general/README.md#reducing-the-degree-of-the-test) of the no-merge comparison. Write $x_D=(\alpha/g)\sum_i z_i$ for their normalized sum and $x=\alpha(V-M)/g$. In general $x\le x_D$. A ceiling on x only controls the denominator in the direct estimate for exhaustion.

Use $B_D=\min(4/5,1_{G_*}(x_D)_+)$. In all three branches of D,
$$
  1_{G_*}D\le\frac{1_{G_*}u}{g(1-B_D)}.
$$
At $x_D>4/5$ the reciprocal on the reached good branch is five. For $x_D\le4/5$ it is at least $1/(1-x_D)$. The zero branch needs no further test.

## A price covering every assignment

For band i let $\pi_i(e)$ be the [residual quartic](../collective/mixture.py) before subtracting its grid mean. The [replay](quote.py) checks that $\pi_i(e)\ge p_i(e)$ throughout the integer energy range. For coefficients in ascending powers of $(e-4816)/400$, the leading coefficient is positive and $8a_2 a_4>3a_3^2$. Its second derivative is therefore positive. With $\mu_i$ the rounded whole-cell mean, put
$$
           f_i(e)=\lceil\pi_i(e)\rceil +1-\mu_i .
$$
All three centers (whole price, doubled half price and quartic) are at least $\mu_i$ after rounding, checked from the exact digit counts. The extra unit covers the half rounding.

For a cell outside blocks 0–5, 10 and 11 use $f_i(e)$. This dominates the whole and residual centered prices. In those eight blocks write $A,B$ for the two half energies. Use
$$
                 (f_i(2A)+f_i(2B))/2
$$
for **every** cell, regardless of which row was selected by halves. For a split row this covers the [average of centered half prices](../collective/README.md#charging-the-160-images-together). For any other row use convexity of $\pi_i$ at $A+B$. Thus the same comparison holds for every physical assignment of the 140 designated and 160 residual positions.

The structural zero convention can replace a negative deviation by zero. On our local good sets all comparison sources are nonzero. To cover even the zero-output case, remove prefixes where either half of an output is identically zero. The local laws charge this at most $600(251/250)q^{-64}<2^{-2000}$ by the union bound. No condition excluding individual zero digits is imposed.

## Moments and quantiles

Use the same 39 groups and the same density $201/200$ as for the [direct guard](README.md#image-costs-on-the-prefix). Each full grid cell contributes one summand $f_i(e)$. In the eight split blocks each contributes two independent grid terms $f_i(2A),f_i(2B)$ and the group sum is divided by two. The doubled half has 16 weights two and 48 weights four. Across actual physical groups no independence is used.

Bound the s-norm of $1_{G_*}(x_D)_+$ by $(\alpha/g)$ times the sum of group norms. To count each even moment take absolute single-term moments in the sense $|\mathbb E f_i^k|$ before the binomial expansion, rounding upward. This also includes the centering difference in the first moment. The [main calculation](quote.log) and [separate convolution](control.log) use $s=2,4,\ldots,24$. They give the upper list of $(1-B_D)^{-1}$ on all 481 intervals by the same Markov comparison. Its second-norm input is at most $70691\cdot10^{-6}$, compared with $61648\cdot10^{-6}$ for the guard on x.
