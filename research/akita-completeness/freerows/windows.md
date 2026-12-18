# Paying for a lost late row

## Projecting 23 coordinates at a time

Keep the [existing comparison for the first 296 images](../partialrank/products.md#the-first-296-comparisons). For each of the final four use the [three B1 reductions and the binary list](../partialrank/products.md#four-final-outputs). The [correction tests](rank.md#four-correction-regions) can leave eight unpaid big rows with CRT repair. With $P_*=7415$ the old half-output count would exceed one.

Take a set of $n$ logical output coordinates inside one half of length 64. A nonzero dual supported there has both small CRT components active by [halfDual](../partialrank/PartialRank.lean). The same inversion and scalar bit pivots work as for a half. Only the number of possible duals changes, to at most $q^n$. The correction and earlier measurements are unchanged. With $N$ such sets over all four outputs, the probability of any failed projection is at most
$$
 N\,2^{7415+8\cdot2048}/q^{768-n}.
$$
We use $n=23,N=384$. This costs less than $2^{-32}$. Substituting 24 at the same count would exceed the existing $2^{-30}$ allowance. Together with the other [rank and support exceptions](bounds.py) the restored cost is below $2^{-32}$ after multiplying by 1.009. The block of four outputs is never assumed jointly uniform.

## Preserving the energy exactly

Before [packing](../law/prefix.hpp#L32), each half has 16 light coordinates of weight one and 48 heavy coordinates of weight two. For each half list the two kinds separately in order. For $k=0,\ldots,47$ select three consecutive light coordinates starting at $k$ modulo 16, and twenty consecutive heavy coordinates starting at $k$ modulo 48. This makes 96 windows per output. If $a,b$ are the respective sums of squares of logical digits in this window, set
$$
 X=\frac{32}{3}a+\frac{192}{20}b .
$$
Each light coordinate occurs nine times and each heavy coordinate twenty times. Thus the mean of $X$ over all 96 windows equals the true packed energy. The [identity and bound](FreeRows.lean) give $0\le X\le14336$. This holds pointwise even for overlapping windows.

Let $T$ be the existing integer tariff. At $x=t+r$ with integer $t$ and $0\le r<1$ use the ceiling of $(1-r)T(t)+rT(t+1)$, taking $T(t)$ at an integer. The [scalar calculation](../slices/prices_full.py#L69) uses the convex lower hull of the integer tariff values. Its value at $x$ is at most the interpolated price by convexity. Jensen over the windows gives a valid payment for the original energy. See [interpolation and windowAverage](FreeRows.lean). Averaging prices does not require any new transmitted values.

## Probability calculation

Use one projection at a time on its own fiber. The remaining random words at that projection are uniform. On the eight-plane digit grid the distribution of $15X/16=10a+9b$ is the coefficient sequence of
$$
\left(\sum_{v=-8}^{7} z^{10v^2}\right)^3
\left(\sum_{v=-8}^{7} z^{9v^2}\right)^{20}
$$
divided by $2^{92}$. Keep the full range for the 32 changed cells. The other 2,368 retain the earlier cutoff. [Two calculations](controls.log) compute the sum of squares for each kind separately and by direct convolution of all 23 factors. They agree on the rounded mean 394,888,703, the seven centered row moment bounds and the fourth raw tariff moment.

For each output take the same window across its eight planes. Use [convexity of the reciprocal polynomial and the sixth power](../rotloss/prices.md#bounding-the-dependent-product) to average over windows of that output, then apply the single-window grid comparison to each nonnegative polynomial. Keep the signed first moment in the reciprocal polynomial. Apply the fourth-norm triangle inequality to the tariff average. This is [the half-output calculation](../partialrank/README.md#pricing-two-halves) with 96 terms. Dependencies among windows, outputs, and the response moments are retained.

[Exact rational arithmetic](pricesliced.py) gives baseline 513,804,708,048, reciprocal fourth norm at most 1.068475285, and fourth norm of the tariff sum in each changed column at most 2,269,066,951. The [same response moment bounds](words.md#order-of-comparison) give these terms in parts per trillion.

| Variable contribution | Reciprocal tail | Reserves | Total before rounding to ppm |
|---:|---:|---:|---:|
| 9,534,965,383 | 344,786,509 | 445,612 | 9,880,197,503 |

Each displayed value is rounded up separately. The total uses the underlying rationals. The joint L3 ceiling is **9,881 ppm**. The [coarser integer calculation](controls.py) gives 9,932 ppm.

The [comparison](pricesliced.log) keeps the same experiment. Proportional samples of 16 and 20 coordinates give 10,474 and 10,102 ppm. Three light and nineteen heavy give 9,922 ppm. Three light and twenty heavy give the best certified value among the tested feasible windows. Full halves give 9,404 ppm with the tighter arithmetic, but their rank count needs scalar repair or all 43 late directions. We retain the earlier conservative 9,410 ppm for those cases.
