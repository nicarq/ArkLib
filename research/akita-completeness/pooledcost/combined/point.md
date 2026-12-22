# Removing the opening point from a sufficient moment

Use the [same retained prefixes](columns.md) with $C^*<.250$. Hold the entire L2 mask tuple fixed. Let $p=\mathbb E_{\rm point} q^{4096}$, with q zero on a failed proposal, and let $W=q^{4096}$ without restriction to the successful tests. Write $\delta=1/65536$ and $r=.997296$. Suppose $p>\delta$. Then there is a passing point, the three response pairs are fixed across all passes, and $\mathbb E Wq\ge rp$.

## A guide for all 240 opening columns

Use classes 0, 1 and 4. Class 0 has base $b=43344$ and the other two have $b=38752$. For l remaining images in a column of multiplicity m and covered energy x, put
$$
 k=\left\lceil\frac{Z'_j+x-4816(m-l)}{50}\right\rceil.
$$
Keep negative k. On a pass $b+50k\ge0$, and the enlarged column energy is at most $b+50k+O_j$. The threshold is $t_k=50k-49+4816m-600$. This gives $Z'_j\ge t_k+600-4816l-x$ without clipping.

Let $Y_i$ be the [finite sampling prices](../population/prices.md) in price units. Starting with $G_0=Y_0,G_1=Y_1$, set $G_i=\max(Y_i,2G_{i-1}-G_{i-2})$ through 2450. Extend one step at the last slope. For $0\le E\le122500$ let $X(E)$ be $L=16384$ times the piecewise linear interpolation at $(E+49)/50$. This is increasing and convex. On integer E it dominates $L Y_{\lceil E/50\rceil}$, even though Y can decrease. On the full domain $0\le X\le225 L$.

If $b+50k+14336>122500$, use $k_{\min}=\lceil-b/50\rceil$ for that column in the eight-column guide, adding 512 for the actual column. The nonnegative surrogate keeps all eight factors of the comparison. The guide at $k_{\min}$ costs at most one before the common logarithm charge below. Use price 513 plus that charge on the entire upper range with the threshold of its first k.

## How the logarithm enters

Use [the four-word hinge comparison](../balanced/opening.md#obtaining-the-point-prices) with its same fixed-word and frequency hypotheses. Put $Q=2^{32}-99$, $\rho=(2^{32}/Q)^4$, $\epsilon=9/(2Q^2)$. On the comparison grid use $U=56\sum_{i=1}^4 D_i^2$ for independent uniform digits from $-8$ through 7. In each eight-column block choose the same integer N from the [rate table](rates.txt), with $N=\lceil100L/a\rceil$ for the first or second integer rate a. Set $\beta=1+1/N$. For $z=\lceil X(b+50k+U)\rceil$ choose an integer c with
$$
 \rho(\mathbb E\beta^{z-c})^8\le1 .
$$
[The checker](prior.py) subtracts the largest tick first, then uses the upward-rounded [signed powers](../balanced/opening.py) on the $2^{-70}$ grid. It verifies the moment by integer multiplication. It checks $\epsilon(8\cdot225L+N)\le8\delta$ at each rate.

With $v=\lceil (N+1)\log(1/p)/8\rceil$ the corresponding inequality for $c+v$ has right side p, since $\log(1+1/N)\ge1/(N+1)$. On a block write $C=\sum_j(c_j+v)$ and $X_*=\sum_j X(b+50k_j+O_j)$. The hinge comparison gives
$$
 \mathbb E_{\rm point}(X_*-C+N)_+
 \le \rho\mathbb E_{\rm grid}(N+\sum_j(z_j-c_j-v))_++8\delta
 \le Np+8p.
$$
The second step uses $(N+t)_+\le N\beta^t$ for integer t and the eight independent grid draws. For the actual point, $0\le W\le1$ now gives $\mathbb E(WX_*)\le p(C+8)$. Thus charge each column
$$
 y_k + \frac{N+1}{8L}\log(1/p),\qquad y_k=(c+2)/L,
$$
with the 513 convention above. These are payments for the block sum. Independence is needed only on the comparison grid.

## Seven intervals

For classes 2 and 3 retain the actual population prices and thresholds, with no opening charge. For each row of the [table](rates.txt) use d, s, the slope numerator and scale numerator in the final four fields. Apply the [same minimization and placement bound](columns.md#accounting-for-the-layout) to $y_k$ and $Z'_j$ with that slope a and scale t. Denote the resulting intercept by B and let
$$
 \gamma=\frac{80(N_0+1)+160(N_1+1)}{512\cdot8L},\qquad
 D_0=r-B-.250a .
$$
Summing the point payments and dividing by the same p gives
$$
 (tT_{d,s}(Z'))^d\ge D_0+\gamma\log p .
$$
On an interval $[l,u]$ the checker verifies at **both** endpoints z that
$$
 D_0+\gamma\log z\ge z (t r_{d,s})^d .
$$
An upper bound w on $\log(1/z)$ is checked by $z\sum_{i=0}^{80}w^i/i!\ge1$ with $w\ge0$. For each pair $(d,s)$ take the smallest certified integer radius over all endpoints and intervals. Concavity gives the inequality throughout. [RetryIntervals.endpoints](../pool/modules/RetryIntervals.lean) proves this implication using the tangent inequality for log. Consequently $p\le(T_{d,s}(Z')/r_{d,s})^d$ whenever $p>\delta$. This uses the total point mean, so no mixing of unrelated point weights is needed.

## Integrating

The [post-point proof](columns.md) also gives $p\le\delta+D$ by paying one on a passing point outside the union. Since the moments are nonnegative we obtain $p\le\delta+M$ with M as in [the result](README.md). See [RetryIntervals.combine](../pool/modules/RetryIntervals.lean). On each retained prefix apply the L2 comparison $200/199$. Pay $\delta$ on the selected prefix measure, of mass at most one. For M drop the retained restriction and use the earlier [density bound](../guards.md) of 1.000421 on the nonnegative continuation, giving the factor $1000421/995000$. Add the two selected losses once. All quantities on the raw side depend only on the setup, selected values and fresh proposals. Earlier rejected tapes and the selected nonce index are absent.
