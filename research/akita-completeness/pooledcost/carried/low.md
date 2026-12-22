# Opposite positions in a low response

Take the [F0 side chosen before setup](../coupled/side/digits.md#which-side-to-choose) of an actual physical column. At a fixed prefix w is the weight sequence $w_i=2-1_{4\mid i}$ and H counts odd entries among the 128 packed inputs on the chosen block. Put $d(x)=((x+8)\bmod16)-8$. On one raw L2 proposal extend the low response through stops. For its scalar z at i, consider
$$
  B=\sum_{i=0}^{127}w_i d(z_i)^2,\qquad
  C_t=\mathbb E_m(B-224t)_+.
$$
The mean here is over the common masks at fixed prefix. We bound $C_t$ first. A separate calculation below bounds the distribution of H on the earlier proposal law.

## A two-position inequality

Sample i with probability $w_i/224$, using negacyclic extension. The weights are invariant under adding 64 and the square of the low digit is even. Thus $C_t/224$ is bounded by the joint mean over i and masks of
$$
 G_t(x,y)=((x^2+y^2)/2-t)_+,\quad
 x=|d(z_i)|,\quad y=|d(z_{i+64})|.
$$
The [one-position bound](../coupled/side/conditional.md#count-all-odd-packed-inputs-before-the-l2-support) gives upper bounds on the same joint mean of
$L_j=((x^2-j^2)_++(y^2-j^2)_+)/2$ for $0\le j<8$.

For $0\le k\le h\le8$ other than $(0,0)$ put
$$
 T_{hk}(x,y)=(c(hx)c(ky)+c(kx)c(hy))/2,\qquad c(u)=\cos(\pi u/8).
$$
We need an upper bound on a signed sum of their means. In the product-to-sum expansion every angle uses two positions in the **same** proposal. For one angle $h z_i+k z_{i+64}$, take absolute values after averaging the chosen mask. Conditional on inputs the other masks are independent of this one and their characteristic functions have modulus at most one. The relevant list for the chosen mask at shift s is
$$
  v_{i-s}=c(h a_{i-s}+k a_{i+64-s}),
$$
where a is the packed input, negacyclic of length 128. The cosine list is periodic of length 128. The [two-product colex comparison](../dependent/powers.md#two-products-for-the-actual-mask) applies to this list and its negative. Its proof uses only entries in $[-1,1]$.

## Averaging the nonuniform shifts

Write $F_r(x)=(1+r+(1-r)x)/2$. The colex bound uses two lists of rates $r_s$, with $r_s=r$ for $0\le s<121$. Add $r_{127}=1$. For either list and either orientation fix the resulting v. Put
$$
 z_i=\frac{r(1-v_i)}{2F_r(v_i)}\in[0,1],\qquad
 d_s=(r_s-r)/r,\qquad R=\prod_s(1+d_s).
$$
The shift product divided by $\prod_i F_r(v_i)$ is $\prod_s(1+d_s z_{i-s})$. Every nonempty monomial in the z's is bounded by any one of its factors. The mean of any such factor under the actual weights is at most $\sum_i z_i/112$. Hence
$$
 \mathbb E_i\prod_s(1+d_s z_{i-s})
 \le 1+\frac{R-1}{112}\sum_i z_i
 \le\prod_i\left(1+\frac{R-1}{112}z_i\right).
$$
[OrbitCorrections.rotate](../pool/modules/OrbitCorrections.lean) checks this calculation for nonnegative normalized weights, bounded factors and the stated mean inequality. Multiplying back gives a uniform rate $r'=r(1+(R-1)/112)$ rounded up to .557 for list A and .806 for list B. The [rate check](opposite.py) includes position 127. We have averaged products over the actual placements without shifting the support law.

## A common profile for all frequencies

One opposite pair of inputs $(a,b)$ contributes
$$
 F_{r'}(\sigma c(ha+kb)) F_{r'}(\sigma c(hb-ka))
$$
to the uniform product, with $\sigma$ either sign. This is invariant under $(a,b)\mapsto(b,-a)$. Put a representative with $0\le a\le8$ and $|b|\le a$ first by a signed turn. The code checks coverage of all 256 ordered pairs modulo 16.

Write n for the vector counting these 64 input pairs. For each label $(h,k)$ let $U_{hk}(n)$ be the sum of the uniform products just obtained, over both orientations, weights 1 and .0019 on the two lists, averaged over the two choices of sign on k. This covers the four angles of $T_{hk}$ since the weighted mean is invariant under $i\mapsto i+64$. Each $U_{hk}$ is a sum of exponentials of linear forms in n. For real coefficients $\lambda$ we have
$$
 \sum_{h,k}\lambda_{hk}\mathbb E T_{hk}
 \le \max_n\sum_{h,k}|\lambda_{hk}|U_{hk}(n).
$$
The maximum is outside the sum. Relax n to nonnegative reals with sum 64 and odd count in the current H interval. Its extreme points have one nonzero count or two counts of distinct parity totals at one of the interval endpoints. Indeed three positive coordinates have a direction preserving both sums, as do two of the same parity total. With two different parity totals and slack at both endpoints one can vary their ratio. By convexity it suffices to check the vertices. At fractional vertices the two adjacent integer profiles bound the interpolation even if one is outside the interval.

For each H interval use [the stored integer coefficients](angles.txt), in units of $10^{-7}$. The order is the interval start, t, eight nonnegative prices $\mu_j$, and 44 signed prices $\lambda_{hk}$ in increasing order of h then k. On the 45 unordered pairs of absolute output digits find the maximum of
$$
 G_t-\sum_j\mu_j L_j-\sum_{hk}\lambda_{hk} T_{hk}.
$$
Add back the scalar bounds times the nonnegative coefficients and the preceding profile maximum. Multiplying by 224 gives a conditional hinge price. [opposite.py](opposite.py) uses the [angle enclosures](../coupled/middle/angles.py) to compute each intercept with directed error, then rounds the positive factors and their products upward on a $10^{-12}$ grid. No optimum is assumed. For H from 64 through 71 the upper price at $t=49$ falls from 339.491351 to **145.576868**. [The output](opposite.log) uses millionths. Retain every earlier scalar knot as an option in [the envelope](sweep.py).

## Earlier masks on several bit chunks

Use [the span count](../coupled/side/conditional.md#moment-bounds-keeping-the-actual-span-of-each-parity-label) to bound the first twelve moments of $(64-H)/64$ before earlier selection. For a nonconstant binary label on the logical digits, let $u,v$ be the least and greatest occupied taps among the eight times in a lane, taking the extrema over all lanes. We change only the bound on the absolute mean of this label. Other row masks can be dropped in modulus at fixed setup. Row 109 contains the F0 bit chunks. Each active chunk has its own [uniform comparison](../coupled/side/digits.md#why-one-b0-output-is-available), with density $\rho=(2^{32}/q)^{256}$ over 256 fair bits and exceptional mass at most $2^{-44000}$. No joint comparison of chunks is needed.

Within an active chunk each phase at start g reads times $g+u$ through $g+v$. Consecutive starts from $-u$ through $15-v$ give $16+u-v$ independent fair phase bits on the comparison grid. The first nonzero tap in one lane gives triangular pivots. If the next chunk is zero use 16 consecutive starts beginning at $-u$, using the same pivots. If the preceding chunk is zero use 16 beginning at $-v$ with the last tap as pivot. These are cyclic shifts since the negacyclic signs disappear in parity.

In a colex layer with k draws in the first n positions, the sign sum in absolute value at total phase weight w there is
$$
 \left|\sum_j(-1)^j\binom wj\binom{n-w}{k-j}\right|.
$$
The forced signs have modulus one. [chunks.py](chunks.py) bounds this by a decreasing convex sequence $A(\min(w,n-w))$ using the backward maximum and the second-difference test. Choose disjoint shift sets as described below. Let $d_j$ be the number from chunk j still present in the first n positions, $D=\sum d_j$ and x the number of ones on these positions. Then $x\le w\le n-D+x$. An upper bound on the layer sum is $A(\min(x,D-x))$, convex in x.

* In columns away from the edge with only one active slice, both neighbors are zero. Use whichever length-16 set retains more positions. At most $16+v-u\le23$ shifts anywhere can have a nonzero phase, so for $n>46$ use $A(x)$ directly.
* With two to seven active slices away from the edge, at least two different active chunks border a zero chunk. Use one length-16 set from each. The placement check enumerates the 246 possible masks of active slices, checks disjointness and takes the maximum over the offsets and permitted rotations. Use the larger bound from this and the one-slice case, with the earlier bound also available.
* With all eight active, use a common slot c from 153 through 184. Its first six chunks, corresponding to slices 2 through 7, are all active even at the edge. Use the $16+u-v$ shifts in each. The remaining case of fewer than eight active slices on the edge keeps the earlier estimate.

For each chunk j the count on its chosen positions has the binomial $(d_j,1/2)$ grid law. To upper bound the mean of a nonnegative convex function of the sum, use these binomial quantiles on **one common unit interval**, multiply the resulting value by $\rho$ and add the exceptional mass times the layer size. To see this, decompose the convex sequence into its minimum and a nonnegative combination of left and right hinges about knots on the respective sides of a minimizer. For each right hinge split its threshold into thresholds for the individual quantiles at their common crossing. Use values between left and right limits summing to the specified threshold. The sum of the individual right hinges now equals the right hinge of their sum on the comparison interval and bounds it for any other arrangement. The proof for left hinges is identical with inequalities reversed. Each individual hinge can use its own good projection after discarding other restrictions by positivity. The minimum is nonnegative and the discarded union is paid once. The hinge argument also follows from [AlignedEnergy.hinge](../pool/modules/AlignedEnergy.lean) with aligned initial integrals.

Use the common denominator $2^{\max d_j}$ for these binomial lists. Sum over layers, divide by $2^{98}$ and apply the span weights. [The twelve moment checks](chunks.log) use exact rational arithmetic. In class 1 the twelfth-moment ceiling falls from 0.1208 rounded to four decimals to **0.004208810** rounded upward. This changes the price integrated in [the layout calculation](pricing.md#affine-costs-before-averaging) without imposing a parity test on reached prefixes.
