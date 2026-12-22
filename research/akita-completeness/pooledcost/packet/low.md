# Four outputs from one designated low input

Use the designated F0 block of the original files pooledcost/carried/low.md and pooledcost/capped/low.md. This argument holds at a fixed S2, before integrating any bit counts. The low random variable is
$$
 B=\sum_{i<128}w_i d(z_i)^2,\qquad 0\le B\le14336.
$$
Here z includes every block at that physical address. Write a for the 128 signed entries of the one designated input. Let N and J count respectively the odd entries and the entries equal to two modulo four. Existing estimates at the 17 low knots hold on the exact N table or the narrower sector with N exact and $d_0\le J<d_0+8$. The enlargement below retains all those offers. The first table has only 15 original knots at some N.

## Output inequality

Using the actual physical weights of [the middle argument](method.md), Jensen bounds $\mathbb E_m(B-224t)_+/224$ by the weighted average of
$$
 G_t(y)=\tfrac14(\sum_{r=0}^3y_r^2-4t)_+,\qquad
 y_r=|d(z_{i+32r})|.
$$
Negacyclic turns permute these magnitudes. Thus the average over i uses $w_i/224$ on all 128 translations. For sorted $y_0\le y_1\le y_2\le y_3$, use
$$
 H_s(y)=\tfrac14\sum_{r=0}^1 (y_r^2+y_{3-r}^2-2s)_+ .
$$
Pairing largest with smallest minimizes this sum over partitions into pairs. The actual opposite pairing is among them. Hence the earlier low hinge estimates for the two-position statistic apply to $\mathbb E H_s$. This uses the two-position argument before transferring by Jensen to B.

Write $\chi(t)=\cos(\pi t/8)$ and
$$
 F_k(y)=\tfrac1{24}\sum_{\pi\in S_4}\prod_r\chi(k_{\pi(r)}y_r).
$$
For 99 nonzero sorted labels in $\{0,\dots,8\}^4$, with at most two positive coordinates or maximum at most four, the witnesses use
$$
 G_t(y)\le b+\sum_s\mu_s H_s(y)+\sum_k\lambda_k F_k(y),\qquad \mu_s\ge0 .
$$
There are 495 sorted y. At each witness, the exact directed maximum of its residual over these 495 tuples is used as b. The earlier phase arithmetic encloses each cosine within $10^{-14}$. Each product differs by at most $4\cdot10^{-14}$ from the corresponding product of tabulated values. The lower bound on a signed weighted sum uses the appropriate endpoints. No floating-point optimizer is required for verification.

## Conditional phase bounds

For a signed permutation u of k, the product-to-sum formula for $F_k$ uses the characteristic of $u\cdot(z_i,z_{i+32},z_{i+64},z_{i+96})$ with weight $1/384$, counting multiplicities. At a fixed translation take absolute values after averaging masks. All other mask factors have modulus at most one. For the designated block take the sign $\sigma$ of the sum of its 128 cosines, with plus on ties. The oriented colex bound of [the one-position proof](scalar.md) applies since it used only odd support size, cosine factors in $[-1,1]$, and full-block orientation. The single reverse error is at most $10^{-9}$, as checked by the script. For $F_r(x)=(1+r+(1-r)x)/2$, the bound before translation averaging is
$$
 .000606001+.999394\prod_{s<128} F_{r_s}(\sigma v_{i-s}),\qquad
 v_j=\chi\left(\sum_{p=0}^3u_p a_{j+32p}\right),
$$
with $(1000r_s)=(509\text{ repeated }121\text{ times},535,535,620,620,620,800,1000)$. This orientation is fixed under all translations. The cosine list is 128-periodic.

Use PooledCost.OrbitCorrections.rotate from the earlier pool with $r=.509$, $d_s=(r_s-r)/r$, $z_i=r(1-\sigma v_i)/(2 F_r(\sigma v_i))\in[0,1]$, $c=1/112$. Indeed $F_{r_s}(\sigma v_{i-s})/F_r(\sigma v_{i-s})=1+d_s z_{i-s}$, and each weighted average of a translate of z is at most $\sum_i z_i/112$. It follows that the product averaged over i is at most
$$
 \prod_j F_\rho(\sigma v_j),\qquad
 \rho=.533\ \ge r\left(1+\frac{\prod_s(1+d_s)-1}{112}\right).
$$
The new coefficient is checked by exact rational arithmetic. This is an averaging over physical placements with their actual weights. There is no change of the law of the shifted supports.

## One mixture for all labels

Partition the 128 source entries into 32 ordered quartets q at offsets $0,32,64,96$. Write $J_0(q)=(q_1,q_2,q_3,-q_0)$ and
$$
 p_{q,u}=\max_{\sigma=\pm1}\prod_{r=0}^3 F_\rho(\sigma\chi(u\cdot J_0^r q)).
$$
The previous product is bounded by $\prod_q p_{q,u}$. For any $b_1\in\{0,2,3\}$, count $t_q$ as the number of odd entries plus $b_1$ times the number of entries equal to two modulo four in q. Let $T=\sum_q t_q=N+b_1 J$. When $T>0$, discard the factors with $t_q=0$ using $p_{q,u}\le1$. Use the common weights $t_q/T$ for all remaining q. Weighted arithmetic-geometric comparison gives
$$
 \sum_k |\lambda_k|\,\mathbb E_{u\mid k}\prod_q p_{q,u}
 \le \max_{q:t_q>0}\sum_k|\lambda_k|\,\mathbb E_{u\mid k}p_{q,u}^{T/t_q}.
$$
Here the conditional expectation symbol just denotes the finite average over 384 signed permutations. This is [PooledCost.PacketAverage.simultaneous](../pool/modules/PacketAverage.lean) with the indicated weights and coefficients. For the plain N table and the sectors insert $T_0=N$ and $T_0=N+b_1d_0$, respectively, since lowering the exponent increases these powers. Skip the bound if $T_0=0$. Each witness uses a single value of $b_1$. Add the affine .000606001 and apply the .999394 coefficient to the power bound for each label.

The source maximum can use all $16^4$ words. Negacyclic turns and reversal permute projected factors and, for reversal, relabel the signed permutations of the same sorted key. This follows from $J_0^4=-I$ and $\operatorname{rev} J_0\operatorname{rev}=J_0^{-1}$. One representative therefore suffices per orbit. The same transformations on a label preserve the average price over its relabelings. In fact reversal of a label alone need not preserve the price on a fixed source q. The verification keeps both reversed label orbits distinct and uses reversal only to reduce the source after summing over the full label multiset.

## Integer verification

The coefficients in low-witnesses.txt are in units of $10^{-6}$. The first three fields are 1, $b_1$, t, followed by 16 nonnegative prior hinge coefficients and the 99 signed mode coefficients. All source products use scale $10^9$, and the code rounds each multiplication upward. Interpolate between successive integer powers at a fractional exponent. This upper chord is valid by convexity. For each witness the maximum over source words of the weighted sum of positive powers, with the indicated affine correction, is also convex in the exponent numerator. Interpolate between the checked grid values to bound all integer $T_0$. After the input test of the coefficient sum at most $180\cdot10^6$, the maximum weighted sum before division is below $181\cdot10^{15}$. Products at the $10^9$ scale and the signed-permutation sums with affine multipliers fit in 64 signed bits.

Combine this estimate with the output residual and prior costs only when all used prior knots are present. Round in units of $1/(224\cdot10^6)$. These estimates apply before knowing any setup, mask or count distribution. Subsequent pricing uses the original raw power comparison for N and signed count $128-N-2J$, exactly as in pooledcost/capped/low.md.

## Extra scalar estimates on each count pair

For each of the 129 odd counts use a plain table ignoring J. Separately use every feasible pair $N,J$ with $J>0$, 8256 rows. In this refinement the earlier sector applies at its old lower endpoint, and the new four-position mixture can take $T_0=N+b_1J$. The individual hinge bounds below can be inserted into the prior list for the four-position comparison. For any partition into pairs, the sum of the two positive parts of pair excesses is at most the sum of the four scalar positive parts. Thus a scalar upper applies to the same $H_s$ as well.

For the designated input and Fourier index $h=1,\ldots,7$ bound each absolute cosine by $v_i=1-l_i$. Use these lower losses in millionths.

| h | odd equal to ±1 mod 8 | odd equal to ±3 mod 8 | two mod 4 | others |
|---|---:|---:|---:|---:|
| 1 or 7 | 76120 | 617316 | 292893 | 0 |
| 3 or 5 | 617316 | 76120 | 292893 | 0 |
| 2 or 6 | 292893 | 292893 | 1000000 | 0 |
| 4 | 999999 | 999999 | 0 | 0 |

These follow from the cosine enclosures of the middle calculation, with the exact zero for a quarter turn. In the plain table use zero as the loss from two-mod-four positions. Write $D=\sum l_i$ and $t=\lfloor100D\rfloor$.

In a complete colex layer let n be free prefix length, k its selected count, and $r=128-n-(31-k)$ the number of omitted, unforced sites. Put $D'=\min(t/100,n-k)$. At the current physical translation let y be the loss over these omitted sites and z over the forced sites. On the free prefix the sum of factors is at most $x+z$ where $x=n-D'+y\ge k$. The uniform k-subset mean of products on this prefix is at most $((x+z)/n)^k$. To see this, maximize the elementary symmetric polynomial over nonnegative vectors with the same sum, breaking ties by smallest sum of squares. Averaging two unequal entries increases the polynomial by their squared difference times one quarter the elementary symmetric polynomial of degree k−2 in the other entries, or zero when k≤1. It strictly lowers the sum of squares. Hence a maximizing vector is constant.

The forced factors have product at most $e^{-z}$, which absorbs the multiplier $(1+z/x)^k$ since k≤x. [ForcedProduct.absorb](../pool/modules/ForcedProduct.lean) checks this for positive x. At k=0 take the trivial upper 1. Thus it suffices to average $(x/n)^k$ on translations. One site has expected loss at most $D/112$ because the largest normalized physical weight is 1/112. In particular $0\le y\le r$ and $\mathbb Ey\le rp$ for $p=\min(1,(t+1)/11200)$. Convexity gives the layer price
$$
 \min\left(1,(1-p)\left(\frac{n-D'}n\right)^k+p\left(\frac{n-D'+r}n\right)^k\right).
$$
This also covers r=0. Average the 30 layers with weights $\binom nk/2^{98}$. [cosine_rates.py](billing/cosine_rates.py) uses upward integer arithmetic on the billionth grid.

For each mode retain the smaller of this price and the previous bounds, including the oriented product with $\rho=.533$ and its additive error above. Keep the earlier parity bound for h=8 and the exact constant term. The split of odd entries between the first two columns of the table is shared by all four odd modes. Thus maximize **after** summing the absolute Fourier contributions over h, testing N+1 splits. [sectors_ext.py](billing/sectors_ext.py) inserts these estimates before the four-position price. [checked-low.log](billing/checked-low.log) counts 843 and 62012 strict four-position improvements on these strengthened lists. [audit_low.py](billing/audit_low.py) checks additional source sums by direct expansion.

## Retaining the two counts within each source quartet

For an exact pair $N,J$ there is a smaller price before inserting the prior hinges. Index the 32 physical source quartets by q and let $a_q,j_q$ be their two counts. There are fifteen possible categories $a,j$ with $a+j\le4$. Write $t_q=a_q+b_1j_q$. In the common-weight comparison keep the arithmetic mean instead of taking its maximum. For each category, let $C(a,j,T)$ be the maximum over its source representatives of the weighted signed-permutation average above, including the affine correction. The price is bounded by
$$
 T^{-1}\sum_q t_q C(a_q,j_q,T).
$$
For zero weight take the summand to be zero. For positive weight the same convex interpolation and upward grid arithmetic apply within the category, by [certify_low.cpp](billing/certify_low.cpp). Each category is preserved by negacyclic turns and reversal. [PacketPlane.average](../pool/modules/PacketPlane.lean) checks the common-weight summation step.

At each T, [hull.cpp](billing/hull.cpp) tests affine majorants
$$
 (a+b_1j) C(a,j,T)\le xa+yj+z
$$
on all fifteen categories. It constructs candidates through triples by exact determinants, retaining only planes that pass every test. A fallback uses the largest category price times $a+b_1j$. Thus [PacketPlane.plane](../pool/modules/PacketPlane.lean) gives an upper of $(xN+yJ+32z)/T$ without assuming any randomness of placement within the quartets. Take the smallest certified price, rounding up. The category prices before division are bounded by $181\cdot10^{15}$, weights by 12, determinants by 32, entries by 4 and counts by 128. The determinant and final numerator operations fit below $10^{27}$ in signed 128-bit arithmetic.

[packet_cost.py](billing/packet_cost.py) skips zero T and keeps the older plain table for unknown J. The exact-count improvement replaces the source part before adding the prior costs. It tightens **150174** prices further. [audit_hull.py](billing/audit_hull.py) independently checks a sample of 1925 prices by matching primal mixtures, testing 188282 feasible triples. The upper verification itself uses every feasible category and count pair regardless of whether this primal sample was checked.
