# Two coefficients for the same attempt

Use [the original prices and thresholds](../separate/prices.md), the [rotation calculation](../rotations/retry.md) and the same reached prefixes. Keep the enlarged images in physical row 9. Write $r=.997296$, $\delta=1/65536$, $C_k$ for the previous price at knot $50k$ and $Y_k$ for the [new price](sampling.md), both in units before division by 512. Thus their integer numerators in the scripts have denominator $10^9$. Use
$$
 q=\min\left(1,\sum_jY_{\min(2850,\lceil E_j^*/50\rceil)}/512\right)
$$
on a passing point, zero on failure. This uses the same upper physical energy $E_j^*$ as before, with the binary cap. The sampling proof allows an upper knot, including the enlarged energy on a structural zero. No monotonicity of Y is needed.

## The designated row also limits the image sum

Keep the original 2,305 billionths of selected loss from the simultaneous [row 9 estimates](../rotations/grid.md). Exclude an additional event if any of the 512 designated planes has energy above $U=7800$. On the structural-zero branch the comparison uses 4,816. On a good live fiber, the same comparison with the independent digit grid as in the earlier estimate applies to this event alone. With X the [single-plane energy on that grid](../bridge/groups.py), the added selected loss is at most
$$
 1.000421\cdot512\cdot\frac{q_0}{q_0-128\cdot99}\Pr[X>7800]
 \le 235\cdot 10^{-12}, \qquad q_0=2^{32}-99.
$$
Use $10^{-9}$ here and $10^{-9}$ for the existing fixed-word exception. The total is at most $2307\cdot10^{-9}$. We only need a marginal comparison for this one row. The other energies can be arbitrary.

At one column write $m=m_i$ for its image multiplicity, $L=14336$, $s=\sum e_t$ for the enlarged image energy and $B_i$ for the [original lower polygon](../separate/prices.md#comparison-for-a-single-price). On retained inputs $0\le s\le (m-1)L+U$. The convex function
$$
 D_i(s)=\begin{cases}
 B_i(s),& s\le mU,\\
 \big[B_i(mU)+(m-1)B_i(m(s-U)/(m-1))\big]/m,& s>mU
 \end{cases}
$$
satisfies $D_i(s)\le\sum b_i(e_t)/m$. For the first part use Jensen. For the second, at the designated energy $e\le U$ apply Jensen on the other $m-1$ positions. The resulting expression with e in place of U is decreasing as e increases to U. Indeed the left argument $me$ stays below $m(s-e)/(m-1)$, and the slopes of the convex polygon are increasing. This proves the claim by taking $e=U$. The two parts meet with ordered slopes. The [checker](coefficients.py) recalculates the polygon at each integer s, including fractional arguments inside $B_i$, and checks discrete convexity.

## The shared point

At fixed prefix and L2 mask tuple let W be **any** point weight between zero and $q^{4096}$. Write $p=\mathbb E_{\rm point}W$. Whenever $p\ge\delta$ we have $\mathbb E_{\rm point} Wq\ge rp$ by convexity of $w\mapsto w^{1+1/4096}$ and $r^{4096}\le\delta$. The weight is supported on passing points. The usual choice is $W=q^{4096}$. If its mean is smaller than $\delta$, pay $\delta$ in total over all such masks.

In classes 0–3 use $Y_k$ at each level with exactly the [original threshold](../separate/prices.md#comparison-for-a-single-price) $t_k$, so that the response excess is $R_j\ge(t_k-s)_+$ on the support of W.

In class 4 let $k=x_j/50$ using the [upward multiple](../rotations/retry.md#the-two-point-blocks) determined by the masks on passing points. At $k\le1388$ the column energy on these points is at most $38752+50k+14336$. Put
$$
 \beta=.773,\qquad
 g_k=\max\left(0,\max_{0\le j\le \lceil(38752+50k+14336)/50\rceil}(Y_j-\beta C_j)\right).
$$
Use the original point guide with factor $\beta$, plus the deterministic $g_k$. Let $Q_k$ be the largest of the 24 previous point prices at k, in price units. The original common eight-column comparison gives the new payment $\beta Q_k+g_k$ after averaging with W and dividing by p. In detail, bound the old price by the increasing guide at the upper energy which still contains the actual opening. Use the interval containing the current p for the entire block. The [hinge proof](../balanced/opening.md#obtaining-the-point-prices) uses only $0\le W\le1$ and its mean p. No independence between W and that opening is required.

For $k>1388$, retain a zero surrogate in the eight-column guide. Pay 512 for the actual column and at most $\beta Q_0\le1$ for its surrogate, exactly as in [the mixed block argument](../rotations/retry.md#the-two-point-blocks). Use the single payment 513 and the lower threshold $69401+4\cdot4816-600$ on the whole last range. At smaller k use the old class-4 thresholds. Thus the point inequality is on the **sum** of the eight columns multiplied by W. The per-column prices here are fixed upper charges for that sum.

## New supporting inequalities

For each of the original nine choices $(\lambda,a,d)$ use a pair $(\alpha,\ell)$ from [the checked list](coefficients.log) and put $b=.997$. In every class and for each applicable knot the checker verifies
$$
 y_k\le c_i' + b a\alpha D_i(s)
               +b\lambda\ell c_i(t_k-s)_+^6/10^{26}.
$$
Here $y_k$ means $Y_k$ in classes 0–3 or the preceding point payment in class 4. The $c_i$ are the **original sixth-moment weights**. Only the new nonnegative intercepts $c_i'$ and the two displayed factors change. On the integer interval for s minimize the convex right side without $c_i'$ and check both adjacent differences at each returned minimum, or just the available one at an endpoint. Round the minimum down to units of $10^{-36}$, then the required class intercept up to units of $10^{-10}$.

The checker also reconstructs d for the original choice and verifies
$$
 r-\frac1{512}\sum_i n_i c_i'\ge b d .
$$
The margins in [the log](coefficients.log) are rounded down to billionths. All 135 pass. For the individual proposal let $V=\sum_j c_iR_j^6/(512\cdot10^{26})$ on a pass, zero otherwise. Summing the nine inequalities separately with W gives
$$
 p(d-a\alpha A^*)\le \lambda\ell\,\mathbb E_{\rm point}(WV) .          \tag{1}
$$
We used $D_i(s)\le\sum b_i(e_t)/m_i$ and divided both sides by the **same** positive b. These conclusions hold simultaneously for all fifteen pairs with the same W, provided $p\ge\delta$. They hold trivially for $W=0$.

Take $W=q^{4096}$ on the masks with point mean at least $\delta$ and zero on all other masks. Integrate (1) over masks at fixed prefix. Bound $WV$ by V to obtain exactly the input to [the separation lemma](../separate/split.md), at $\ell\mu$ and $\alpha A^*$ with $\mu=\mathbb E_{\rm masks,point} V$. The earlier L2 proposal multiplier $200/199$ and the discarded point-mean charge $\delta$ are unchanged. Apply this once before choosing the pair in [the final estimate](README.md). This is an inequality on the original mass of reached prefixes.
