# Partial payment on a single proposal

Keep the [same prefixes, prices and masks](history.md#common-bound). At the [covered cutoff](../proposal/tail.md) $c=.250$ use the square at full weight. We have
$$
 K\ge0,\qquad K\ge 1+m(C^*-c),\qquad
 m=2568200/94351,\qquad \int\min(1,K)\le .000466044.
$$
For a passing proposal use all 161 inequalities on [the common point price S](../combined/columns.md). Put $r=.997296$ and $b=.997$. Write each inequality as
$$
 S\le r+h_j+s_j(C^*-c).
$$
The first 135 use $h_j=b(\lambda\ell V+a\alpha(B+R+c)-d)$ and $s_j=b a\alpha$. For the [26 column tests](../combined/columns.md#accounting-for-the-layout) with intercept $B_j$, slope $a_j$ and scale $t_j$, take $h_j=B_j+a_j c+(t_j T_{d,s}(Z))^d-r$ and $s_j=a_j$. The [calculation](fractional.py) gives
$$
 \eta=\min_j s_j=1361998709/2000000000,\qquad
 F=\min\{1,(m/\eta)(\min_j h_j)_+\}.
$$
Use $F=0$ on a failed proposal. F vanishes on the entire earlier union. At $R\le.200$ and $V\le.257376$ it is at most one half. The same holds with $T_{4,3000}(Z)\le5103$ alone. [The table](fractional.log) gives separate sufficient thresholds for charges of zero, one quarter, one half and three quarters.

## The weighted comparison

On $K<1$ we have $C^*<c$. On a pass with $F<1$, use a minimizing index j. By [FractionalPrice.price](../pool/modules/FractionalPrice.lean),
$$
 S\le r+(\eta/m)(K-1+F).
$$
At fixed masks take $v=q^{4096}$ and $u=1_{\{F<1\}}v$, and use expectations over the point. Pointwise $v+uF\le u+F$. If $\mathbb E u\le\delta$ this gives $\mathbb E v\le\delta+\mathbb E F$. Otherwise the [weighted survival and opening comparison](../population/prices.md#the-shared-point) at this same u gives
$$
 0\le\mathbb E[u(q-r)]\le\mathbb E[u(S-r)]
 \le(\eta/m)((K-1)\mathbb E u+\mathbb E[uF]).
$$
The small-mean case requires no opening comparison. On the large-mean branch apply [FractionalPrice.weighted](../pool/modules/FractionalPrice.lean). In both cases, with $f_m$ the one-attempt pass probability at these masks,
$$
 p_m=\mathbb E v\le\delta+K f_m+\mathbb E F.
$$
Since $C^*<c$, the [twelve pre-point tests](../combined/point.md) also give $p_m\le\delta+L_m$ for
$$
 L_m=\min_{d,s}(T_{d,s}(Z')/r_{d,s})^d
$$
with their own [radii](../combined/prior.log). Thus $p_m\le\delta+K f_m+\min(L_m,\mathbb E F)$.

## Transfer

Average over the masks and multiply by the [exact first-passing multiplier J](history.md#common-bound). Since $J\mathbb E_m f_m\le1$, [FractionalPrice.transfer](../pool/modules/FractionalPrice.lean) charges at most K for that term. When $K\ge1$ pay one for the whole prefix. Integrate on the reached law. Keep the $\delta$ term there. Use [the earlier 1.000421 bound](../guards.md) on the last nonnegative term, setting it to zero on earlier stops. This gives
$$
 \Pr[H_3]\le .000483687+
 \frac{1000421}{995000}\mathbb E_{\rm raw}\min\{L_m,\mathbb E_{\rm point}F\}.
$$
Here the constant includes $2307/10^9$ of discarded mass, the covered fee and $(200/199)\delta$. The raw law draws one earlier proposal at each step with its stops, and one common tuple of L2 masks. The remaining expectation is bounded above by the [earlier miss cost](../combined/README.md#the-remaining-probability) on every history and mask tuple. A bound of .003497259 would suffice by [SquareTangent.sufficient](../pool/modules/SquareTangent.lean). Its value remains unknown.
