# Charging the response before splitting the price

## Common bound

Work on [the same prefixes](README.md). Use the [finite population prices](../population/prices.md) on retained prefixes, removing mass at most $e=2307/10^9$. Write $\delta=1/65536$ and $T=200/199$. Let a single raw L2 attempt pass with probability f at this prefix. By [first passing selection](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) the multiplier
$$
 J=\sum_{i=0}^{4095}(1-f)^i
$$
satisfies $Jf\le1$ and $J\le T$. Every charge used here depends only on the selected values and further fresh samples. Use [the first passing proposal and subsequent attempts](../../residue/argument.md) with their original addresses.

For fixed masks let $p_m=\mathbb E_{\rm point}q^{4096}$, where q is the [bound for one L3 attempt](../population/prices.md#the-shared-point) and zero on a failed L2 proposal. Set
$$
 W=1_{\{p_m\ge\delta\}}q^{4096},\qquad p=\mathbb E_{m,\rm point} W .
$$
We have $p\le f$. The selected exhaustion probability at this prefix is at most $J(\delta+p)$. For each of the 135 choices set $Q=d/(\lambda\ell)$ and $a'=a\alpha/(\lambda\ell)$. The [same supporting inequalities](../population/prices.md#new-supporting-inequalities) hold together. With $A^*=B+R+C^*$, where $C^*$ includes the [row 9 enlargement](../rotations/README.md#removing-the-198-covered-images), they give
$$
 p(Q-a'A^*)\le \mathbb E_{m,\rm point}(WV)\le \mu .             \tag{1}
$$
Here $V$ is the [one-proposal moment](../proposal/README.md), zero off a pass. The last step is [HistoryEnvelope.response](../pool/modules/HistoryEnvelope.lean). All the coefficients $a'$ are positive. Put $g(x)=\max(0,\max(Q-a'x))$, using all 135 lines. It is decreasing in the weak sense and $p\,g(A^*)\le\mu$.

For a polynomial P used below take the [covered assignments](../bridge/comparison.md#the-tests), including their structural-zero rule, and write
$$
 K=P(0)(1-\sum_j w_j)+\sum_j(w_j P(20v_j/w_j)+44e_j).
$$
For any line $l+mx/20$ below P on the real axis with $0\le m\le44$, [BridgePrice.support](../pool/modules/BridgePrice.lean) gives $l+m C^*\le K$. The unused weight pays the same line at zero. The [group comparison](../bridge/comparison.md#comparison-on-the-original-output-law) gives $\int\min(1,K)\le K_0$ by calling `fees` with $u=1$ and P. Both polynomials are nonnegative of degree at most six. Signed coefficients are used for the grid means, absolute coefficients for both Fourier estimates. The $44e_j$ term and the exceptional masses are retained in full.

## One line and two means

Fix a row of [weighted.log](weighted.log). Use the [squared cubic](../proposal/tail.md) at $c=.180$ and slope $m_0=18441700/496549$. It supports $1+m_0(x/20-c)$. Put
$$
 t=c-1/m_0,\qquad D=Q-a'(B+s+t),\qquad P=\frac{a'}{D m_0}\frac{H^2}{H(20c)^2}.
$$
The [checker](weighted.py) verifies $D>0$ and $a'/D\le44$. Hence $K\ge0$ and $D K\ge a'(C^*-t)$. Substituting in (1) gives [HistoryEnvelope.scale](../pool/modules/HistoryEnvelope.lean),
$$
 p\le \mu/D+p(K+a'(R-s)_+/D).
$$
Multiply by J. On $K<1$ use $Jp\le Jf\le1$. On $K\ge1$ pay one. By [HistoryEnvelope.transfer](../pool/modules/HistoryEnvelope.lean), adding the omitted point means and integrating yields
$$
 \Pr[H_3]\le e+K_0+T\delta+
 \int\min\left(1,\frac{T\mu+a'(R-s)_+}{D}\right).            \tag{2}
$$
Clipping the last term uses the probability bound of one and the nonnegativity of all other terms. K is charged only once. The [table](weighted.log) rounds $K_0$ up in billionths, $a'/T$ up in millionths to h, and $(.004-e-K_0-T\delta)D/T$ down in billionths to L. Dropping the clip gives the two means in [the statement](README.md).

## One program and many lines

For one fixed triple $(b,c,d)$ of [direct.py](direct.py) take
$$
 P(x)=p_0+(b/1000)(x/20)+(c/1000)(x/20)^2+d(x/20)^6 .
$$
It is convex. As in [the original tangent check](../bridge/comparison.md#one-supporting-line-for-the-full-sum), use an interval enclosing the minimum of the polynomial with zero constant. Round the required constant up to trillionths. The checker verifies nonnegativity again. The constant does not depend on the observed history.

Start with the first $s=i/1000$ in the enumerated interval with $20P'(20s)\ge0$. Stop at the first such boundary with $P(20s)\ge1$. At each boundary the slope is at most 44. Supporting P there gives $K\ge P(20s)$ whenever $C^*\ge s$. For the bin $C^*\le s$ through the first boundary use $y_s=0$. For each subsequent bin $(s-.001,s]$ use $y_s=P(20(s-.001))$. Thus $K\ge y_s$ throughout each bin and the region above the last boundary costs one.

For this program define
$$
 E(\mu,R)=\max_s\left(\min\{1,\mu/g(B+R+s)\}-y_s\right)_+ ,
$$
using one in place of the inner minimum whenever the denominator is zero. On the bin containing $C^*$ we have $p\,g(B+R+s)\le\mu$ by (1). This gives $p\le\min(1,K)+E$. We obtain
$$
 \Pr[H_3]\le e+T(\delta+K_0+\int E).
$$
The first program gives $K_0=.001204884$ and allows $\int E\le.002757561$.

Set $z=.003962445-K_0$. For each residual cutoff r the [calculation](direct.log) rounds down
$$
 \min_{s:\ y_s+z<1}(y_s+z)\,g(B+r+s)
$$
to billionths. Use only positive entries. If $R\le r$ and $\mu$ is at most the entry, then $E\le z$ by monotonicity of g. See [HistoryEnvelope.interval](../pool/modules/HistoryEnvelope.lean) for the bin inequality. Restrict the reached measure to the union of these tests for this program. The same K covers the union, and $e+T(\delta+.003962445)\le.004$. One cannot combine the five programs this way since their K terms differ.
