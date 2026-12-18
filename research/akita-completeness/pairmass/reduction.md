# From the price test to two quadratic statistics

## Moment inputs

Fix a reached history as in [the signed calculation](signed.md). Keep the choice of 126 images fixed before the fresh masks and common opening point, with the [usual eligibility rules](../historymass/columns.md#separating-a-column-without-conditioning-on-its-other-entries). The choice can depend on the allowed earlier observations. The estimates are uniform over such rules. Taking the worst rule **after** seeing the fresh draw would require a separate argument.

Write
$$
 x_j=R_j/1000,\quad t_j=(X_j+A_j)/1000,\quad d_j=D_j/1000,
 \quad y_j=t_j+d_j,\quad z_j=Z_j/1000 .
$$
Here $A_j$ is the first middle harmonic. Use $P_m$ for the exterior price. Then $|x_j|\le7.52$, $\mathbb E x_j^2\le v_j/10^6$. Require $|\mathbb E X_j|\le1$, $\mathbb E t_j^2\le.635$, $\mathbb E t_j^4\le1.21$ and $\mathbb E z_j^4\le.048^4$. [Split checks](split.py) apply the [earlier fourth moments](../score/digits.md) before adding either $D$ or $Z$. The [six cases](split.log) meet these tests. In particular $z$ can depend arbitrarily on $x$ and $t$.

To bound the diagonal variance from above we also need a **lower** bound on the second moment. [The low spectral separation](shared.md#mixed-mask-terms) puts $\mathbb E X^2$ within one unit of the expectation of the independent parity-grid variance sum. Its lower bound is $336\cdot832-1$. In $A^2$ the cancelling modes contribute $\beta^2\cdot416$ with $\beta\ge26.1$. Every other term has nonnegative real expectation conditional on supports since each signed entry sum has magnitude at most 32 and the phase correction is at most $2\pi/128$. Also $|\mathbb E XA|\le1$. Thus $\mathbb E t^2\ge.562$.

Use $s_j=(1513/4)\sum_{i\in P}w_i^2/10^6$ for the opening variance on the full grid. Put $I_j=1$ for $j<240$ and zero otherwise. The [point comparison](shared.md#squared-responses) gives
$$
 \ell_j=.562+s_j-.000003 I_j \le \mathbb E y_j^2
 \le \mu_j=.635+.159 I_j,\qquad
 \mathbb E y_j^4\le\nu_j=1.21+.69 I_j .
$$
Indeed $|\mathbb E d|\le10^{-6}$, $\mathbb E d^2\le.158$, $\mathbb E d^4\le.075$, and $0\le\mathbb E d^3\le.11$ by the [third-moment sign](../score/digits.md#the-sign-of-the-opening-correction) and Cauchy. Since $\mathbb E A\le0$, $\mathbb E t\le.001$. Expand the fourth power using independence between $t$ and $d$. An upper bound with the point present is $1.21+4\cdot2\cdot10^{-6}+6\cdot.635\cdot.158+4\cdot.001\cdot.11+.075<1.90$.

## The price majorant

Let $N=512$, $K=1665790164192$. Use the [last test and its integer price](../exteriorlaw/pairs.md#the-one-proposal-calculation) $P_m(E)$ at center 51500. For each permissible designated count $m$, obtain $e$ by [maximizing the retained T2 cost in that column](../exteriorlaw/prefix.py), including the prior center $u$ and $4816m$. Round up first to a multiple of 100 as before, then to a multiple of 250 and at least 42000. Require an entry in [the weight table](weights.txt). Its key is $(I_j,m,e)$, followed by five nonnegative integer coefficients for $b,c,f_2,f_4,h_4$, scaled by $10^8$. Each qualifying column satisfies the following bound.
$$
 \frac{N}{K}\min(K+1,P_m(e+1000(x+y+z)))
 \le a+b x+c y^2+ f_2 x^2+ f_4 y^4+h_4 z^4. \tag{1}
$$
It applies for **all** real $x,y,z$ with $|x|\le7.52$. The right side need not be monotone in its arguments. Only the actual input to the left side is increased in passing to the chosen center.

### Recovering the intercept

[The exact calculation](quadratic.py) computes $a$ anew. In units $10^8$ take unclipped price endpoints at offsets $g$ in steps of 250 beginning at $-10000$, multiplying by $N/K$ and rounding up in the scaled units. The continuous price under the original ceiling is convex. Its secant lies below the line interpolating the rounded endpoints. One extra scaled unit pays the original ceiling at every interior point since $10^8 N/K<1$. Before the first endpoint use a constant upper bound by monotonicity. Stop on the first endpoint whose original price is at least $K+1$. Beyond that endpoint the last line is nondecreasing and already above the clip.

For each resulting line $q+l(x+y+z)$ with $l\ge0$ in scaled units, use $q$ plus upper bounds on
$$
 \sup_{|x|\le7.52}((l-b)x-f_2x^2),\quad
 \sup_y(ly-cy^2-f_4y^4),\quad
 \sup_z(lz-h_4z^4).
$$
Here the five coefficients are still scaled. Use the clipped vertex for the quadratic. For a quartic with nonnegative quadratic coefficient $k$ and positive fourth coefficient $f$, enclose the unique solution of $2ku+4fu^3=l$ between $u_0,u_1$ on the nonnegative grid of mesh $10^{-6}$. The upper bound $lu_1-ku_0^2-fu_0^4$ follows by monotonicity on both sides of the maximizer. Take ceilings and the largest resulting intercept over all lines, then divide by $10^8$. See [priceCover, vertex and quarticBracket](PairMass.lean). A floating-point grid without the secant check initially missed costs near clipping.

## Averaging over honest histories

The prefix is eligible, written $G$, if it has the [signed moment certificates](signed.md#a-bound-uniform-in-the-linear-weights), the moment and price tests above, the [opening and mixed checks](shared.md) with bounds 10 and 4 ppm, and the deterministic inequality (2) below. Earlier rank or image activation exceptions required for the [original pass-floor guarantee](../historymass/columns.md) stay in that guarantee. The event here is only a test on the observed price, defined for a fixed allowed selection.

For each prefix use its actual count in each column. Overbars are averages over the 512 columns. Set
$$
 \begin{aligned}
 p_0&=.00358,& q&=.0598,& s&=.0045,& u&=.0185,\\
 B_0&=\overline{a+c\mu},&
 M&=\overline{f_2 v/10^6+f_4\nu+h_4(.048)^4},\\
 H&=.047^2\overline{b^2},&
 J&=\overline{c^2(\nu-\ell^2)}/512,&
 r&=1-B_0-(s+u)/(2q).
 \end{aligned}
$$
The test is
$$
 B_0+\frac{M}{p_0}+\frac{s+u}{2q}+
 \frac{H/s+(J+.000220)/u}{2q}<1. \tag{2}
$$
This implies $r>0$. To cover all permissible choices, [the computation](quadratic.py) subtracts $.035(m-1008/512)$ from each local contribution before maximizing the sum of its terms over the permissible counts in that column. These charges sum to zero for any one allowed choice. The table [reports](quadratic.log) the resulting upper bound, in millionths of the unit threshold.

Write $I$ for the raw indicator of passing L2 and missing all six tests, $p=\mathbb E_h I$. On that event the clipped integer prices sum to at least $K+1$. Average (1), multiply by $I$, then take the raw expectation. The nonnegative terms with coefficients $f_2,f_4,h_4$ cost at most $M$ after dropping $I$. The signed variables
$$
 L=\overline{b x},\qquad W=\overline{c(y^2-\mathbb E_h y^2)}
$$
have second moments bounded by $H$ and $J+C_{UV}(h)+.000014$ respectively. The former uses the signed $R$ bound. The latter uses the diagonal variance subtraction, [shared terms](shared.md) and the [ordered definition of $C_{UV}$](README.md#remaining-probability-question).

For each variable $F=L,W$ and corresponding $a=s,u$ apply
$$
 I F\le I a/(2q)+qF^2/(2a).
$$
This follows by squaring $aI-qF$ and using $I^2=I$. As $q^2\le p_0$, the resulting inequality is
$$
 pr\le M+\frac{p_0}{2q}
 \left(H/s+(J+C_{UV}(h)+.000014)/u\right).
$$
Subtract the inequality supplied by (2) and divide by $r$ to obtain
$$
 p\le p_0+\frac{p_0}{2qu}\frac{C_{UV}(h)-.000206}{r(h)} .
$$
This uses the actual history's $r(h)$ even when the upper bound on the full left side of (2) was obtained by maximization. The sign of the difference matters. See [payDeviation through averagedTail](PairMass.lean).

Integrate with the reached subprobability, without conditioning on the root or the earlier setup being typical. If the [two outstanding bounds](README.md#remaining-probability-question) hold, the eligible raw contribution is at most $p_0$. Apply the [first-pass comparison](../residue/argument.md#first-passing-proposal-and-l3-attempts) once to this whole event, and pay the excluded reached mass separately. Then $B\le .0004+(200/199)p_0<.004$.
