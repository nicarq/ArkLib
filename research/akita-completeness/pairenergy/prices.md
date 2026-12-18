# L3 rejection after averaging the high digit

## Scope and results

Use the [direct fp32 experiment](../score/argument.md#the-event) and the [300-image hypotheses](../unseen/argument.md#claim-and-scope). The input and ordinary query are fixed before the ideal shared setup and ideal draws. Let $I$ mean reaching the L2 search, $J$ reaching L3, and $H$ exhausting its 4,096 coefficient attempts. The [first price table](full.log) gives bounds on $\Pr[J\land H]$ with no remaining event.

| Input conditions | Second norms of the three harmonic costs | Upper bound |
|---|---|---:|
| [Narrow periodic, repeated bands or two types](../rotloss/README.md#main-result) | 117, 244000, 67 | 0.038279 |
| [Periodic with nonconstant columns](periodic.md#six-rotations-when-columns-differ) | 148, 804000, 67 | 0.041659 |
| [All periodic under the original ranks and anchors](periodic.md#two-independent-rotations) | 250, 4500000, 143 | 0.058427 |

On the first line alone the [second price table](front.log) gives another bound. For $P$ formed from the [earlier response and opening](spectrum.md#a-smaller-remaining-event), choose a row before the experiment. Then
$$
 \Pr[J\land H]\le\delta+\Pr[I\land P>r_0].
$$
Alternatively if $\mathbb E[1_I P^8]\le r_0^8$, the proof gives $\Pr[J\land H]\le\delta$ directly.

| $r_0$ | $\delta$ | Remaining parts per million to reach 1% |
|---:|---:|---:|
| 20 | .009320 | 680 |
| 24 | .009460 | 540 |
| 30 | .009676 | 324 |
| 35 | .009861 | 139 |
| 38 | .009974 | 26 |

At 40 the allowance itself exceeds 1%. The tail or eighth moment needed for the stronger conclusion is open. The numerical bounds on the first table concern this one joint event. They do not give a conditional failure probability given $J$, the probability of reaching $J$, or a guarantee at L4.

## A fresh draw before nonce selection

Keep [the three harmonic sums](../rotloss/average.md#what-is-being-averaged) $S_2,S_4,D$. For each column take the L2 low deviation $L$, first middle harmonic $A$, and remainder $R_m$ with their original positions. The [mixed calculation](../characters/cost.md#new-joint-moment-bounds) and the [high-mode exclusion](../shortspan/modes.md#a-fourth-moment-over-the-earlier-draws) give
$$
 \begin{split}
 \mathbb E_B(L+A)^2&\le v=314705+683(416+S_2),\\
 \mathbb E_B(L+A)^4&\le f=296808632440+10^9+6\cdot314704\cdot683(416+S_2)\\
 &\quad+683^2(3\cdot416^2+3\cdot832S_2+S_4),\\
 \mathbb E_B R_m^2&\le33016+D.
 \end{split}
$$
The prospective expectation includes failing proposals. The three harmonic second norms in the table above are over earlier draws. The narrow calculation uses [the previous averaging argument](../rotloss/average.md). The two wider calculations use [the new group sizes](periodic.md#products-needed-by-a-moment).

At the high-digit position use the [raw proxy and shift](spectrum.md#autocorrelation-of-a-set-of-cells). Put $x=a+d$, $y=a+d/2$ and $V=L+A+3Z/126976+d$. The second norm of $V$ is at most $\sqrt v+x$, its fourth norm at most $f^{1/4}+2y$. Its mean is at most $1+d$ since $\mathbb E_B L\le1$, $\mathbb E_B A\le0$ and $\mathbb E_B Z=0$. For positive parameters $s,t$ use [fixedSecond and fixedFourth](PairEnergy.lean) to obtain
$$
 V_2=(1+s/825)(v+825x^2/s),\quad
 V_4=(1+2t/1103)^3(f+2(1103/t)^3y^4).
$$
These bound the corresponding moments.

Use $n=157353$ in the projected opening bands, zero elsewhere. Let $Y$ add the independent fresh opening deviation to $V$. The [signed third-moment bound](../score/digits.md#the-sign-of-the-opening-correction) and [shiftedOpening](PairEnergy.lean) give
$$
 \mathbb E_B Y^4\le G=
 (1+3/10^6)V_4+10^6+6nV_2+8n\cdot397(1+d)+3n^2
$$
when projected. The cubic correction uses [cubicCorrection](../rotloss/Rotation.lean) at 1,000 and the absolute opening mean bound .001. For $n=0$ use $G=V_4$. The $d$ term in $1+d$ matters because the high proxy now has a shift.

## Cell prices

Use the five [column bands](../shortspan/cost.md#one-prospective-proposal) in their original order. Keep 14,336 for the 24 unprojected opening cells. The [verifier](bound.py) computes the following table inputs for the [full-range construction](../slices/cost.md#prices). The center includes the high allowance 1,070 in the first plan and 785 in the second. The widths fix the units of the price.

| Columns | T2 cells | First center, width, $k$ | Second center, width, $k$ |
|---|---:|---|---|
| 0 through 79 | 5 | 25150, 1287, 4 | 24900, 1333, 15 |
| 80 through 95 and 120 through 239 | 4 | 25400, 1287, 4 | 25100, 1333, 15 |
| 240 through 271 | 5 | 20600, 1183, 4 | 20300, 1235, 20 |
| 272 through 511 | 5 | 20350, 1183, 4 | 20050, 1235, 20 |
| 96 through 119 | 4 | 34900, 1183, 4 | 34650, 1235, 20 |

Set $\lambda=5/4$ for the first plan and $6/5$ for the second. With width $w_j$ let $Q_j=\lceil(10^9\cdot33500+kw_j^4)/\lambda\rceil$. The two sets of integer checks certify on a pass
$$
 C(E_j)\le W_j\left(\tfrac{18}{25}+\tfrac7{2500}(10^9(R_m)_+^2+k|Y|^4)/Q_j\right)
$$
where $W_j$ is the sum of the actual one-cell prices of the T2 images in column $j$. The penalty uses the original remainder cap, since only $Y$ changed.

Expand the upper bound on its normalized mean
$$
 (10^9(33016+D)+kG)/Q_j
   =\alpha_j+e_{0j}+b_{1j}d+b_{2j}x^2+b_{4j}y^4.
$$
Here $\alpha_j$ is the constant, and $e_{0j}$ is linear in $S_2,S_4,D$ with nonnegative coefficients. Evaluate that linear part at the corresponding row of second norms to obtain $b_{0j}\ge\|e_{0j}\|_2$. Take $\alpha=\max_j\alpha_j$. No independence of these terms is required.

## Integration over the earlier draws

Apply [the earlier first-passing and reciprocal proof](../rotloss/prices.md#passing-through-the-search) unchanged with this $\alpha$ and the four nonconstant terms in place of $e_j$. In particular the selection factor $200/199$ acts on the mean penalty. The baseline and sixth-power terms use the same nonnegative convex polynomials with the new T2 prices. Their rounded baseline means $M$ are 495,861,533,632 and 445,351,517,360. Both satisfy the baseline nonnegativity check.

For the variable term use the [same Hölder exponents 2, 4, 4](../rotloss/prices.md#bounding-the-dependent-product). Let $p_j$ be the fourth norm bound for $W_j$ after the local comparison, $b_4$ the fourth norm bound for the truncated reciprocal, and $g=509440000000-(18/25)M$. The variable contribution is at most
$$
 \frac{(200/199)(7/2500)b_4}{g}
 \left(\sum_j p_j b_{0j}
       +B_1 N_1+B_2 N_2^2+B_4 N_4^4\right).
$$
For the first plan use $B_i=\sum_j p_j b_{ij}$. The [per-pair bounds](spectrum.md#the-earlier-response-and-opening-digits) give $N_1,N_2,N_4$ bounding the eighth norms of $d,x,y$. Use the following inputs.

| Class | $N_1,N_2,N_4$ | $s,t$ |
|---|---|---|
| Narrow | 31, 556, 541 | 560, 560 |
| Nonconstant columns | 31, 556, 541 | 540, 510 |
| Entire periodic family | 31, 559, 544 | 500, 420 |

For the second plan the bounds average across columns. Use $B_i=(512\sum_j(p_j b_{ij})^2)^{1/2}$ by Cauchy–Schwarz. For instance the last term uses $\sum_j\|y_j^4\|_2^2\le512N_4^8$. The analogous exponents two and four are bounded by the corresponding eighth norm on the subprobability space. Use $(N_1,N_2,N_4)=(r_0+8,r_0+72,r_0+68)$ with $(s,t)=(r_0+92,r_0+78)$.

Add the [earlier exceptional terms](../rotloss/prices.md#bounding-the-dependent-product) once, including designated cutoff and rank, mixed and high modes, opening, search remainder and $2^{-39}$ for extra row conditions. Include $(251/250)/5864384$ only in the nonconstant calculation. The [rational program](bound.py) checks 11,122,725 and 11,159,720 scalar inequalities, rounds roots upward, adds before rounding and reports the two tables above.
