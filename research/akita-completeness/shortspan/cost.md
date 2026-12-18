# From two rotation tests to L3 exhaustion

## Probability statement

Use the [fixed input experiment](../score/argument.md#the-event) with the ideal shared setup. Write $I$ for reaching the L2 search, $J$ for arriving at L3, and $H$ for exhausting all 4,096 L3 coefficient proposals. Fix the admitted root and ordinary query independently of the random draws, and choose one row of the table below before setup. Every row assumes both the [mixed moment conditions](../characters/rows.md#experiment-and-sufficient-conditions) and the [opening conditions](openings.md). The additional assumptions on setup images depend on the row.

Let $B$ be the event at the prefix before L2 search that **either** rotation test fails in **any** of the 512 pairs, or the retained price statistic $T_{\rm price}$ defined below exceeds its budget. Then
$$
 \Pr[J\land H]\le \Pr[I\land B]+\delta .
$$

| Designated T2 images | Extra hypothesis | Actual images in the test | Price budget | $\delta$ |
|---:|---|---:|---:|---:|
| 300 | [Restricted classes](../unseen/argument.md#claim-and-scope) | 0 | 496,724,611,008 | 0.008815 |
| 296 | [Spanning conditions](../response/prices.md#the-spanning-class) | 4 | 500,000,000,000 | 0.009004 |
| 296 | Same | 4 | 510,000,000,000 | 0.009660 |
| 126 | None further | 174 | 500,000,000,000 | 0.008929 |

For 300 images the price statistic is constant at its budget, leaving only the rotation tests. The [earlier unrestricted calculation](../characters/cost.md#combining-both-bounds-for-an-arbitrary-fixed-root) remains available for arbitrary fixed inputs. Its exception is different. Neither comparison by the additive terms alone nor a choice of plan after seeing the tape is justified.

## Two tests on the same integer array

For each physical pair of $S_2$ form the [256 rows](modes.md#physical-rows) of a matrix $A_0$. Use the following thresholds.

1. $T=\operatorname{tr}(G^2)\le58\,701\,704\,127\,368$ for $G=A_0^\top\operatorname{diag}(w)A_0$.
2. $C_{\min}\ge8.3$ for the [signed pair minimum](modes.md#the-test).

The high and middle positions permute the same 512 pairs by different offsets. Both tests precede L2 selection. For the trace compute $\sum_{i,j}w_iw_j\langle x_i,x_j\rangle^2$. At each ordered pair of cells and each lag, use the inner product with the first rotation fixed at zero. The sum of the weight products is 416 at a lag divisible by four, and 384 otherwise. The [integer implementation](pairs.cpp) computes both tests in the same pass.

Let $u_1,u_2$ be the two unweighted squared row norms, one per cell. Keeping the diagonal gives
$$
 T\ge416(u_1^2+u_2^2)\ge208(u_1+u_2)^2,\qquad u_1+u_2\le531243.
$$
There are 31 sites per block with maximum weight two. Thus the [conditional raw center](../residue/argument.md#raw-quadratic-forms) is bounded by $62(u_1+u_2)$. The high energy on a pass has an upper center and a mean-zero proxy with bounds
$$
 h\le\left\lceil\frac{186(u_1+u_2)+37531648}{126976}\right\rceil\le1074,\qquad
 v_H\le\left\lceil\frac{9\lceil T/8\rceil}{126976^2}\right\rceil\le64^2,\qquad
 m_H\le128 .
$$
The last quantity bounds the fourth norm by the [raw fourth moment](../harmonics/argument.md#raw-fourth-moment-from-rotations) using $16v_H^2$. See [traceEnergy, highCenter, highVariance and highFourth](ShortSpan.lean). No second trace or separate high-center test is needed.

## One prospective proposal

Charge the union of the [mixed moment exception](../characters/law.md#averaging-and-the-exceptional-mass), [high frequencies](modes.md#a-fourth-moment-over-the-earlier-draws) and [opening projections](openings.md#all-30-blocks) at most $4.2\cdot10^{-7}+10^{-6}+10^{-9}$. These probabilities already cover every column and the earlier first-passing draws. At an attained prefix satisfying the tests outside those exceptions, take a fresh proposal with all its common randomness.

Write $L,A,R$ for the low deviation, first harmonic and remaining middle terms. The low and middle energies sum to $19264+L+A+R$. The [joint moment bounds](../characters/cost.md#new-joint-moment-bounds) and [frequency estimates](modes.md) give
$$
 V=314704+327840+1\ge\mathbb E(L+A)^2,\quad
 F=296808632440+6\cdot314704\cdot327840+318615718912+10^9
 \ge\mathbb E(L+A)^4.
$$
Use $v=(\lceil\sqrt V\rceil+64)^2$ and $u_4=\lceil F^{1/4}\rceil+128$ for the second moment and fourth norm after adding the high proxy. Add the opening deviation to obtain $Y$. With $n=157353$ in the projected columns the [signed opening correction](../score/digits.md#the-sign-of-the-opening-correction) gives
$$
 \mathbb E Y^4\le u_4^4+\lceil4u_4^3/1000\rceil+
 6vn+8n\lceil\sqrt n\rceil+3n^2.
$$
The rounded fourth norm $w$ is 1,287 with this correction and 1,183 when $n=0$. This uses the fresh opening point independently of the mask proposal. Its reuse across columns is allowed.

At column $j$ the upper center excluding T2 cells is
$$
 19264+1074+224\,1_{80\le j<272}+
 \begin{cases}
 14336 & 96\le j<120,\\
 4816 & j<240\text{ otherwise},\\
 0 & j\ge240 .
 \end{cases}
$$
The first case pays the full energy of that opening cell with zero deviation. The rounded centers $u$, fourth norms $w$, numbers of T2 cells $m$ and multipliers $k$ are as follows.

| Columns | $u$ | $w$ | $m$ | $k$ |
|---|---:|---:|---:|---:|
| 0–79 | 25,200 | 1,287 | 5 | 15 |
| 80–95 and 120–239 | 25,400 | 1,287 | 4 | 15 |
| 240–271 | 20,600 | 1,183 | 5 | 20 |
| 272–511 | 20,350 | 1,183 | 5 | 20 |
| 96–119 | 34,900 | 1,183 | 4 | 20 |

With $\lambda=47/50$ set
$$
 Q_j=\left\lceil(10^9\cdot33500+kw^4)/\lambda\right\rceil,\qquad
 L_j=10^9 R_+^2+k|Y|^4.
$$
Then $\mathbb E L_j\le\lambda Q_j$. No independence is needed between $R$ and $Y$. Both are computed on the same proposal.

## Selection and the shared tape

Use the [full-range one-cell construction](../slices/cost.md#prices) with the new rows and capacities. The cap 7,720 covers $R_+\le7520$. For actual cell energies $x_i$ let $W_j=\sum_i P_j(x_i)$ and $W=\sum_j W_j$. With $a=18/25$ and $b=7/2500$ the [11,121,291 integer checks](allowances.log) verify the scalar inequalities implying
$$
 C(E_j)\le W_j(a+bL_j/Q_j)
$$
on a pass. Here $C$ is the earlier signed rejection price. It is unrelated to the signed pair minimum.

Let $K=509440000000$, $\tau=(199/200)^{4096}$, $b'=(200/199)b$ and $p=(\Pr[J\land H\mid\text{prefix}]-\tau)_+$. Apply the [first-passing comparison](../score/argument.md#a-bound-at-each-prefix) to the nonnegative sum of penalties. This gives
$$
 (K-aW)p\le\lambda b'W.
$$
The factor $200/199$ accounts for L2 selection. The moment bounds concern a fresh proposal.

Image $(b,a')$ occupies eight columns $(3312+80b+8a'+d)\bmod512$ for $0\le d<8$, all in one row of the table. Define $T_{\rm price}$ by replacing each designated cell price in $W$ by its rounded grid mean clipped at 7,616. Keep the actual full price on the remaining cells up to energy 14,336. The sum of all rounded means is $496724611008$. For the 296 plan replace just the 32 means in columns 0 through 31 of block 29 by their actual prices. For the 126 plan use the [permitted local choices](../score/argument.md#a-test-using-fewer-actual-images).

On the price test and outside the designated cutoff and rank exceptions, $W\le M+\sum_i Z_i$ for budget $M$ and the earlier centered parts. In the [sixth-degree upper bound](../unseen/cost.md#a-tighter-scalar-inequality) set $g=K-aM$, $h=a/g$, $p_*=\lambda b'M/g$ and $c=\lambda b'K/(ag)$. The computation verifies $p_*\ge c/5$ and $0<c\le7/500$. Apply [convexity to each part](../unseen/cost.md#price-each-part-separately), with weights fixed before observing the tape. Remove unrelated restrictions from each nonnegative term before its own local comparison. No joint uniformity of all designated images is used.

With the previous weighted bounds $A_1,A_2,A_6$ for the parts, $n_d$ designated images, cutoff probability $p_{\rm cut}$ and $\rho=q/(q-99\cdot1280)$, the resulting allowance is
$$
 \frac{251}{250}\rho\left(p_*+chA_1+
 \frac54(ch^2 A_2+h^6 A_6)+8n_d p_{\rm cut}\right)
 +2^{-77}+\tau+4.2\cdot10^{-7}+10^{-6}+10^{-9}.
$$
[allowances.py](allowances.py) evaluates this with rational arithmetic. Rounding up to parts per million gives the table. A control with 296 designated images and budget 515 billion gives 10,015 parts per million even before the unknown event. The proof only changes the probability analysis.
