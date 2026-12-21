# Using the actual remainder of each high pair

Fix any admitted request and ordinary query before the ideal setup. Use the 73,231-byte plan, the original shared tape, the original stops and the original first-success rule of [historymass/README.md](../../historymass/README.md). Let $D$ be the original charge of [residualrank/response.md](../../residualrank/response.md). All assertions below are under the prior sampler, packing, moment and opening comparisons cited here.

Write $Y_j=L_j+M_j$ as in [fourword/residual/README.md](README.md). The two cells in each pair use the actual shared L2 masks, with balanced low and carried-middle residues extended through stops. Put $Y_{\max}=\max_j Y_j$. Let $E$ require the raw path through L1 to reach an enabled L2 prefix with nonzero multiplier, then take **one** unselected L2 mask set. Paths that stop earlier have zero contribution. A consequence of the calculation below is
$$
 10^9\mathbb E[1_{R_2}D]\le 3+12\,415\,777\,081\,\Pr_{\rm raw}[E,\ Y_{\max}>16971]. \tag{1}
$$
Keeping only the earlier four-word opening exception and deterministic bounds for the high inputs gives the same inequality at threshold **16496**. Neither statement restricts the input, its image energies or its image ranks. The thresholds enter the probability estimate only. The prover performs no extra test.

A smaller event in (1) uses a weighted average of 512 prices specified below and includes the neighboring digit energies. A raw probability of at most 8,078 parts per billion suffices for the response term alone. This probability bound is still open. In particular the maximum test is loose for dense inputs. The weighted version can admit columns above the displayed thresholds.

At any reached S2 prefix call a channel $p$ active if any of its 30 input vectors is nonzero. Suppose all indices $(3p+d)\bmod512$ over active $p$ and $d=0,1$ are distinct. Then **$D=0$ at this prefix**, regardless of image fees and high input energies. There is at most one active low or middle cell per column, so $Y_{\max}\le14336$ for every mask. Also at most 256 channels are active. Every S2 block therefore has a zero vertex. By the constant-coordinate argument of [pointcost/all_openings.md](../../pointcost/all_openings.md), any constant scalar in that block equals its value at the zero vertex, hence vanishes. The four-word comparison thus applies with no opening exception here. The deterministic line below gives a conditional mean under 1480 ppm and the credit covers it. This removes both numerical hypotheses from the layout example in [fourword/residual/README.md](README.md). It gives no estimate of that layout's frequency.

## The high pair sees two neighboring columns

Fix the entire reached L2 prefix. All expectations in this section use the raw mask law at this prefix. Use $U_j,R_j,Q_j$ from [pairenergy/spectrum.md](../../pairenergy/spectrum.md) and [mixedcost/README.md](../../mixedcost/README.md). They are the total energy of the 60 input cells, the norm of their summed negacyclic autocorrelation and the weighted energy of the high pair's raw integer responses. Define
$$
 X_j=\frac{3}{126976}(Q_j-\mathbb E Q_j),\qquad a_j=0.00014 R_j.
$$
The mean and moment bounds of [mixedcost/README.md](../../mixedcost/README.md), sections on high moments and the combined high form, give
$$
 \mathbb E Q_j\le54.408U_j,\qquad
 \|X_j\|_4\le k_j=\tfrac{189}{155}(1.774a_j+11),\qquad
 \|X_j\|_2\le s_j=\tfrac{189}{155}\sqrt{a_j^2+121}.
$$
The factor $189/155$ is the ratio of the two quadratic scales. This $s_j$ denotes a norm bound only, distinct from the image sum in the earlier price calculation. Upper bounds on $U_j,k_j,s_j$ may replace them. The centering always uses the true mean.

In column $j$, the high digit comes from the same two vectors as the low pair at $j-2$ and the carried-middle pair at $j-1$, with indices modulo 512. Indeed each physical channel $p$ contributes to $3p+d$ on plane $d$. For a passing high pair of energy $H_j$, the weighted Euclidean triangle inequality for $256d=z-x-16y$ gives
$$
 256\sqrt{H_j}\le \sqrt{Q_j}+r_j,
 \qquad r_j=\sqrt{L_{j-2}}+16\sqrt{M_{j-1}} .
$$
The exact weighted norm of $x+16y$ on these same sites may replace $r_j$. The scalar inequality from [highcost/high.md](../../highcost/high.md) also gives $126976H_j\le 3Q_j+448\cdot83776$. Both hold for $H_j=0$ on an invalid decomposition.

Set $N_j=Y_j+H_j$ and let $v=\lceil N_j/50\rceil$. For each candidate bin $v$ put
$$
 u_v=(50v-49-Y_j)_+,\quad
 z_j(v)=\frac{\max\{126976u_v-448\cdot83776,\ 3(256\sqrt{u_v}-r_j)_+^2\}-3\cdot54.408U_j}{126976}.
 \tag{2}
$$
At the actual bin $u_v\le H_j$ and therefore $X_j\ge z_j(v)$. In particular (2) can be negative. Only bins $0\le v\le\lceil(Y_j+28672)/50\rceil$ need consideration. This upper limit follows from the high digit range. It matters for the large price bins.

## A signed polynomial and an upper bound for the pooled price

Use the four-word diagonal table $q_j(50v)$ just before equation (5) of [fourword/residual/README.md](README.md), in the column's band, cap and subset size. Put $p_j(v)=10^6 q_j(50v)$. The scalar alternative uses subset size one at full cap 14336 everywhere. The hinge of an average is bounded by the average of the hinges. This reduces the equal-subset curve to the size-one curve. Increasing the cap only adds options to the tariff maximum. Off the common opening exception the prior comparison gives
$$
 \frac{10^6}{V}\mathbb E_{\rm point}P\le
 \min\{C_V,\sum_j w_j p_j(\lceil N_j/50\rceil)\},\quad
 C_V=10^6(S/V-3/5),\quad w_j=W_j/V.
$$
This conditional inequality precedes averaging over masks. It includes the original cap and drops stops only against nonnegative bounds. No new independence assumption on openings or masks enters.

Take $a,b,t\ge0$ fixed at the prefix, separately for each column if desired. Use the nonnegative polynomial
$$
 g(x)=a(x^4+4t^3x+3t^4)+b(x+t)^2.
$$
The factorization $g(x)=(x+t)^2[a((x-t)^2+2t^2)+b]$ gives its minimum zero at $-t$. Its derivative is nonnegative above $-t$. Because $X_j$ is centered, the linear term integrates to zero. In particular
$$
 \mathbb E g(X_j/1000)\le m_j=
 a[(k_j/1000)^4+3t^4]+b[(s_j/1000)^2+t^2].
$$
For a raw low and middle draw set
$$
 f_j=\max\left(0,\ \max_{0\le v\le\lceil(Y_j+28672)/50\rceil}
       [p_j(v)-g(\max\{-t,z_j(v)/1000\})]\right).
$$
By (2) this has $p_j(\lceil N_j/50\rceil)\le f_j+g(X_j/1000)$ on the very same draw. Define
$$
 A=\min(C_V,\sum_jw_j f_j),\qquad B=\sum_j w_j m_j,\qquad T'=A+B.\tag{3}
$$
Capping the first sum is valid because the omitted polynomial is nonnegative. It follows that $10^6\mathbb E_{\rm proposal}P/V\le \mathbb E_m T'$. Moving the positive part inside the conditional average by Jensen yields
$$
 10^9\mathbb E[1_{R_2}D]\le3+20799\,\mathbb E_{\rm raw}[1_E(T'-1480)_+].\tag{4}
$$
The constants and early selection factor are those of the earlier four-word test. One may set $T'=0$ before reach or on a disabled or zero-multiplier branch. Choose each polynomial and budget from the setup and passing candidate values **before** the L2 mask draw. The [selection argument](README.md#one-raw-trajectory) does not use rejected proposals or condition on earlier nonce counters.

There is a separate probability bound with the same $T'$. At an enabled prefix write $p=\Pr_m[T'>1480]$. If $B\le1480$, then $(T'-1480)_+\le C_V 1_{T'>1480}$. Otherwise $p=1$ and the original proposal cap gives the same upper bound after expectation. In either case
$$
 D\le(\gamma m(x_D)/g_{\rm gap})(S-3V/5)p .
$$
Use $V\ge7726610880$, $m(x_D)\le5$, $g_{\rm gap}=S-(3/5)509958579976$, $S=512\cdot10^9$, $\gamma=200/199$. Transfer the nonnegative integrand by the earlier factor $1.003291$. This proves (1) with the smaller event $T'>1480$. Capping $T'$ at $C_V$ after adding $B$ would in general require a stronger argument.

## Two universal numerical choices

Use $p(v)$ equal to the maximum over the four full-range, one-column prices. It dominates every permitted column in this argument. If $Y_{\max}\le y$, one can bound every $f_j$ by using $Y_j=y$ and $r_j=17\sqrt y$. Both substitutions lower (2) and can only enlarge the range or the maximum. The exact check rounds square roots outward at scale 4096, rounds $1000 z_j(v)$ down to an integer, and rounds prices up to a millionth of a part per million. The finite maximum remains an upper bound.

| Input comparison | $U$ | $R$ | $k$ | $s$ | $a$ | $b$ | $t$ | $y$ | Upper $f+m$ in ppm |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Deterministic | 860160 | 6180000 | 1885 | 1056 | 20 | 405 | 0.94 | 16496 | 1479.500800 |
| Earlier T1 marginals | 694488 | 4425000 | 1354 | 756 | 31 | 460 | 1.08 | 16971 | 1475.448804 |

The next integer in each case exceeds 1480 for this particular rounded estimate. The exact optimal thresholds are unknown. Either line proves its maximum-event version of (1) because $T'\le1480$ throughout that event's complement on the good set. For the weighted event apply the same constants in (3), substituting the actual $Y_j,r_j$ and the more precise column prices before taking the maximum. The new event remains contained in the maximum event.

For the first line use the deterministic cell bounds $14336,103000$ of [highcost/high.md](../../highcost/high.md). For the second use the 13,888 cells at positions $[15808,29696)$ covered by the earlier T1 marginal comparison in that note. Each high input pair contains at least 27 of them by the indexing in [pairenergy/spectrum.md](../../pairenergy/spectrum.md). On the common good T1 set, the selected cost of any one such cell having energy above 8200 is at most $343\cdot10^{-18}$ by the digit CDF and density $201/200$. The selected cost of its autocorrelation norm exceeding 38000 is at most $451\cdot10^{-18}$ by the one-cell order-44 spectral moment there. Zero cells satisfy both bounds. A union bound and the norm triangle inequality give
$$
 U\le33\cdot14336+27\cdot8200,\qquad R\le33\cdot103000+27\cdot38000
$$
except on the stated union and the prior T1 exceptional mass at most $(251/250)218\cdot2^{-289}$. This comparison averages each marginal separately without conditioning it on the other good events.

Charge the T1 exceptions at $5\gamma S/g_{\rm gap}$. Using the unrounded moment and digit counts, their contribution is below 0.137542 ppb. The shared opening exception costs below 2.524454 ppb by the physical floor calculation in [fourword/residual/README.md](README.md). The sum is below 3 ppb. Dropping the good-set indicators when transferring the nonnegative final statistic therefore gives (1) and (4) also for the second choice.

## A variant that never increases the previous raw test

This variant keeps the raw trajectory and is pointwise bounded by $T$ of equation (2) in [fourword/residual/README.md](README.md). It uses the same cap and size as that equation. Both estimates apply even when the previous fourth-power relaxation is very large.

Use the exact $U_j$ and set
$$
 k=14+0.002424U_j,\quad d=(0.001286U_j-104)_+,\quad
 b=480k/(k+d),\quad K=1480\cdot1580^3/1600^4.
$$
Suppress $j$ in these constants. Use any known $k'\le k$ with $\|X_j\|_4\le k'$. One can take $k'=k$ or the smaller of $k$ and the earlier autocorrelation bound. Indeed $R_j\le8U_j$ proves the upper bound $k$ directly. In (3) replace $m_j,f_j$ by
$$
 m_j=K(k')^4/b^3,\qquad
 f_j=\max_{0\le v\le\lceil(Y_j+28672)/50\rceil}
       [p_j(v)-K z_j(v)_+^4/b^3].
$$
The maximum is nonnegative by bin zero. The same proof applies with the nonnegative penalty $K(X_j)_+^4/b^3$.

For every bin, the scalar part of (2) implies
$$
 50v-49-19664\le Y_j-19264+d+z_j(v).
$$
Indeed $z_j(v)\ge u_v-296-0.001286 U_j$. This remains true after rounding $1000z_j(v)$ downward since $448\cdot83776/126976+0.001<296$. Use the previous quote certificate $p_j(v)\le\delta_j+1480((50v-49-19664)_+/1600)^4$. By convexity of the fourth power with widths $1100,480-b,b$ summing to 1580, this gives
$$
 f_j\le \delta_j+K\left(\frac{(Y_j-19264)_+^4}{1100^3}
                  +\frac{d^4}{(480-b)^3}\right).
$$
When $d=0$, delete its term and width. By the choice of $b$,
$$
 \frac{d^4}{(480-b)^3}+\frac{k^4}{b^3}=\frac{(d+k)^4}{480^3}.
$$
Thus $T'\le T$ on every raw trajectory after summing with the original weights. The same holds against the earlier low and middle variant that caps its stochastic part first, since the displacement of the deterministic $d$ part into the first term can only reduce that cap. The signed polynomial choices in the preceding table are separate estimates. Taking a minimum of the two raw estimates after the draw is unjustified.

An extra simplification is valid before the draw. For any fixed **nonnegative** penalty function with a valid prefix upper mean, the minimum of the column price curves across all applicable certificates is safe at the same bin if each comparison bounds that same column pointwise. The four-word subset comparison is an aggregate comparison. Mixing its price curves column by column generally has no such guarantee. To combine aggregate alternatives, first bound the entire block for each alternative on the same mask and with the same penalties, then minimize their bounds as a block.

## Verification and limitations

Run `bash ../check.sh --kernel` here. [The primary envelope calculation](envelope.py) and [a second exact check](check_envelope.py) reconstruct the two thresholds. The latter uses the factored polynomial, an independent raw moment recurrence and direct digit counts. Its [log](check_envelope.log) includes the next integer in each case.

The first script imports the previous price generator and moment formulas. It checks the digest, all 4,096 balanced digit triples, the 50 price rows used here at 1,722 bins each, the one-column formula against a direct hinge average, both integer thresholds and their successors, both sets of norm constants and both exceptional charges. See [the calculation log](envelope.log).

[The capture check](capture_check.py) computes autocorrelation norms by integer polynomial multiplication at base $2^{24}$ modulo $2^{3072}+1$. Each lag coefficient has absolute value at most $60\cdot14336<2^{23}$, so centered extraction is unique. It checks individual lag sums directly at three channel pairs per prefix. It verifies all twelve capture hashes, checks the earlier $T$ ceilings, and verifies the pointwise comparison in each of the 6,144 columns. In [capture.log](capture.log) the largest old ceiling was 798 ppm, the largest new ceiling with $k'=k$ was 292 ppm, and using autocorrelation reduced the largest ceiling to 71 ppm. These are arithmetic checks on those captures. They give no estimate of the raw probabilities or expectations.

The sampler correspondence and preceding moment and physical comparisons remain written hypotheses. The new estimates leave the actual low and carried-middle distribution and both image residuals open.
