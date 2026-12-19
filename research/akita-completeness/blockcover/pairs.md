# Bounding a whole unresolved pair

## Use the fourth moment already required by eligibility

For one eligible prefix, expectation is over the original fresh L2 masks. For column $j$ write
$$
 t=(X+A)/1000,\qquad U=(X^2+2XA)/10^6,\qquad V=A^2/10^6.
$$
Use the [moment inputs](../pairmass/reduction.md#moment-inputs) and the [mixed estimates](../pairmass/shared.md#mixed-mask-terms) at the same column. The latter use only the norm gap between a nonconstant low character and up to three leading frequencies. The gaps $28000-12000$ and $30000-18000$ work also for repeated leading indices.

Let $u_0=336\cdot832$ and $v_0=(26.1)^2\cdot416$. Given the supports, $B_j$ is the constant part of $X^2$ and is at least $u_0$. The conditional mean of $A^2$ is at least $v_0$ because the cancelling terms already give that much and each remaining term has nonnegative real expectation. Thus $E[B_j A^2]\ge u_0 v_0$. Using $|E[(X^2-B_j)A^2]|\le1$ and $|E[XA^3]|\le100$, we have
$$
 EU\ge(u_0-3)/10^6,\qquad EV\ge v_0/10^6,\qquad
 E[UV]\ge(u_0v_0-201)/10^{12}.
$$
Since $U+V=t^2$, $Et^4\le1.21$ gives
$$
 \operatorname{Var}U+\operatorname{Var}V
 \le 1.21-\frac{(u_0-3)^2+v_0^2+2(u_0v_0-201)}{10^{12}}
 <.894 .
$$
For two columns apply $2|\operatorname{Cov}(P,Q)|\le\operatorname{Var}P+\operatorname{Var}Q$ separately to $U$ and $V$. At the prefix the two covariances $x_{jl}$ and $y_{jl}$ satisfy
$$
 |x_{jl}|+|y_{jl}|\le.894 .
$$
This applies even if every term of the pair is fully dependent. [varianceSum and pairCost](BlockCover.lean) prove the scalar steps. The [exact calculation](pairs.log) gives the intermediate variance bound.

## How to use the cap

Let $d_{jl}$ be the [remaining nonconstant charge](budget.md#applying-the-two-projection-estimates). The termwise estimate has $x_{jl}\le e_{jl}+d_{jl}$, where $e_{jl}\ge0$ collects the other upper bounds on that covariance before integrating. We can still use all previous estimates on $e_{jl}$. By [residualCap](BlockCover.lean),
$$
 x_{jl}+y_{jl}\le e_{jl}+\min(y_{jl}+d_{jl},.894).
$$
In particular the signed leading integral can be kept intact, setting
$$
 \Xi=\int_{R_2,G'}\frac1{N^2}\sum_{j\ne l}\frac{c_jc_l}{r}
       \min(d_{jl},.894-|y_{jl}|)\,d\Pr .
$$
For this stronger version use $x_{jl}\le.894-|y_{jl}|$ directly. A looser upper bound replaces the minimum by $.894\,{\bf1}_{d_{jl}>0}$. Thus the frequency of **column pairs** containing an unresolved term suffices, even when the sum of its coefficients is large.

Alternatively, mark any superset $\mathcal B$ of the unresolved unordered pairs on each prefix. Keep $y_{jl}$ only off $\mathcal B$ and pay $.894$ on $\mathcal B$. If the weight-normalized sum
$$
 \frac1{N^2}\left(\sum_{\substack{j\ne l\\\{j,l\}\notin\mathcal B}}c_jc_l y_{jl}
       +2\cdot.894\sum_{\{j,l\}\in\mathcal B}c_jc_l\right)
$$
is at most .000206 at every eligible prefix under consideration, the combined signed integral and remaining charge are nonpositive. This sufficient condition also works after integration against the actual $1/r$ in place of the pointwise comparison. A single unordered pair costs at most $2\cdot.894\cdot.80202795^2/512^2<4.388$ ppm **before** division by $r$. For instance, 24 unresolved pairs can coexist with 100 ppm from the remaining leading covariances. These are allowances, with no claim about observed counts.

## Seventy tests on the initial draw

A coarser condition needs no setup values. Consider a passing prospective L0 draw with the independent opening coins. For offsets $J$ and marked $y$ as in [the five late windows](windows.md#local-information), accept this marked set if either of the following holds.

* The fixed root meets the dimension test in a late window, giving $D$.
* In one early window $b=16,\ldots,22$ the target row $8b-124+y$ of $S_1$ lies outside the span of the other rows $8b-124+z$ for $z\in J\setminus\{y\}$. Test both fields for $|J|<4$ and either field for $|J|=4$.

The [early rows](../localspan/proof.md#inputs) are fixed before the tape. On the second alternative the same linear variation as in the late proof gives full word rank in this block, so $H$ holds. The early test has no conditioning on any $T_0$ values. It can be conservative for terms whose word projections are full even when whole rows are dependent.

For column $j$ let $L_i=171j\bmod512+512i$ denote its two physical low cells, with the modulus taken before addition, and let $A_i$ be the same cells at $j-1$ cyclically. There are seven possible cell sets for one term of $F_j$,
$$
 \{L_0\},\quad\{L_1\},\quad\{L_0,L_1\},\quad
 \{L_i,A_k\}\quad(i,k=0,1).
$$
For a pair of columns form all 49 combinations. Take $J$ to be the set of offsets $y(r)=\lfloor(r+64)/128\rfloor$ of the union. Mark each low cell that is disjoint from the leading cells of **both** columns, then map the marks to their offsets. Physical equality must be checked before mapping. At least one mark exists by [the target argument](../lowrankcost/collision.md#one-target-per-term). Flag the unordered pair if **some** combination lacks an accepted mark. Call the flag $K_{jl}$. Set all flags to zero on a failing L0 proposal. Any actual unresolved pair on the reached law must be flagged on its initial selected draw because it has a term with neither $D$ nor $H$.

The two offsets $y(L_0),y(A_0)$ determine the other two by adding four. They take ten values as a pair. Between distinct columns, a low and a leading cell can coincide only for cyclic neighbors with the same cell index. For neighbors keep the order $l=j+1\bmod512$. For other pairs sort the two column types. These data determine the entire list of marked sets tested above. [Enumeration](pairs.py) assigns the 130,816 unordered pairs to 70 classes using 810 distinct marked tests in total. It checks a physical representative of every class against the symbolic construction. The reduction concerns this sufficient test. The actual phase and word ranks can differ inside a class.

There is a small refinement of the [global rank criterion](windows.md#why-all-five-failures-require-at-least-153-missing-dimensions). For each of the 49 combinations use the largest required deficit among its marked offsets. Minimize over the actual combinations in the 70 classes. The respective minima for $|J|=1,2,3,4$ are [202, 177, 154 and 155](pairs.log). Thus combined rank at least **1,895** rules out a missing $D$ for these $F_jF_l$ terms. The 1,896 criterion covers even abstract marked sets that need not occur. Both criteria allow the [common tiny exception](windows.md#an-entropy-count-in-one-window) for the actual projection after drawing the tape.

## Two sufficient probabilities

Define $f=2\sum_{j<l}K_{jl}/512^2$ on a single initial draw, with the opening coins, and write $\Pr_0,E_0$ for this unselected law. Using $c_jc_l/r\le6.5$ and $\bar c^2/r\le(4\cdot10^6/71710402)/(1100/11063)<.562$ on $G'$, dropping all unrelated restrictions and applying the earlier selection comparison once gives
$$
 \Xi\le .894\cdot1.009\, E_0\!\left[\min\{6.5f,\ .562\,{\bf1}_{f>0}\}\right].
$$
Either of the following would therefore suffice for the 1.1599 ppm charge while retaining the full signed leading integral.

| Initial quantity | Sufficient upper bound |
|---|---:|
| $E_0 f$ | $197\cdot10^{-9}$ |
| $\Pr_0[f>0]$ | $2.28\cdot10^{-6}$ |

The [two price lemmas](BlockCover.lean) and [exact rational checks](pairs.log) verify these implications. The bounds concern different events from the old per-term coefficient test. For a root that always fails this coarse test, the later $S,G,H,W$ and direct cancellation checks can still remove all charges. In particular a high probability of a flag does not imply that an honest proof is rejected.
