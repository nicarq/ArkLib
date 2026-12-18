# The remaining prefix statistic

## Experiment and conclusion

Keep the [fixed admitted input, ordinary query and shared setup](../score/argument.md#the-event). Let $I$ be arrival at the L2 search, $J$ arrival at L3 and $H$ exhaustion of all 4,096 L3 coefficient proposals. The quantities below bound $\Pr[J\land H]$. All other ways of failing, including later folds, need separate treatment.

Use one plan throughout. In the table add the last column to the probability of $I$ and the indicated exception. All costs are in integer price units. The first line works for **every** fixed admitted root. The 1% reference is a diagnostic for L3 alone.

| Designated images | Scope | Actual T2 images used in the test | Exception | Additive probability |
|---:|---|---:|---|---:|
| 126 | General | 174 | $T+D>400000000000$ | 0.005112 |
| 296 | [Spanning class](../response/prices.md#the-spanning-class) | 4 | $T+D>400000000000$ | 0.005128 |
| 296 | Same, using the maximum at four images | 0 | $D>2141556560$ | 0.009927 |
| 300 | [Earlier restricted classes](../unseen/argument.md#claim-and-scope) | 0 | $D>23588061040$ | 0.005130 |

These exceptions use the actual retained energy all the way to its maximum. The separate cutoff on retained cells in the [earlier calculation](../unseen/cost.md) is gone. There is still a cutoff on **designated** cells whose probability is already in the displayed additive terms. [prices_full.log](prices_full.log) gives other tradeoffs. In particular the general plan permits 500 billion for an additive 0.009478, leaving 522 parts per million for its exception.

## Prices

At column $j$, take $u,v,w$ from the [existing source calculation](../score/digits.md), before the L2 draw. At most 224 weighted units of digits of magnitude at most eight give a packed T2 cell energy $x\le14336$. Let the center, fourth-root reference, number of priced cells and power coefficient be as follows. Every row uses $v_*=33000$.

| Column | $u_*$ | $w_*$ | $m$ | $k$ |
|---|---:|---:|---:|---:|
| 0–79 | 24,750 | 1,220 | 5 | 16 |
| 80–239 | 24,950 | 1,220 | 4 | 16 |
| 240–271 | 20,150 | 1,100 | 5 | 20 |
| 272–511 | 19,900 | 1,100 | 5 | 20 |
| 0–31 in the maximum plan only | 39,100 | 1,220 | 4 | 16 |

For the maximum plan (called "blind" in the numerical record) the first four images of block 29 occupy one cell each in columns 0–31, since $(3312+80\cdot29)\bmod512=0$. Remove those 32 cells and add 14,336 to $u$ in each such column before using the last line. This step makes no distributional assumption about those images.

Set $Q=10^9v_*+kw_*^4$. Define $Q'_j$ as the smaller available bound among
$$
 10^9v+k(w+(u-u_*)_+)^4,\qquad
 10^9v^++k(w+(u-200-u_*)_+)^4.
$$
Use the second term only when justified by a [parity bound](support.md#the-parity-correction). The ordinary deterministic choice here uses $F=129793$ on passing pairs. If the test fails, keep the first term. For a stochastic alternative use $F=134000$ throughout and add the [single parity exception](collisions.md#claim) to the displayed probability. Denote the latter charge by $D^{134}$ when specifying that choice. All these bounds use the triangle inequality for the excess center. The same selection of a bound fixes the nonnegative random penalty $L_j=10^9R_j^2+k(|Y_j|+h_j)^4$ with the chosen remainder and excess center $h_j$. Its prospective expectation is at most $Q'_j$.

Let $C$ be the [new column price](support.md#exact-comparison-for-the-signed-tail), $a=18/25$ and $b=7/2500$. The [construction](prices_full.py) uses the earlier [convex majorant argument](../score/argument.md#a-price-that-respects-the-physical-column) with remainder cap 7,720. For $s$ the sum of the $m$ priced energies, take the upper center $u_*+z+50$ on $z\le s\le z+50$ for multiples of 50. At each price step from that point onward, use the least integer gap $g$ and a certified lower bound on
$$
    \min_{0\le y\le\min(g,7720)} 10^9y^2+k(g-y)^4.
$$
The derivative brackets the minimizer between consecutive integers or at the upper boundary. Evaluate the square at the lower bracket and the fourth power at the upper. The first step at or above 142,500 covers all larger energies at constant price. The resulting one-cell prices $P$ obey, with $W_j=\sum_i P(x_i)$,
$$
   C(E_j)\le W_j(a+bL_j/Q)
$$
on a pass. [verify](prices_full.py) recomputes a lower convex hull from the **rounded** one-cell prices. If that hull is $G$, then $W_j\ge mG(s/m)\ge mG(z/m)$. Checking this lower bound against all required steps gives 11,073,984 integer inequalities.

## Charging the source

Let $d_j=(Q'_j/Q-1)_+$. Sum $\lceil d_j U_i\rceil$ over the priced cells to obtain $D$, using $U_i=P(7616)$ on designated cells and the actual price on retained cells. Let $W=\sum_j W_j$ and $T$ be the sum with designated prices replaced by their rounded means on the clipped grid. Use the earlier [local choice rules](../score/argument.md#a-test-using-fewer-actual-images). In particular, a designated position cannot be chosen by its eventual price. Away from the designated exceptions, $\sum_j W_jQ'_j/Q\le W+D$. Per-cell ceilings avoid any assumption about which retained cells have high energy.

Let $K=509440000000$, $b'=(200/199)b$, $\tau=(199/200)^{4096}$ and $p=(\Pr[J\land H\mid\text{prefix}]-\tau)_+$. By the [preselection argument](../score/argument.md#a-bound-at-each-prefix),
$$
       (K-aW)p \le b'\sum_j W_j Q'_j/Q \le b'(W+D).
$$
The first inequality also holds for $K-aW\le0$. [The six direct bounds](examples.log) use the first inequality with all actual prices and positive denominators. No image comparison is needed for that direct calculation.

For averaging one may upper bound the cost by $W+D$ in both positions. Alternatively take $\ell=0.009$ and $\theta=7000/23119$. When $p\ge\ell$ we have $\theta(ap+b')\ge b'$, so
$$
     (K-a(W+\theta D))p\le b'(W+\theta D).
$$
Below $\ell$ use the floor directly. See [chargeCell, floorDiscount and weightedPrice](Slices.lean).

On $T+D\le M$ the full cost is bounded by $M+\sum_i Z_i$ for the earlier centered, clipped designated parts $Z_i$. The [sixth-degree majorant and shared-setup averaging proof](../unseen/cost.md#price-each-part-separately) apply with these prices and the same local hypotheses. In the maximum plan use 29 ten-image parts and one six-image part. Its special cell type depends only on the column. Each group of eight cells stays in one band. Compute weights from the maximum second moments before observing the source. Average each nonnegative term separately, with density $q/(q-99\cdot1280)$, first-passing factor $251/250$, designated cutoff included and the earlier rank reservation $2^{-77}$. This is why other parts can share the setup. The maximum plan has $T=502858443440$ and uses $M=505000000000$. The 300 plan has $T=376411938960$. Both tests are functions of the source alone.

For example, for a periodic input with the [four nonzero anchors and rank hypotheses](../unseen/argument.md#claim-and-scope), the [setup comparison](collisions.md) and the last row imply
$$
  \Pr[J\land H]\le
  \Pr[I\land D^{134}>23588061040]+0.005130+6.49\cdot10^{-12}.
$$
The residual event still involves the source moments. Its probability is unknown.

## An alternative target in sixth norm

For the three ordinary plans let $M_0=376411938960$. Use $\theta=1$, $G=I$ without a floor. With the floor above one may take $G=I\land\neg A_0$ for any [valid earlier conditional test](../score/argument.md#retaining-a-previous-conditional-bound) $A_0$ giving at most $\ell$. The empty $A_0$ is allowed. Define
$$
   Y=1_G\min(300\cdot10^9,(T+\theta D-M_0)_+).
$$
Zero on unreached prefixes is part of this definition. These are sufficient inputs for L3 exhaustion below 1% using the deterministic parity test. They are **open** estimates under the honest-prefix law.

| Images | Floor | Upper bound needed on $\|Y\|_6$ in billions | Weight $s$ | Result if it holds, ppm |
|---:|---|---:|---:|---:|
| 126 | No | 99 | 0.89 | 9,907 |
| 296 | No | 92 | 0.81 | 9,995 |
| 300 | No | 91 | 0.80 | 9,984 |
| 126 | Yes | 66 | 0.85 | 9,986 |
| 296 | Yes | 58 | 0.73 | 9,986 |
| 300 | Yes | 57 | 0.72 | 9,985 |

Use the [earlier weighted polynomial](../unseen/cost.md#charge-exceptional-prefixes-directly) at $M_0$ with $Y$ as the extra part of weight $s$. For the other parts scale all weights by $1-s$. Use $h=a/(K-aM_0)$. When clipping activates, the extra term alone pays at least one because $s\frac54(h\cdot300\cdot10^9/s)^6\ge1$ for all six choices. The lower-degree part of that polynomial is nonnegative ($p_*\ge c/5$ or the floor version), as are the other weighted polynomials. Thus clipping preserves the bound even where the uncapped cost is much larger. Otherwise the previous Jensen argument applies directly. Only the first, second and sixth moments of this extra part are used. In particular the final row follows from the stronger sufficient condition $\|1_I D\|_6\le188\cdot10^9$, since $188\theta\le57$. No separate probability estimate for retained cutoffs is needed in any row.
