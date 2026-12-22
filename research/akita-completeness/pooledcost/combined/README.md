# Paying for the remaining images in their own columns

Fix any admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Keep the direct [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), all shared labels, six base-eight slots, proposal laws, stops and first successes. Let $H_3$ mean reaching L3 and exhausting all 4,096 proposals. Use no rank or support hypothesis.

We add **26 tests** to the [135 proposal inequalities](../proposal/README.md) with **no increase in their joint bound of .000483687**. We also bound the remaining probability using only the masks and earlier history, before drawing the L2 point. The unrestricted goal of .004 remains open.

## What to measure

Use the same [physical low, carried middle and high pairs](../separate/prices.md#two-measured-quantities) and the [102 remaining images](../bridge/README.md#what-to-measure). The 198 assignments are fixed from the request. For a column j of class i let $U_j$ be the indices of the remaining images contributing to that column. An energy below its reference value can offset a larger energy in the same column. Put
$$
 Z'_j=L_j+M_j+H_j-19264+\sum_{v\in U_j}(e_{jv}-4816),\qquad
 Z_j=Z'_j+1_{\{i<2\}}(O_j-4816).
$$
The same image may be paired with different response energies in each of its eight columns. The first variable uses only the masks and earlier data. Use the [extended pair convention](../balanced/opening.md#physical-columns) through a failed decomposition, with high zero on an invalid decomposition. The second variable is needed only on a pass. For a vector X define
$$
 T_{d,s}(X)=\left(\frac1{512}\sum_j (X_j-s)_+^d\right)^{1/d}.
$$

Let G be a passing proposal that satisfies **any** of the 135 earlier inequalities at $c=.250$ or has $T_{d,s}(Z)$ at most the corresponding radius in [the new table](columns_paid.log). For example, $T_{4,3000}(Z)\le5038$, $T_{6,0}(Z)\le8197$ or $T_{8,0}(Z)\le8457$ suffices. The [column comparison](columns.md) proves
$$
 \Pr[H_3\cap G]\le.000483687.
$$
Here G is measured on the selected L2 proposal. For another listed c, retain its original joint price and use the radii on its own line. Ignore any zero entries.

## The remaining probability

For the raw law use a single draw at L0 and L1 with their stops, followed at L2 by one common tuple of 30 masks. Write D for the probability over the single common L2 point of passing and missing G, at that history and tuple. Put all terms below equal to zero on earlier stops. With radii r from the table set
$$
 M=\min\left\{D,\ \min_{d,s}\left(T_{d,s}(Z')/r_{d,s}\right)^d\right\}.
$$
The [point calculation](point.md) gives
$$
 \Pr[H_3]\le.000483687+\frac{1000421}{995000}\mathbb E_{\rm raw} M.
$$
Thus **$\mathbb E_{\rm raw} M\le.003497259$ would suffice**. This is a target. Each of the twelve terms also gives a sufficient condition alone, without D or any opening point in the measurement.

| Power d | Shift s | Radius r | Sufficient raw norm |
|---:|---:|---:|---:|
| 4 | 0 | 6072 | 1476 |
| 4 | 2000 | 5116 | 1244 |
| 4 | 3000 | 4746 | 1154 |
| 4 | 3500 | 4348 | 1057 |
| 4 | 4000 | 3460 | 841 |
| 6 | 0 | 7907 | 3080 |
| 6 | 1500 | 6476 | 2523 |
| 6 | 2000 | 5928 | 2309 |
| 6 | 3000 | 4474 | 1743 |
| 8 | 0 | 7994 | 3942 |
| 8 | 1000 | 6883 | 3394 |
| 8 | 2000 | 5464 | 2694 |

The last column concerns **one independent uniform column j** on the raw draw. The norm is $\|(Z'_j-s)_+\|_d$, taken over both j and the entire raw draw. That column uses the physical values at the same addresses. For example, the eighth norm of the positive part of $Z'_j$ at most 3,942 would suffice. No such bound has been proved here.

For d equal to four the [high-pair bound](../highpair/proof.md) can remove H as well. Write $D'_j=Z'_j-H_j$. For any center $a\le s$ from [the high table](../highpair/curve.csv), the fourth norm is at most
$$
 \|(D'_j-(s-a))_+\|_4 + \|(H_j-a)_+\|_4 .
$$
This follows from the positive part inequality and Minkowski on the same raw law. For instance at $s=a=2000$ the second term is at most 162, so $\|(D'_j)_+\|_4\le1082$ would suffice. At $s=4000$ and $a=900$ a condition on $\|(D'_j-3100)_+\|_4$ of at most 508 suffices using 332.684 on the high term.

## Checking the result

[columns_paid.py](columns_paid.py) uses the [sampling prices](../population/prices.md) on the measured columns. [prior.py](prior.py) computes [the twelve bounds](prior.log) over seven intervals. The [rates](rates.txt) are only candidates. All radii are checked with integer powers and rational upper and lower bounds. [RetryIntervals.endpoints and combine](../pool/modules/RetryIntervals.lean) verify the log interpolation and minimum under their endpoint and price hypotheses. The physical application, comparison of opening blocks and arithmetic checks remain outside Lean. Run `bash pooledcost/check.sh --kernel` at the [research root](../../README.md).
