# A complete L3 estimate on one signed input

For [the four-shift root and zero ordinary query](../middlecost/openings.md#exact-input) fixed before the [honest ideal shared setup](../directl3/argument.md#experiment-and-target),
$$
 \boxed{\Pr[H_3]\le 0.002429921,\qquad
         \mathbb E[1_{R_2}D]\le 33\cdot10^{-9}.}
$$
Here $H_3$ is reaching L3 and exhausting its 4,096 coefficient tries. $R_2$ denotes reaching the L2 search. The [original response charge D](../residualrank/response.md) uses the actual positive part after the raw mean and the original image allowances. The exhaustion bound already includes the response. Both estimates use the corrected [73,231-byte plan](../refs/schedule-catalog.tsv#L94) with the same prover, caps and retry counts. They concern this fixed input and the ideal law. Other inputs, later stages and conditioning on particular transcripts require separate estimates.

## Image costs on the prefix

On [blocks 0 through 28](repair.md) use all ten physical outputs jointly within each block. On [block 29](tail.md) use each of the ten outputs separately. Each uniform word supplies eight base-16 digits. Thus a group supplies $8\cdot10$ or 8 small cells. Use each comparison only for nonnegative functions of its own group, dropping other restrictions first. Let $G_*$ be the reached prefixes satisfying all of these comparisons and the [response tests](../jointcost/README.md). The exception costs appear below. All expectations over reached prefixes use their original masses. Extend quantities by zero off their indicated events.

Write $S,\alpha,\beta_0,\gamma,M,g,V,W_j,P$ as in the [response definition](../residualrank/response.md). The cell price in band i is $p_i(e)$ on energy e, as in [the image price construction](../collective/README.md#charging-the-160-images-together). In column j there are $m_i$ cells and $W_j\le\sum_{r=1}^{m_i}p_i(e_{jr})$. The cell in position $l=0,\ldots,2399$ lies at $j=(3312+l)\bmod512$.

Enlarge each group to independent digits uniform on $[-8,7]$, paying
$$
     1.003291(2^{32}/q)^{1280}\le d=201/200
$$
including early selection. The 128 logical weights per cell are 32 ones and 96 twos by [packing](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). Center each cell price at its rounded-up grid mean $\mu_i$. These centers sum to $509242680720\le M$. Define
$$
  x=\alpha(V-M)/g,\qquad B=\min(4/5,1_{G_*}x_+).
$$
For every even $s=2,4,\ldots,24$ we have
$$
 \|1_{G_*}x_+\|_s\le
 a_s=\frac{\alpha}{g}\sum_{\rm groups}
   \left(d\,\mathbb E_{\rm grid}
    \left(\sum_{\rm cells\ in\ group}(p_i(e)-\mu_i)\right)^s
    \right)^{1/s},
$$
with upward rounding allowed. Indeed the sum of centered prices across groups bounds $V-M$ from above. Take absolute values group by group, use the triangle inequality in the reached norm, then apply each nonnegative comparison. [The calculation](quote.py) rounds absolute single-cell central moments upward and uses the binomial expansion on the grid. This comparison needs no independence between the 39 groups.

Markov gives $\Pr[G_*,x>4/5]<49\cdot10^{-16}$. At decreasing quantile rank $p>0$, B is at most $\min(4/5,\min_s a_s p^{-1/s})$. For a cell price on $G_*$ use the smallest energy e satisfying $\Pr_{\rm grid}(E>e)\le p/d$, then take $p_i(e)$. Both are upper comparisons away from jump points, which have zero measure. Take the left endpoint on each [probability interval](../highcost/high.py) through mass one and the deterministic maxima on the first $2^{-60}$.

## Two charges and their denominators

Use $B$ above for exhaustion. For the response take [the upper comparison $B_D$](credit.md) using the original centered prices, including the split rows and residual quartics. These two variables need not agree.

Work on $G_*$ with $x\le4/5$. Then $\alpha V=S-g(1-x)$, so the [raw price P](../residualrank/response.md#one-raw-proposal) is enabled. In column j put
$$
   Z_j=\big(M_{*,j} R_i(h_j)\big)^4
$$
with the [fourth norm and maximum tariff](../jointcost/README.md#from-the-actual-raw-proposal-to-a-fourth-norm). In particular
$$
  \mathbb E_{\rm raw}P\le\beta_0\sum_j W_j Z_j,\qquad
  D\le\frac{\gamma\beta_0}{g}\sum_j W_j\frac{(Z_j-1)_+}{1-B_D}.
$$
The second estimate subtracts the credit $\beta_0 V$ before taking the positive part and uses the original multiplier, bounded above by $1/(1-B_D)$ after taking out $1/g$.

For the exhaustion estimate use $a=\alpha V/S$ on this prefix. The chord from a to one gives $(1-a)(q_3^{4096}-a^{4096})_+\le(q_3-a)_+$. On a raw L2 pass, $S q_3\le\sum_j C_j$ and $q_3\le1$ imply $S(q_3-a)_+\le P$. Use the [first passing comparison](../directl3/marginal.md) on this nonnegative excess. The selected probability of reaching and exhausting L3 at this prefix is at most
$$
 \left(1-\frac{g}{5S}\right)^{4096}
 +\frac{\gamma\beta_0}{g}\sum_j W_j\frac{Z_j}{1-B}.
$$
The first term is below $2^{-490}$. This applies to exhaustion itself, without any union over later failures.

## Combining dependent prices

For each summand replace $W_j$ by its sum of cell prices and extend the nonnegative integral to $G_*$. The price, inverse denominator, $M_{*,j}$ and $h_j$ may be dependent. Put each in decreasing order on a common unit interval with zero padding for the price and the fourth norm, 296 for the high center and one for the inverse denominator. This can only increase the integral for either charge. Indeed for three nonnegative factors (price, inverse denominator and the response term) the joint upper level probabilities are bounded by the smallest marginal tail. The common decreasing order attains that bound. For the response term itself, the integral on each prefix of fixed mass is maximized by pairing the largest values of $M_{*,j}^4$ and $R_i(h_j)^4$. To see this, take the largest contributions of that mass, sort the factors together inside that set by [the two-point inequality](../jointcost/Majorization.lean), then increase both sorted lists to the largest available values. This applies both to the product and to its excess over one. Prefix domination suffices for integration against the decreasing product of the other two factors.

Next replace the sorted fourth norm and high center by [their upper lists](../jointcost/README.md#comparing-the-two-prefix-variables). The finite inequalities [sum_tariff_fourth](ImageTariff.lean) and [sum_tariff_excess](../jointcost/Tariff.lean) on every prefix justify both replacements. [charge_with_prices](ImageTariff.lean) handles the remaining nonnegative decreasing weights. The finite arguments apply after refining the rational masses to equal pieces. Finally replace both weights by the quantile ceilings above and the tariff by the reciprocal of its [budget interpolation](../jointcost/pair.py). Integrate on the common refinement of all four step functions.

| Band | Exhaustion term in ppb | Response term in ppb |
|---|---:|---:|
| 0 | 758,943 | 8 |
| 1 | 662,934 | 3 |
| 2 | 125,446 | 3 |
| 3 | 882,599 | 14 |
| Sum before individual rounding | 2,429,919.9225 | 26.8801 |

The [opening exception](../jointcost/normals.md#combined-fee) costs at most $426788\cdot10^{-15}$. Add $2^{-60}$ for [parity](../jointcost/masks.md#restoring-the-parity-savings), $2^{-100}$ for [T1 rank](../middlecost/signed.md), and $2^{-122}+2^{-127}$ for the two image proofs and $2^{-2000}$ for [the zero convention](credit.md). With the guard failure this is below $426794\cdot10^{-15}$. Charge this once at one for exhaustion and at $5\gamma S/g$ for D. [The upward rounding](quote.log) gives the displayed results.

## Replaying the comparisons

Run `bash check.sh` here. [The second calculation](control.py) builds the digit distribution by direct convolution, checks the 39 group moments by multiplication of exponential generating functions, tests every quantile allowance and integrates the upper lists in reverse at finer precision. It uses the previous joint response moments. [The layout probe](probes.cpp) reads the original research packing and B1 implementation. [The four Lean lemmas](axioms.log) cover the finite pricing steps. The probabilistic reductions and their application to the sampler are written arguments.
