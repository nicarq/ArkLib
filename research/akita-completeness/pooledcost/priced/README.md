# Using the cap with a moment estimate on each column

Use the [original response](../law.md) in the [fixed honest experiment](../../historymass/README.md#experiment), with one proposal before selection at a reached L2 prefix. The following bounds use the two [local tests](../windows/local.md) with $l=4$ or $5$. They do not require the ranks to be preserved on the tail, or even one nonzero early response row. Write $\Delta$ for the sum of deficits from 1,024 in both large fields and $D_*=10^9\mathbb E[1_{R_2}D]$.

| Late blocks per side | Sufficient $\Delta$ | $D_*$ with that deficit | $D_*$ with just the local tests |
|---:|---:|---:|---:|
| 5 | 19 | 190,177,556 | 392,506,520 |
| 4 | 47 | 251,418,917 | 584,097,901 |

For example the rank-77 family at the end of the local tests qualifies for 392,506,520. These bound a charge, which can exceed one. None of the four ceilings provides the desired unrestricted probability. All digits, stops, setup reuse, opening points, thresholds and the 73,231-byte schedule remain as specified.

[Counting missing labels once](activity.md) gives a separate estimate with no rank test on the matrix or any window. For example 1,001 live rows suffice for an upper bound of 1.509682813, allowing arbitrary repetitions.

## Spend the allowance once

Use $S=512\cdot10^9$, $\alpha=3/5$, $\beta=37/25000$, $d=\alpha+\beta$, $\gamma=200/199$ and $g=S-\alpha\cdot509958579976$. For each band i use $m_i$ image cells, a price $p_i$ per cell, image weight $W_j$ and its sum V. Suppose at a retained prefix
$$
  W_j\le b_j,\qquad \mathbb E_m P\le\sum_j W_j f_j .
$$
The mean uses one raw proposal with the same masks and fresh point across columns. For any $z\ge0$,
$$
 D\le\frac{5\gamma}g
 \frac{zS+d\sum_j b_j(f_j-\beta-z)_+}{d+z}. \tag{1}
$$
Indeed if the proposal mean exceeds the credit, the excess is at most both $S-dV$ and $zV+\sum b_j(f_j-\beta-z)_+$. Multiplying the first bound by z and the second by d cancels V. The right side remains nonnegative when the excess vanishes. [PriceDual.bound](../pool/modules/PriceDual.lean) proves (1) on the locked prefix including the disabled and zero branches. All the estimates supplying its hypotheses below are written arguments with exact arithmetic checks.

The T2 positions are $3312+x$ reduced modulo 512 for $0\le x<2400$. In [blocks 16–22](../../carry/next.md#t2-blocks-covered-without-a-root-rank-assumption) the interval $1280\le x<1840$ meets every column. Select just one such cell per column by position. Each is structurally zero or has its uniform comparison on the local good observations. Keep it below or equal to 7300 with lost mass at most $512\tau\Pr_*(X>7300)$ plus the local rank exceptions, where $\tau=201/200$ and X is the usual grid energy of 32 single and 96 double weights. For $e=\lfloor\sum\mathrm{image}/m_i\rfloor$ use
$$
 E_i=\left\lfloor\frac{7300+14336(m_i-1)}{m_i}\right\rfloor,\quad
 w=m_i(p_i(e)-1)\le W_j\le b_j=m_i p_i(E_i).
$$
These inequalities use the pooled option in the minimum for the upper bound and [convexity before rounding](../../highcost/high.md) for the lower bound. There is no simultaneous uniformity requirement. Keep the entire original price in the multiplier.

## An increasing table for each band

Use the [six-response energy](../sixth/README.md#price-before-integration) N with $x=N-19264$. When there is no opening, $-19264\le x\le66752$. With an ordinary opening add its centered energy O to x, giving an upper endpoint of 76272. A zero opening may use $O=0$ in this comparison. Use ordinary openings only under the respective deficit bound and only at $j<240$ outside 96–111. In every other column with an opening take the four-word comparison described below. Replace the binary term by 224 in bands 1 and 2. Take $a_i(e)=19264+m_i(e+1)-1$ plus this binary charge.

For ordinary openings and columns with none, check every positive jump of
$$
 \left(\frac{C(a_i(e)+4816\,1_{i<2}+x)}{w}-\alpha\right)_+ ,
$$
where C is the actual tariff including the cap at index 2850 and this x already includes O when used. For a fixed e the argument is an upper bound on the actual energy on a pass. The first positive jumps all have positive x. Use the union of these jumps over $0\le e\le E_i$, keeping the largest value at any repeated location. The increasing envelope at x is the running maximum of zero and all jumps through x. Individual jumps in the stored union can decrease as x increases. Checking a polynomial on the full upper ray from each jump covers this running maximum.

For any remaining opening use the [four-word comparison](../../fourword/README.md#from-physical-energies-to-a-product-comparison) after removing its common exception. Let G linearly interpolate the convex guide at energies $50k$ and extend by the last slope. With the opening excluded from x, bound the positive excess divided by $W_j$ by
$$
 H(x+U_j),\qquad H(y)=\max_{0\le e\le E_i}
 \left(\frac{G(a_i(e)+49+y)}{m_i(p_i(e)-1)}-\alpha\right)_+ .
$$
The 49 covers the tariff rounding. This function is nonnegative, increasing and convex. At multiples of 50 round the numerator using the larger e and the denominator using the smaller e in pairs $0,1$ through $E_i$, allowing a final singleton. Round the positive excess upward to units of $10^{-12}$. These numbers dominate H at the knots. Chord interpolation therefore dominates H between them. Write J for this latter upper table. Convexity is required of H only. With independent balanced radix-16 digits $d_a$ on the comparison grid,
$$
 \mathbb E_{\rm point} H(x+U_j)
 \le (2^{32}/q)^4\,\mathbb E_* J(x+56\sum_{a=1}^4 d_a^2)
     +\frac9{2q^2}\max J .
$$
At integer x between adjacent multiples of 50 use the chord of the rounded upper bounds on this expectation. This step uses convexity of the original expectation in x. [price_tables.py](price_tables.py) checks all 86,017 x in each band with this comparison. Working one column at a time permits a common point.

## Majorizing the excess by a polynomial

Use the same $T,h$ as in the [sixth-moment calculation](../sixth/README.md). Put $A=T+O$ with ordinary openings and $A=T$ otherwise. On a pass the scalar x of the relevant table satisfies $x\le A+h$. At fixed prefix take the center H and the nonnegative coefficients of
$$
  Q(y)=q_0+q_1 y+q_2 y^2+q_4 y^4,\qquad y=(A+(h-H)_+)/1000
$$
from [prices.json](prices.json). The center is the first entry in each array. Coefficients and the dual parameter z are in units of $10^{-12}$. The numeric keys 0–3 are the four ordinary tables, 4 and 5 are bands 0 and 1 with the four-word comparison.

For each table entry $(x,v)$ check $Q(y)\ge v$ for all real $1000y\ge x-H$. The convex polynomial has a global minimum. Find the smallest integer k where the derivative of $P(u)=Q(u/1000)$ is nonnegative. For $x-H\ge k$ use $P(x-H)$. For smaller x use the global lower bound $P(k)-P'(k)$ from the tangent on $[k-1,k]$ and the derivative signs outside. Check that this bound is nonnegative too. Thus a jump table needs only the positive jumps. A failure can be extended by zero excess and still use Q on the raw mask law. This proves the hypothesis in (1) with $f_j=\mathbb E_m Q(y)$. The proposal cap and positive part permit summing the separate positive excesses. No mask or point has been redrawn for that step.

## Reached means and losses

[The event estimates](events.md) give decreasing majorants on every prefix event for the nonnegative part of the conditional mean of A, the second and fourth norms of A, and h. Denote the corresponding variables by $\mu,v,w,h$, and set $r=(h-H)_+$. Use
$$
 1000\,\mathbb E_m y\le\mu+r,\quad
 10^6\mathbb E_m y^2\le v^2+2r\mu+r^2,\quad
 10^{12}\mathbb E_m y^4\le w^4+4rvw^2+6r^2v^2+4r^3\mu+r^4 .
$$
Cauchy gives the cubic term. All three bounds are nonnegative, increasing, separately convex and have increasing differences on nonnegative arguments. Their nonnegative weighted sum and the positive part above any threshold have the same properties. The [initial-integral argument](../../signed/README.md#combining-dependent-prices) then permits aligning the four decreasing lists to bound the mean of $(f_j-\beta-z)_+$. The retained prefix mass is at most one. Padding by zeros is safe for a nonnegative integrand.

For the loss probability use
$$
  512\tau\Pr_*(X>7300) + (204+427\,1_{\rm deficit})10^{-12}+2^{-32}.
$$
The two middle charges are the common four-word and ordinary opening exceptions, respectively. The final reserve covers the local rank losses of [the window argument](../windows/local.md), the T2 comparison above and the extra costs in [the projections](../basis/observations.log). Charge each lost unit at $5\gamma S/g$. All arithmetic uses the original expectation before conditioning on success.

[dual.py](dual.py) checks the polynomial majorants and computes (1). [check_dual.py](check_dual.py) independently reverses the ordinary tariff scan, recomputes the four-word means by four convolutions, checks the initial integrals, reconstructs the price integral and compares the dual against the intersection obtained by sorting all segments. [The output](check_dual.log) gives both ceilings. The table above uses the dual. The [replay driver](../../leanpool/experiment.py) runs the two checks on freshly generated lists and prices. No solver is required to verify the supplied coefficients.
