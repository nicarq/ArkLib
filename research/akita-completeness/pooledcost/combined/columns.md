# A signed energy and a convex price

Use the [one-proposal experiment](README.md), the [single-column lower polygon](../separate/prices.md#comparison-for-a-single-price) $B_i$ and reference values $\nu_i$ from the [198-image calculation](../bridge/README.md#what-to-measure). Enlarge structural zeros of the designated row to energy 4816. By the [row exclusions](../population/prices.md#the-designated-row-also-limits-the-image-sum), the selected loss is at most $2307\cdot10^{-9}$ in total, including the fixed-word exception. The designated cell in each column is covered and has energy at most $U=7800$ on retained inputs. Let $C^*$ be the sum of the covered scores including this enlargement. Reaching the L2 prefix with $C^*\ge.250$ costs at most [.000466044](../proposal/tail.md). Neither exclusion involves the fresh L2 point.

## Lower bound on the covered part

Write $m=m_i$, $l=|U_j|$, $n=m-l\ge1$ and x for the sum of the n covered energies. Thus $0\le x\le U+(n-1)14336$. For these cells alone the column cost $\sum_{\rm covered}(b_i(e)-\nu_i)/m$ is at least
$$
 D_{i,l}(x)=\frac1m
 \begin{cases}
 nB_i(mx/n)-n\nu_i,&x\le nU,\\
 B_i(mU)+(n-1)B_i(m(x-U)/(n-1))-n\nu_i,&x>nU.
 \end{cases}
$$
The second branch occurs only when $n>1$. On the first branch apply Jensen to all n arguments $me$. On the second apply it to the other $n-1$ cells after fixing the designated energy e. The resulting sum decreases as e increases up to U, since $me<m(x-e)/(n-1)$ and slopes are ordered. The two formulas meet with ordered slopes. The [calculation](columns_paid.py) also checks the increasing differences on the integers. In particular $\sum_jD_{i,l}(x_j)/512\le C^*$.

## Upper bound on the column sum

Let $y_k,t_k$ be a price and its associated threshold from [the common-point proof](../population/prices.md#the-shared-point), in price units before division by 512. The column energy on a pass in classes 0–3 is
$$
 Z_j+x+4816l+19264+4816\,1_{\{i<2\}}+224\,1_{\{i=1,2\}} .
$$
Consequently $Z_j\ge t_k+600-4816l-x$ by the lower end of the upward knot. Use the same inequality in class 4 with its pre-point knot. Here the rounded quantity uses $(Z_j+x-4816n)_+$. For a positive k up to 1388 we have $Z_j+x-4816n\ge50k-49$. The last price uses the lower bound 69401 instead. At zero the [sentinel](../separate/offers.py) uses $-100000$ in place of $50k-49$, valid even when the signed quantity is negative.

For each row $(d,s,10000a,10^7t)$ of `OPTIONS` the script bounds
$$
 y_k\le b_{i,l}+aD_{i,l}(x)+\big(t(Z_j-s)_+\big)^d.                 \tag{1}
$$
For every knot minimize $aD_{i,l}(x)+(t(t_k+600-4816l-s-x)_+)^d$ over the integer interval. This sequence has increasing differences. The checker tests the adjacent differences at the claimed minimum, with just one at an endpoint. It rounds the covered price contribution down in the common integer scale, then rounds the required intercept up to a trillionth. Negative intercepts and negative covered prices are allowed.

## Accounting for the layout

An image u starts in column $(240+8u)\bmod512$ and occupies eight consecutive columns of the same class. In each of the 64 groups of eight let f be the count from blocks 6–9, 14, 15 and 29. Let h be the count from blocks 0–5, 10 and 11. Thus l in that group is $f+j$ for $0\le j\le h$. Exactly 32 of the optional images remain, four per block. For the upper bound allow any distribution of those 32 across the groups. The maximum sum of intercepts on the first r groups with k optional images is the largest of the preceding sums with $k-j$ plus $b_{i,f+j}$, omitting infeasible counts. Start with zero groups and zero optional images. Divide the answer for 64 groups and 32 choices by 64 to obtain b.

On every pass the same total charge S used for the [135 proposal tests](../proposal/README.md) therefore satisfies
$$
 S\le b+aC^*+(tT_{d,s}(Z))^d .
$$
This is pointwise for the upper charges. The two class-4 blocks bound the actual price in the weighted point average. For $C^*<c$ use every row with positive radius R satisfying $b+ac+(tR)^d\le r=.997296$. Allow any of these rows or any of the 135 previous tests to succeed. Each gives $S\le r$ on that pass.

At fixed prefix and masks take $W=q^{4096}1_G$ with q the [one-attempt price](../population/prices.md). If the point mean of W exceeds $\delta=1/65536$, then $\mathbb E Wq>r\mathbb E W$, whereas the common block comparison gives $\mathbb E Wq\le\mathbb E WS\le r\mathbb E W$. This is impossible. The selection comparison thus gives for $c=.250$
$$
 \Pr[H_3\cap G]\le 2307\cdot10^{-9}+.000466044+(200/199)\delta
 \le .000483687.
$$
All 161 tests have used the same $\delta$ and the same tail event. The [pre-point bound](point.md) controls the cost outside their union.
