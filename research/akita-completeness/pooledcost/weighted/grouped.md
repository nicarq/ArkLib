# Retuning a grouped signed price at the largest input bounds

For every **nonzero constant** original table and every ordinary query fixed before the [shared ideal setup](../../historymass/README.md#experiment), the [signed test, equation (3)](../../fourword/residual/envelope.md#a-signed-polynomial-and-an-upper-bound-for-the-pooled-price) satisfies
$$
 \Pr_{\rm raw}[E,\ T'>1480]>0.006,\qquad
 \mathbb E_{\rm raw}\big[1_E(T'-1480)_+\big]>70 .
$$
Here the price uses $(U,k,s)=(860160,1885,1056)$ and $r_j=\sqrt{L_{j-2}}+16\sqrt{M_{j-1}}$. Allow **any nonnegative coefficients** $a,b,t$ for the signed polynomial, chosen separately for every column and every prefix before the prospective masks. Allow the original opening blocks, all six caps and all subset sizes of the diagonal tariff. The conclusion includes the actual image weights and both guards. It uses the earlier written physical and sampler comparisons below.

This rules out the sufficient 8,078 ppb and 4.8 targets for this whole choice of input bounds. It leaves smaller input and moment bounds, the exact vector remainder and [prices using the actual image bins](../common/README.md) open. The rejection probability and the [actual response charge](../law.md) have no lower bound from this calculation. All proof fields and the 73,231-byte schedule stay fixed.

## A bound that holds for every choice of coefficients

Suppress the column index. Write $m$ for the moment fee in ppm and $g$ for the nonnegative signed polynomial in units of 1,000. For every centered random variable $Z$ with $\mathbb E Z^2\le1.056^2$ and $\mathbb E Z^4\le1.885^4$ the formula for $m$ gives $\mathbb E g(Z)\le m$ by expansion. This holds as an algebraic property of the price. We use a two-atom distribution only in this inequality.

Fix $z>0$ and $u>0$ with
$$
 z^2\le 1.056^2 u,\qquad z^4(1+u^3)\le 1.885^4(1+u)u^3.
$$
Put mass $1/(1+u)$ at $z$ and the remaining mass at $-z/u$. These conditions give exactly the two moment bounds, so $g(z)\le (1+u)m$. Take $u=0$ at $z=0$ using the point mass at zero. In any bin where $z_j(v)/1000\le z$, monotonicity on $[-t,\infty)$ gives
$$
 m+f_j\ge\max\{m,\ p_j(v)-u m\}. \tag{1}
$$
Thus a target $T$ is covered on the fee interval $[l,h]$ whenever $T\le l$ or $p_j(v)\ge T+u\min(T,h)$. In the second case only $m<T$ needs a bin comparison.

## Shifting the neighboring remainder

For $Y=Y_j$ and $r=r_j$ set $D=\lceil(5/8)(1668-r)_+\rceil$. At an integer $n=Y-D$ use the 129 bins starting with $\lceil n/50\rceil$. In such a bin let $H=(50v-49-n)_+\le6400$. At the true $Y$ the required contribution is $(H-D)_+$. If $H>D$, the inequality
$$
 256(\sqrt H-\sqrt{H-D})\ge 128D/\sqrt H\ge(8/5)D
$$
shows that $256\sqrt{H-D}-r\le256\sqrt H-1668$. If $H\le D$ the positive part at the actual argument is zero. The linear branch of the [inverse price](../../fourword/residual/envelope.md#the-high-pair-sees-two-neighboring-columns) only decreases. Thus use $H,1668$ in that formula and round the nonnegative part of the resulting argument $z$ upward. These bins lie in the permitted range on the actual draw. The check below uses this comparison only at $n\ge12264$.

For each band take a lower price in millionths of one ppm. [The original grids](../../fourword/residual/envelope.py) round each quote up at that precision. Subtract one, clip at zero and take the minimum over every retained cap and size. Caps 7,000, 8,000 and 10,000 also dominate the cap at 6,000 for the same size. Each extra interval only raises the maximum of ratios in [the price construction](../../fourword/residual/certificate.py). Rounding a ratio to adjacent grid points preserves stochastic order. The diagonal hinge and its maximum correction are increasing in each argument.

## Thirty-five fee intervals

Put $X=(Y-19264)/1000$. The following constants use the physical band order.

| Band | $A$ | $K$ | $d$ | $t_i/p_i(4816)$ |
|---:|---:|---:|---:|---:|
| 0 | 1864 | 3100 | 81.48 | 1.300 |
| 1 | 1432 | 2400 | 54.67 | 1.290 |
| 2 | 3252 | 6200 | 164.33 | 1.295 |
| 3 | 3296 | 6200 | 169.89 | 1.295 |

For $m<A$ take $b,c$ from the matching [row](bands.tsv), dividing both stored coefficients by 100. The interval coefficients apply at both ends. Letters $b,c$ here are independent of the penalty coefficients. Define
$$
 Q(x)=A+bx+c(x^2-0.629408)-dx^4.
$$
For $m\ge A$ take $Q=A$, setting $b,c,d$ to zero for that column. All these choices are made before the prospective masks. In every case
$$
 Q(X)\le16500,\qquad Q(X)-KD/1000\le m+f_j. \tag{2}
$$

[The integer check](grouped.py) verifies (2) as follows. For $|x|\ge7$, each nonconstant row satisfies $A+7b+49c\le7^4d$, hence $Q(x)\le0$. Write $q(n)=Q((n-19264)/1000)$. From $n=26264$ down to $12264$ compute $T_n=\max(q(n),T_{n+1}-K/1000)$, starting with $T_{26265}=0$. Check $q(n)\le16500$ and $T_{12264}\le0$. Check $T_n\le l$ or find a bin satisfying the sufficient inequality following (1) at $n$. Since $T_{Y-D}\ge q(Y)-KD/1000$, this proves (2), including the low endpoint by the recurrence. The constant row uses only $m$. The data were chosen by a numerical linear program and interval merging. Their verification uses integer comparisons and rational moments alone.

## Averaging over the same shared masks

Let $G\subseteq E$ be the [constant-input good set](../fourth.md#submeasure-and-sources), adding the [three-template comparison](../constant.md#three-templates-or-at-least-six-successive-shifts) and requiring $x_D<0.9$. Use the raw submeasure $\langle f\rangle=\mathbb E[1_G f]$ with all prospective L2 masks free. The [guard bounds](../reach.md) give mass above $0.99999$ even charging $(0.228/0.9)^{24}$ in addition to $8.047\cdot10^{-8}$, with room for the activation and rank exclusions. Thus $V\le M+1.5g_{\rm gap}<820\cdot10^9$ and $C_V>16500$. No unrelated restriction is imposed on a projection after conditioning.

For every prefix multiplier $0\le w\le1$, possibly different in each line, we use
$$
 |\langle wX\rangle|<0.038,\qquad
 \langle w(X^2-0.629408)\rangle\ge-0.095,\qquad
 \langle X^4\rangle\le1.492. \tag{3}
$$
For the last two use [the moment calculation](../reach.md#the-maximum-test) with the [three-template constants](../periodic/probability.log). The absolute second-order error is at most $723630.682-629408$, and the signed fourth moment at most $932353249064964/625$ in energy units. The coefficient $w$ multiplies the grid constant as well. It can be deleted from the absolute nonconstant envelope after the mask average by positivity. Equivalently, integrate the estimates for the nested prefix sets $\{w\ge t\}$. The same comparison as in [the original signed calculation](README.md) gives $\langle(B-9632)^2\rangle\le442000$ for either low or carried-middle pair energy $B$.

For the first moment repeat [the sixteen-block argument](README.md#a-first-moment-from-sixteen-mask-blocks). There are now at least 13 T1 cells on each channel from rows 0–108, since the five E0 rows are live on nonzero constants. Keep those 13 and the same four low cells at frequencies 1 and 127 and their conjugates. First average the signs and supports separately in each block, at fixed inputs. For an output site $i$ and a packed cell $x$, the [nonnegative colex inequality](../coupled/middle/README.md#weighted-colex-bounds) bounds the seventeenth power of that absolute block average by
$$
 \prod_{s=0}^{127}\exp[-17 a_s(1-\cos(\pi x_{i-s}/128))],
 \quad 1000a_s=(245^{[121]},230,230,200,200,200,118,0)_s .
$$
The notation $245^{[121]}$ means 121 copies. The absolute cosine at frequency 127 is the same as at frequency 1. Hölder over the 17 blocks needs just this marginal comparison. No joint law of those inputs is assumed.

[constant_mean.py](constant_mean.py) replaces each exponential $e^{-u}$ by $(1+u+u^2/2+u^3/6)^{-1}$ using a lower bound on $u$, and rounds upward in units of $10^{-12}$. The product separates into 32 singleton and 48 pair functions on independent logical grid coordinates. The sum of absolute Fourier coefficients of each such rounded function is at most 1.2 or 2.2 respectively by the grid variance calculation and Parseval. Thus the earlier low-cell comparison costs at most $\mathrm{bias}(44)\,1.2^{32}2.2^{48}$ beyond the grid. Use the full-field density for a T1 cell. At a fixed shift, any wrap sign on the packed entry disappears from the cosine. The four first harmonics cost less than 36.177 in total. The other harmonics still cost less than 0.017 and the low projection less than one. This proves the first estimate in (3) and the bound 38 on either individual mean deviation in energy units.

For $B$ as above and $a=9632$, use
$$
 (\sqrt a-\sqrt B)_+\le\frac{(a-B)_++(a-B)^2/a}{2\sqrt a}.
$$
Since $17\sqrt a\ge1668$, $\langle(a-B)_+\rangle\le(666+38)/2$ gives $\langle D\rangle<23$.

## Retaining the image weights

Use the [whole-image comparison](../fourth.md#coupling-the-price-to-the-input-energy) on these constant inputs. In a column of band $i$ with $n$ images write $p=p_i$ for the cell tariff, $b_0=p(4816)$ and $\ell$ for its verified supporting slope. Use the threshold $t=t_i$ above. Put $w=\min(W/(nt),1)$ and let $\nu(f)$ denote $201/200$ times the expectation of $f(e)$ under the complete 128-digit energy grid. The tariff line and floor imply $W\ge n(b_0-\ell)+\ell\sum(e-4816)$, while $W\le\sum p(e)$. By clipping the line separately in every image, and using the [whole-cell mean loss](variable.md#rechecking-the-weighted-margin-on-a-smaller-set) of 10 at threshold 1470, obtain
$$
 \begin{aligned}
 t\langle w\rangle&\ge L=0.99999 b_0-11\ell-\nu((b_0+\ell(e-4816)-t)_+),\\
 \langle W\rangle/n&\le U=\nu(p),\qquad
 \langle(W-nt)_+\rangle/n\le H=\nu((p-t)_+).
 \end{aligned}
$$
Apply (3) to $wb/b_{\max}$ and $wc/c_{\max}$ for the fee-dependent coefficients, with maxima over the rows in the band. Drop the prefix weight for the nonnegative fourth moment and the shift loss. The column contributes at least
$$
 n\left[
 \begin{cases}
 (A-1480)L-1480H,&A\ge1480,\\
 (A-1480)U-AH,&A<1480
 \end{cases}
 -t(0.038b_{\max}+0.095c_{\max}+1.492d+0.023K)
 \right]
$$
to the integral of $N=\sum_j\min(W_j,n_j t_{i(j)})(Q_j(X_j)-K_jD_j/1000)-1480V$. This estimate permits dependence between the price, the mask inputs and the selected fee interval. The second branch uses $ntw=W-(W-nt)_+$.

[Summing the exact margins](grouped.log) gives $\langle N\rangle>57.5\cdot10^{12}$ and $\sum_j n_j t_{i(j)}<631\cdot10^9$. Pointwise (2) and nonnegativity of each $f_j+m_j$ give $N\le V(T'-1480)$ whenever the raw cap is inactive. When it binds, $T'\ge C_V>16500$ gives the same inequality. Also $N\le(16500-1480)\sum_j n_jt_{i(j)}$. Therefore $N$ is nonpositive off the target event on $G$, and both the probability and excess bounds follow by integration.

[GroupedPrice.ratio and origin](../pool/modules/GroupedPrice.lean) check the two-atom inequality by clearing its denominators. `cover` proves the interval implication. `estimates` checks the last two integrations under `Fits` over real numbers. Use the weights of the submeasure on $G$ and the sum of clipped image weights for `clipped`. The comparison from coefficient checks to the finite law and (3) are written premises.
