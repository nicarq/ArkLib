# Removing 126 images under the shared setup

## General bound

Use the [same fixed-request experiment](argument.md#experiment-and-target). For every admitted root and ordinary query chosen before setup, the following joint bound holds under the stated sampler and comparison hypotheses. Prices here are integer units and $U=10^9$.
$$
 \boxed{\Pr[H_3]\le .003942+\Pr[R_2,\ T+D>520U].}
$$
This covers reaching and exhausting L3. A separate bound that also controls the multiplier for a subsequent fresh L3 pass is
$$
 \boxed{ B'+.98^{4096}\le .003939+\Pr[R_2,\ T+D>512U].}
$$
The second event uses a lower budget. The first leaves 58 parts per million for the residual if the goal is .004. The second leaves 61. Neither frequency has been established for every root.

Here $T$ replaces 126 of the 300 images by reference prices. It reads the remaining 174 in full. $D$ pays for the deviation from the moment budgets below. Both are determined before the first L2 proposal. The local choices determining the 126 positions must follow the [prior exposure rules](../foldlaw/argument.md#integrating-the-eight-blocks). They cannot be chosen after measuring the corresponding prices.

## Separating one cell from the rest of a column

Use the [new energy comparison](argument.md#keeping-two-harmonics-of-the-carried-middle-digit). For column $j$, let the center excluding the actual images be $s=u_j-224$, let $V$ bound $\mathbb E(R')^2$, and let $W$ bound the fourth norm of $Y+B+\Pi$. When dropping the parity test take $s=u_j$ and omit $\Pi$. Use $m$ actual image cells. Put
$$
 Q=12714U+k W_*^4,\quad Q'=UV+k(W+(s-u_*)_+)^4,\quad
 L=U(R')^2+k\big(|Y+B+\Pi|+(s-u_*)_+\big)^4 .
$$
Thus $\mathbb E L\le Q'$ under the prospective draws. A deterministic upper bound on the non-image contribution may also be used as $s$, setting both random terms and their moments to zero. The universal bound $12\cdot14336$ on the entire column suffices as a last resort. Large bounds can make the residual test vacuous.

| Columns | $u_*$ | $W_*$ | $m$ | $k$ |
|---|---:|---:|---:|---:|
| 0–79 | 24,710 | 1,413 | 5 | 5 |
| 80–239 | 24,940 | 1,413 | 4 | 5 |
| 240–271 | 20,120 | 1,295 | 5 | 6 |
| 272–511 | 19,890 | 1,295 | 5 | 6 |

These reference values use the six available histories. No uniform cap at these values is assumed. Set $\alpha=3/5$, $\beta=37/25000$. At each integer $x=0,\ldots,14336$ take $b=u_*+m(x+1)$ and $i=\lceil b/50\rceil$. Define $P_x$ to be the smallest nonnegative integer satisfying
$$
 C(50i)\le\alpha P_x,\qquad
 C(50l)\le P_x\left(\alpha+\beta\,\mathrm{penalty}(k,50(l-1)+1-b)/Q\right)
 \quad(i<l\le2850).
$$
Here a physical energy is integral. The least energy charged at $50l$ is $50(l-1)+1$. The final price covers every larger energy. [images.py](images.py) checks the derivative bracket against a separate minimizer for every integer gap from 1 through 142,500, for both choices of $k$. It computes these maxima with integer arithmetic and constructs an increasing convex piecewise-linear majorant $P$ of the values $P_x$ by the [earlier hull and lift](../score/tariff.py#L37).

Set $P_{\rm cell}(t)=\lceil P(t)/m\rceil$ and $W_j=\sum P_{\rm cell}(x_t)$ over the image cells in the column. If their average is between $x$ and $x+1$, their sum is at most $m(x+1)$. Jensen gives $W_j\ge P(x)$ also at the upper endpoint of the grid. By the [penalty bound](argument.md#a-conditional-test), on every passing proposal
$$
 C(E_j)\le W_j(\alpha+\beta L/Q).
$$
The mean is taken over the actual cells of one column. This argument is deterministic and uses no image independence.

## Averaging before selection

Each designated cell receives the rounded-up reference mean $\mu$ of $P_{\rm cell}(\min(X,7616))$ instead of its actual price in $T$. The [independent reference cell](../historymass/columns.md#separating-a-column-without-conditioning-on-its-other-entries) $X$ is the energy of 32 weight-one and 96 weight-two balanced base-16 digits. Keep the actual price on every retained cell. Define $D$ by summing
$$
 \left\lceil (Q'/Q-1)_+\,P_{\rm cell}(t)\right\rceil
$$
per cell, using $t=7616$ on designated cells and $t=x_t$ on retained cells. Away from a designated cutoff exception this gives $\sum_j W_j Q'_j/Q_j\le W_{\rm all}+D$ for $W_{\rm all}=\sum_j W_j$.

Fix $\eta=.995$ or $.98$. For the conditional probability $p$ of reaching L3 with $q_3>\eta$ given this L2 prefix set $K=512\eta U$, $\beta'=(200/199)\beta$. Multiplying the price inequality by the successful bad event on a raw L2 proposal, retaining its indicator on the intercept, and applying first-passing transfer gives
$$
 (K-\alpha W_{\rm all})p\le\beta'(W_{\rm all}+D).
$$
For a nonpositive coefficient the inequality is automatic. Increasing $W_{\rm all}$ to $W_{\rm all}+D$ on the left is safe. See [absorbMoment and imageBudget](Direct.lean). Add $\eta^{4096}$ once for actual exhaustion.

Use the [prior comparison by separate parts](../unseen/cost.md#price-each-part-separately) with these new prices. In the general case the 23 groups consist of nine groups of ten, eight of three and six of two images. A zero-source part contributes at most its reference count times the mean. For a uniform part let $Z_i$ be the sum of the clipped prices minus their respective means. Use zero for $Z_i$ on a zero-source branch. Away from charged exceptions and on $T+D\le M$,
$$
 W_{\rm all}+D\le M+\sum_i Z_i.
$$
Set $g=K-\alpha M$, $h=\alpha/g$, $p_*=\beta'M/g$, $c=\beta'K/(\alpha g)$. All tabulated budgets have $g>0$, $p_*\ge c/5$, $0<c\le7/500$. The [earlier scalar comparison](../unseen/Binary.lean#L181) now gives
$$
 p\le f(h\sum_i Z_i),\qquad f(z)=p_*+cz+\tfrac54 cz^2+\tfrac54 z^6 .
$$
Apply convexity with fixed positive weights $\lambda_i$ proportional to one plus the floor of the square root of the largest second moment bound for that part. The polynomial is nonnegative everywhere. For each part separately, drop unrelated conditions, including $T+D\le M$, before applying its own local comparison. This step avoids treating the images as uniform given the full earlier history.

For $k=1,2,6$, let $A_k$ be the sum over parts of the largest order-$k$ bound across its allowed placements, divided by $\lambda_i^{k-1}$. These use absolute bounds on signed moments and the binomial expansion within a reference part only. With $n$ designated images, the additive price used in [images.log](images.log) is
$$
 \frac{251}{250}\frac{q}{q-99\cdot1280}
 \left(p_*+ch A_1+\tfrac54 ch^2 A_2+\tfrac54 h^6 A_6+8n\Pr[X>7616]\right)
 +2^{-77}+\eta^{4096}.
$$
The first two factors pay for L0 and L1 selection and for comparing at most 1,280 field words against the reference grid. The earlier [rank reservation](../slices/cost.md#charging-the-source) is unchanged. The factor for L2 was included in $\beta'$. The 296 and 300 alternatives in the log require respectively the [spanning class](../response/prices.md#the-spanning-class) and [additional comparisons](../unseen/argument.md#claim-and-scope). No such restrictions enter the 126 result.

## Paying for excess instead of excluding whole prefixes

The total with every cell priced at its rounded mean is $M_0=509242680720$. For the 126 plan define
$$
 Y=1_{R_2}\min(400U,(T+D-M_0)_+).
$$
This is a variable on the original reached law, extended by zero. Use $M_0$ as the budget and allocate share $s$ to $Y$ and the remaining share to the 23 groups. With $\|Y\|_6\le L$ the [earlier extra-part argument](../unseen/cost.md#charge-exceptional-prefixes-directly) replaces $A_1,A_2,A_6$ by
$$
 A_1+L,\qquad A_2/(1-s)+L^2/s,\qquad A_6/(1-s)^5+L^6/s^5 .
$$
Clipping is valid because $s(5/4)(400hU/s)^6\ge1$ at each tested share. The degree-two part including its linear and constant terms is nonnegative. This also covers histories where only a trivial source estimate is available.

| Sufficient sixth norm | Share | Quantity upper bounded | Upper bound |
|---:|---:|---|---:|
| $12.7U$ | .53 | $\Pr[H_3]$ | .003999317 |
| $5.4U$ | .33 | $B'+.98^{4096}$ | .003999918 |
| $3.3U$ on histories missed by the direct test | .24 | $\Pr[H_3]$ | .003998187 |

For the last row, set $Y=0$ on prefixes where the [direct test](argument.md#a-conditional-test) proves the chance of reaching $q_3>.98$ is at most $\ell=.00382$ after transfer. This also covers $q_3>.995$. The [restrictedFloor inequality](Direct.lean) majorizes $\max(\ell,f(z))$ by
$$
 \ell+\left(\tfrac54 c+c^2/(4(\ell-p_*))\right)z^2+\tfrac54 z^6
$$
using $\ell>p_*$. This polynomial pays for such prefixes regardless of their prices. The checks found no margin for this floor with the other two plans at the same baseline. None of the three sixth norms is established for arbitrary inputs.
