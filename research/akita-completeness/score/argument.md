# Averaging the cost before nonce selection

## The event

Work in the [same ideal shared setup](../overlap/argument.md#statement-and-scope). Fix the root and ordinary query independently of the tape and coins. Let $I$ mean reaching the L2 search, $J$ reaching L3 and $H$ exhausting its 4,096 coefficient proposals. A prefix at $I$ includes $S_2$ and its setup images $T_2$. It excludes the fresh L2 support and sign draws and the common opening point used below. The claim concerns the joint probability $\Pr[J\land H]$. A numerical limit on this event alone does not prove completeness at later steps.

There are two plans for the images. In both, choose the designated positions by the earlier local rules before seeing the image values at those positions.

| Plan | Hypotheses | Designated parts | Actual images retained |
|---|---|---|---:|
| 126 | Every fixed admitted input | [23 parts](../foldlaw/README.md), one per designated block | 174 |
| 296 | [Spanning class](../response/prices.md#the-spanning-class) | Blocks 0 through 28 and rows 4 through 9 of block 29 | 4 |

The positions can differ at different prefixes. Use one fixed plan in each bound. Set arbitrary legal positions on an exceptional rank failure if necessary. The tests below require no extra rank condition on the first four rows of block 29.

## A price that respects the physical column

Use the [column certificate](digits.md) with the following limits on $u,v,w$. The center $u$ excludes T2. Each row of the table corresponds to a different combination of the image cells, partial openings and binary slots in the [physical layout](../columns/argument.md#what-remains-in-a-column). The value of $k$ sets a ratio between moment costs.

| Columns | Center ceiling $u_*$ | Second moment ceiling $v_*$ | Fourth root ceiling $w_*$ | Image cells $m$ | $k$ |
|---|---:|---:|---:|---:|---:|
| 0–79 | 24,950 | 31,700 | 1,220 | 5 | 14 |
| 80–239 | 25,150 | 31,700 | 1,220 | 4 | 14 |
| 240–271 | 20,350 | 31,700 | 1,100 | 5 | 17 |
| 272–511 | 20,100 | 31,700 | 1,100 | 5 | 17 |

Call fitting every column $F$. The [extension for exceptional columns](exceptions.md) allows misses with the same probability allowances. The alternative conditional test below is also available. For column $j$ define
$$
 L_j=10^9 R_+^2+k|Y|^4,\qquad Q_j=10^9v_*+kw_*^4 .
$$
At the fixed prefix $\mathbb E L_j\le Q_j$. Let $C$ be the [scalar rejection price](../overlap/argument.md#extending-the-scalar-table), with $C(e)=S=512\cdot10^9$ above 104,000. For each table row we construct a function $P$ of one image cell energy $x\le7616$. Write $W_j=\sum_{i=1}^m P(x_i)$ in that column. With $a=18/25$ and $b=7/2500$, the price satisfies
$$
 C(E_j)\le W_j(a+b L_j/Q_j)\quad\text{on a pass}. \tag{1}
$$

To verify (1), put $s=\sum_i x_i$. At multiples $z$ of 50 assume $z\le s\le z+50$ and use the upper center $u_*+z+50$. For each subsequent price step, $g$ is the gap from this upper center to the **first integer** in that step, including the step at 104,001. At or below the upper center set $g=0$. The [power minimization](../powers/argument.md#from-moments-to-rejection) gives a lower bound $l(g)$ for $L_j$ by minimizing $10^9x^2+k(g-x)^4$ on $[0,\min(g,7520)]$ and rounding downward. Use the maximum of
$$
 \left\lceil\frac{2500Q_j C(E)}{1800Q_j+7l(g)}\right\rceil
$$
over all such steps, including the center price. [tariff.py](tariff.py) computes a convex, nondecreasing, piecewise linear majorant $G$ of these maxima at the knots. It verifies every knot and every slope. Take $P(x)=\lceil G(mx)/m\rceil$. Jensen's inequality gives $W_j\ge G(s)\ge G(z)$. This proves (1) even if the cells are identical. [controls.py](controls.py) constructs a lower convex hull from the rounded one-cell prices and rechecks all 3,667,482 step inequalities from that side.

## A bound at each prefix

Set $W=\sum W_j$, $K=.995S$, $\tau=(199/200)^{4096}$, $b'=(200/199)b$. When $F$ holds and all cells meet the cutoff,
$$
 \Pr[J\land H\mid\text{prefix}]
 \le \tau+\min\left(1,\frac{b' W}{K-aW}\right)
$$
with the fraction replaced by 1 at a nonpositive denominator. Indeed, on a passing proposal the sum of the prices is at most $aW+\sum_j b W_j L_j/Q_j$. This last sum has mean at most $bW$ before selection. Use Markov's inequality for exceeding $K$ and the [first passing transfer](../residue/argument.md#first-passing-proposal-and-l3-attempts) of at most $200/199$ at L2. Below $K$ the power $\tau$ bounds the conditional L3 exhaustion probability. The point is shared. The estimate only adds expectations before applying the transfer.

For example $W\le505\cdot10^9$ gives at most 9,745 per million, including $\tau$. This direct test uses every image and holds at each such prefix.

## A test using fewer actual images

For each cell type let $\mu$ be the ceiling of the mean price under the independent balanced digit grid, clipping that cell at 7,616. The grid uses 32 weight-one and 96 weight-two digits per cell. [The count](../reference/prices.py) gives integer mass $2^{512}$ for a cell. Replacing all 2,400 cells at their respective means would cost 464,738,597,680.

For either plan define $T$ as the sum of $\mu$ for designated cells and $P(x)$ for retained cells. A retained cell above 7,616 makes the test fail. Let $B_M$ denote $F$ together with the retained cutoff and $T\le M$. In the 296 plan $T$ reads just the first 32 actual cell energies of block 29. In both plans the test precedes L2 search. The local choices of the designated images must use the allowed observations in their own rank proofs. Choosing them by their measured price is invalid.

On $B_M$, away from designated cutoff or rank failure,
$$
 W\le M+\sum_i Z_i,\qquad Z_i=\sum_{h\in i}(P(x_h)-\mu_h)
$$
where $i$ ranges over designated parts. On a zero-source branch increase $Z_i$ to zero. This is valid since $P(0)\le\mu$. Let $\lambda_i$ be positive deterministic weights summing to one. Give each row weight two if its cells are in columns 0–79, one otherwise. For each part maximize the row sum over possible placements, then normalize across parts. This prevents the weights from depending on other observations.

Write $p=(\Pr[J\land H\mid\text{prefix}]-\tau)_+$,
$$
 g=K-aM,\quad p_*=\frac{b'M}{g},\quad c=\frac{b'K}{ag},
 \quad d_i=\frac{aZ_i}{g\lambda_i},\quad d=\sum_i\lambda_i d_i .
$$
For each tabulated $M$, $g>0$ and $p_*\ge c/12>0$. From $(K-aW)p\le b'W$ we get
$$
 (1-d)(p-p_*)\le c d .
$$
When $d\le2/3$, use $d/(1-d)\le d+3d^2$. For $d\ge2/3$, $12d^6\ge1$. Consequently
$$
 p\le f(d)\le\sum_i\lambda_i f(d_i),\qquad
 f(x)=p_*+c(x+3x^2)+12x^6 .
$$
This polynomial is convex and nonnegative everywhere. The [Lean implication](Prefix.lean) is `prefixToParts`. In particular, the block costs are allowed to be perfectly dependent.

## Retaining a previous conditional bound

Let $A_0$ be the event that an available conditional upper bound for this same event at the prefix is at most $\ell=.009$. One explicit choice uses the [previous harmonic calculation](../harmonics/argument.md#charging-a-pass), returning one when the certificate is unavailable. This is a test before L2, with all actual inputs allowed.

For the variant admitting $A_0$ take $M$ with $p_*<\ell$ and use
$$
 f_0(x)=\ell+\left(3c+\frac{c^2}{4(\ell-p_*)}\right)x^2+12x^6 .
$$
Completing the square gives $f_0\ge\max(\ell,f)$ on the whole line, see `floorOption` in [Prefix.lean](Prefix.lean). On $A_0$ the weighted sum of $f_0$ costs covers $p$ even if $B_M$ fails. On $B_M$ the previous calculation suffices with $f_0$ in place of $f$. This permits either test without adding two failure allowances. No distribution claim is made about the choice of the passing test.

## Averaging with a shared setup

For each part use its own [local uniform or zero comparison](../response/prices.md#justification-of-the-two-score-tests), including the [earlier 126-image results](../foldlaw/argument.md#integrating-the-eight-blocks). Use only the indicator of that part's good observations when bounding its nonnegative cost. Dropping other conditions includes dropping $B_M$ and $A_0$. A uniform part of at most 10 images gives independent balanced digit cells in the comparison grid up to the density upper bound
$$
 \rho=q/(q-99\cdot1280)\ge (2^{32}/q)^{1280}.
$$
Apply this to the nonnegative polynomial of the whole part. Clip cells at 7,616 for computing its grid expectation. Charge the actual cutoff failure separately. On a zero branch the correction terms vanish. The same upper bound covers both branches since the grid **upper estimate** includes at least the constant term.

For each type compute absolute upper bounds on the signed moments of $P-\mu$ up to order six, rounding up to integers. Use the binomial convolution of these bounds **only within the comparison grid of one part**. For each possible arrangement take the resulting bounds on orders 1, 2 and 6 for the sum. Insert these with the scale $a/(g\lambda_i)$ into the polynomial and maximize over the allowed arrangements of that part. This gives $U_i$ at least the constant term. The [checker](tariff.py) covers 39 type lists for the general plan and 30 for the spanning plan. This averaging uses no uniformity conditional on the full $S_2$ or on the success of other parts.

The [early first-passing comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) costs at most $251/250$ for L0 and L1 together. L2 is already accounted for in $b'$. Let $p_{\rm cut}$ be the exact grid chance one cell exceeds the cutoff, and $n$ the number of designated images. Including the [earlier joint rank charges](../response/prices.py), the additive allowance is at most
$$
 \frac{251}{250}\rho\left(\sum_i\lambda_i U_i+8n p_{\rm cut}\right)
    +2^{-77}+\tau. \tag{2}
$$
All expectations are joint with reaching the necessary stage. For the unrestricted plan the earlier rank charge is smaller. Using the weaker common value changes no displayed rounded allowance.

## Results

With $B_M$ only, add (2) to $\Pr[I\land\neg B_M]$. With the alternative conditional bound, add the corresponding (2) to $\Pr[I\land\neg B_M\land\neg A_0]$. The latter is the only remaining event in this variant. It is unevaluated.

| Budget in billions | 126 only | 296 only | 126 with $A_0$ | 296 with $A_0$ |
|---:|---:|---:|---:|---:|
| 470 | 7,828 | 7,960 | 9,147 | 9,365 |
| 480 | 8,351 | 8,505 | 9,203 | 9,527 |
| 490 | 8,923 | 9,103 | 9,546 | 10,510 |
| 500 | 9,552 | 9,765 | – | – |

Entries are additive allowances per million rounded upward from [exact arithmetic](tariff.log). The plans retain different cells, so comparing the constants alone cannot rank the two overall bounds. The 296 plan at 490 with $A_0$ already exceeds the 1% diagnostic before any prefix failures. That diagnostic is an analysis goal and has no role in the protocol.

The [earlier later-stage reduction](../response/prices.md) still has the smaller additive allowance on its own different test. The advance here is moving all remaining tests **before the response, first-passing selection and common point at L2**, retaining the original 73,231 bytes.
