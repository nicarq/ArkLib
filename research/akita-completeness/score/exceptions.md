# Allowing exceptional columns

The [earlier test](argument.md#the-event) requires the center and both moment estimates to fit in every column. The following extension replaces those 512 hard tests by one nonnegative sum available from the prefix. It preserves the [same probability allowances](argument.md#results), with a larger set of passing prefixes.

## Pay for the excess

At column $j$ write $u,v,w$ for the [actual bounds](digits.md) computed from $S_2$, and $u_*,v_*,w_*,m,k$ for the corresponding [table row](argument.md#a-price-that-respects-the-physical-column). The remainder cap of 7,520 still holds. Define
$$
 h=(u-u_*)_+,\qquad Q=10^9v_*+k w_*^4,\qquad
 Q'=10^9 v+k(w+h)^4 .
$$
The price proof at center $u_*$ now uses $|Y|+h$ in place of $|Y|$. By the fourth norm triangle inequality its fourth moment is at most $(w+h)^4$, including zero norms. See [weightedFourth](../powers/Powers.lean) for positive bounds. Thus the expected penalty becomes at most $b W_j Q'/Q$.

The single [additional charge](flexible.py) for this column is
$$
 D_j=\left\lceil m P(7616)\frac{(Q'-Q)_+}{Q}\right\rceil.
$$
It needs no actual T2 output. On the cutoff event $W_j\le mP(7616)$, so $W_j Q'/Q\le W_j+D_j$. The deterministic price also satisfies $aW_j\le a(W_j+D_j)$. The [Lean checks](Prefix.lean) are `moveCenter` and `chargeExtra`. The effect of surplus in one moment can be absorbed by slack in the other.

Put $D=\sum_j D_j$. In the 126 or 296 plan replace the demand $F$ and $T\le M$ by **$T+D\le M$**. Keep the retained cutoff. Call this event $B^+_M$. The averaged analysis uses $W+D\le M+\sum_i Z_i$ in place of the old bound on $W$. The proof never conditions a part's uniform comparison on $D$. In the direct conditional calculation which already uses the actual images, one can substitute $W_j$ for $mP(7616)$ in the extra charge.

## Three earlier prefixes

The [separate replay](flexible.sh) regenerates three repeated-input histories, checks the earlier witness, source and opening basis hashes, then checks the trace and harmonic tables. It leaves the L2 response and common point out of the estimates. Each of these **fails** the original simultaneous column tests. Each passes the new 126-image test at $M=480\cdot10^9$, even using the worst positions in the permitted counts for each block.

| History | Columns missing a limit | Columns charged | Extra in billions | Worst 126 plus extra in billions | Previous conditional bound | New direct conditional bound |
|---|---:|---:|---:|---:|---:|---:|
| Constant | 65 | 9 | 0.151 | 467.852 | 0.8551% | 0.7262% |
| Alternating | 111 | 24 | 0.476 | 471.976 | 0.8862% | 0.7500% |
| Field | 173 | 64 | 1.804 | 473.991 | 0.8925% | 0.7574% |

The [exact record](flexible.log) distinguishes the charge independent of T2 from the smaller direct charge. Scores round upward. These are additional examples on the same reference tape, not samples of the random-setup law.

## Explicit sufficient estimates on earlier folds

Here is one way to finish the 1% diagnostic **if** local estimates on earlier folds can be proved. Both conditions in this section are open.

Use the variant with the [alternative conditional test](argument.md#retaining-a-previous-conditional-bound). Put $G=I\land\neg A_0$. For a block $b$ of retained images let
$$
 Z_b^+=1_G\left(\sum_{h\text{ retained in } b}
     (P_h(\min(x_h,7616))-\mu_h)\right)_+ .
$$
These terms are different from the centered variables on **designated** parts in the averaging proof. Use all 21 retained parts for the 126 plan or the first four rows of block 29 for the 296 plan. Each $D_j$ uses the bound independent of T2. Extend variables by zero when the prefix is absent.

* Require $\Pr[G\land\text{a retained cell exceeds }7616]\le100/10^6$.
* Require $\sum_b\|Z_b^+\|_8+\sum_j\|1_G D_j\|_8\le L$ under the actual law of the earlier setup and first passing draws. Dropping $1_{\neg A_0}$ from each term gives a stronger sufficient condition.

On $G$ away from a retained cutoff failure,
$$
 T+D\le464738597680+\sum_b Z_b^+ +\sum_j1_G D_j .
$$
This uses the fact that the sum at the cell means is fixed independent of which positions are designated. By Minkowski and Markov the remaining prefix cost is at most
$$
 100/10^6+\left(\frac{L}{M-464738597680}\right)^8 .
$$
There is no requirement that two different columns or blocks be independent.

| Plan | $M$ | Sufficient $L$ | Additive cost from the averaged calculation | Resulting upper bound if both inputs hold |
|---|---:|---:|---:|---:|
| Every fixed input | 490 billion | 9 billion | 0.9546% | 0.9906% |
| Spanning class | 480 billion | 5.5 billion | 0.9527% | 0.9912% |

[localTargets](Prefix.lean) checks the numerical implications. The direct task left on the prefix is to bound $\Pr[I\land\neg B^+_M\land\neg A_0]$. These local moment estimates are one sufficient route. The three examples above do not establish either input.
