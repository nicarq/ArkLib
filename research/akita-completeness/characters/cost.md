# Applying the digit estimate before L2 selection

## Result

Use the [mixed moment hypotheses](rows.md#experiment-and-sufficient-conditions). As in [the full-range calculation](../slices/cost.md), let $I$ be arrival at L2 search, $J$ arrival at L3 and $H$ exhaustion of its 4,096 coefficient attempts. Fix a plan before setup. With the new charge $D_*$ defined below, add the last column of this table to the probability of $I$ and the indicated exception. The result bounds $\Pr[J\land H]$.

| Plan | Additional root assumptions | Exception | Additive upper bound |
|---|---|---|---:|
| 126 designated images | None beyond the moment hypotheses | $T+D_*>400000000000$ | 0.004805 |
| 296 designated images | [Spanning conditions](../response/prices.md#the-spanning-class) | $T+D_*>400000000000$ | 0.004821 |
| 296 with the last four at maximum | Same | $D_*>0$ | 0.009193 |
| 296 with the last four at maximum | Same | $D_*>2141556560$ | 0.009332 |
| 300 designated images | [Earlier 300-image conditions](../unseen/argument.md#claim-and-scope) | $D_*>0$ | 0.004214 |
| 300 designated images | Same | $D_*>23588061040$ | 0.004823 |

Every additive term already pays the mixed moment exception. $D_*$ is independent of low-digit estimates in every plan. The final four rows use no actual T2 values. For arbitrary fixed inputs outside the moment conditions the earlier [general bound](../slices/cost.md#experiment-and-conclusion) remains available. No row by itself bounds the probability of the remaining exception. The 1% diagnostic concerns L3 only.

## Combining both bounds for an arbitrary fixed root

There is also a per-column version with no root restriction. Keep the [126-image general plan](../slices/cost.md#experiment-and-conclusion) and its choice of parts. For each column $j$ use the following local test. On the attained [L0 observations](rows.md#experiment-and-sufficient-conditions) and earlier fixed coins, consider the variation space of the setup tape that preserves those measurements. For each of the 15 nonempty position patterns in [the block table](rows.md#which-rows-are-needed), seek the stated number of blocks among 24 through 28. Require the selected raw T1 words, **before digit decomposition**, to be jointly surjective on this variation space. It suffices to require this only for their 128 scalar words per cell, at most 768 coordinates. One can use the stronger whole-row test. The choices for a column must be functions of these L0 observations and the pattern alone. Read no target T1 values to choose them. A column failing the test can always be declared inactive.

For each active column the retained-cell proof applies conditional on those observations. Surjectivity makes every target equally likely by translating the affine fibers, as in [rowCriterion](Characters.lean). Since activity is decided before T1, the probability of any **active** column violating its moment tolerances is bounded by the [same sum](law.md#averaging-and-the-exceptional-mass) with zero in place of the rank reservation. This claim does not assume that any column activates. One may alternatively activate every column on the sufficient root classes and pay the rank reservation once.

Take the earlier [deterministic cell charges](../slices/cost.md#charging-the-source) in all columns. At active columns also compute the new charges below using $\lambda=1$, and use the smaller of the two. Call the resulting sum $D_{\rm mix}$. Both candidate charges bound the same expected positive excess of the price above $aW_j$ on a passing proposal, given their respective assumptions. The selection may depend on the prefix but must precede the prospective L2 draw. Equivalently, select the associated pointwise upper bound before summing over columns. Use [adaptiveLoss and adaptiveCost](Characters.lean). There is no need to condition an image comparison on these choices. The earlier Jensen argument drops the resulting restrictions only after obtaining the nonnegative terms.

The [exact allowance](prefix_cost.log) with the full moment exception included gives
$$
 \Pr[J\land H]\le
 \Pr[I\land T+D_{\rm mix}>400000000000]+0.005111567076
 \le\Pr[I\land T+D_{\rm mix}>400000000000]+0.005112.
$$
At the same rounded allowance the new test contains every prefix the previous general test accepted, since $D_{\rm mix}\le D$. The improvement can vanish when there is insufficient rank. This is a mathematical reduction. The scripts certify sufficient classes and do not implement a general affine-fiber rank solver.

## New joint moment bounds

Use the [law](law.md) on its good event and the notation $L$ for the actual low deviation, $A$ for the first middle harmonic and $R$ for the remainder. Put $a_2,a_4$ equal to the earlier [harmonic moment bounds](../harmonics/argument.md#four-first-harmonics) and $v_R$ to the [remainder estimate](../harmonics/argument.md#remainder). The low and middle energies now sum to exactly $19264+L+A+R$. No parity correction is left outstanding. The [jointSecond and jointFourth implications](Characters.lean) give
$$
 \mathbb E(L+A)^2\le314704+a_2+1,\qquad
 \mathbb E(L+A)^4\le296808632440+6\cdot314704\,a_2+a_4+10^9 .
$$
Indeed the constant low contribution to the cubic cross term is $8241600\,\mathbb E A\le0$ by the earlier sign estimate, and the constant low contribution to $\mathbb E LA^3$ vanishes. All other mixed errors together are charged once at the relevant degree. We use $|\mathbb E L|\le1$ in the opening bound, weakening $10^{-16}$.

Retain the earlier high center $h$, variance bound $v_H$, fourth-root bound $m_H$, opening center $c$ and opening second-moment parameter $n$. Write $V$ and $F$ for the preceding two right-hand sides. Bound the second moment and fourth root of the sum with the high proxy by
$$
   v=(\lceil\sqrt{V}\rceil+\lceil\sqrt{v_H}\rceil)^2,\qquad
   u_4=\lceil F^{1/4}\rceil+m_H.
$$
This uses the triangle inequality. The high proxy has mean zero. Apply the [opening correction](../score/digits.md#the-sign-of-the-opening-correction) with $u_4,v,n$ and low mean bound one. In particular, for $n>0$ round the fourth root up from
$$
 u_4^4+\lceil4u_4^3/1000\rceil+6vn+8n\lceil\sqrt n\rceil+3n^2.
$$
Write $w$ for this upper bound on the fourth root, or $u_4$ if $n=0$. The remainder cap is again 7,520, below the 7,720 allowed by the [existing prices](../slices/cost.md#prices).

## Price and transfer

Use the same per-cell prices, designated parts, upper prices $U_i$, means and statistic $T$ as in [the previous experiment](../slices/cost.md#charging-the-source). At column $j$ use
$$
 u=19264+c+h+224\,1_{80\le j<272}
          +14336\,1_{\text{maximum plan and }j<32},\qquad
 Q'_j=10^9 v_R+k(w+(u-u_*)_+)^4 .
$$
The last term in $u$ pays for the discarded image cell in each of the first 32 columns in the maximum plan. Let $Q_j=10^9\cdot33000+k w_*^4$ at the same price row. Fix $\lambda=47/50$ and sum over the priced cells,
$$
        D_*=\sum_{j,i}\left\lceil U_i\left(\frac{Q'_j}{\lambda Q_j}-1\right)_+\right\rceil .
$$
On the designated cutoff event's complement this gives $\sum_j W_jQ'_j/Q_j\le\lambda(W+D_*)$, where $W_j$ sums the actual prices in the column and $W=\sum_j W_j$. See [charge](Characters.lean). This is an analytical choice of rate. It does not modify the protocol.

With $p=(\Pr[J\land H\mid\text{prefix}]-\tau)_+$, the [previous conditional inequality](../slices/cost.md#charging-the-source) gives
$$
     (K-a(W+D_*))p\le\lambda b'(W+D_*).
$$
The factor $200/199$ in $b'$ transfers the prospective expectation through the L2 search. Nothing in the mixed moment calculation presumes covariance is preserved by selection. On the exceptional prefix event charge one instead, using the joint bound $4.2\cdot10^{-7}$ from [the earlier draws](law.md#averaging-and-the-exceptional-mass).

In the [sixth-degree calculation](../unseen/cost.md#a-tighter-scalar-inequality) replace $p_*,c$ by $\lambda p_*,\lambda c$ and retain the sixth-power coefficient and all image charges. The hypotheses on the two coefficients remain valid. Apply the previous nonnegative per-part estimates before dropping any unrelated event. [prefix_cost.py](prefix_cost.py) uses rational arithmetic, reuses the original price tables and includes the rank, designated cutoff, final power and new exception before rounding once to parts per million. [Other budgets](prefix_cost.log) are available. The new charge has a different threshold from the previous one, so comparing the two additive terms alone does not compare the total failure rates.

## Sufficient limits that force zero charge

A simple stronger test dispenses with the per-column cost sum. Require the following in each relevant column.

| Quantity | Sufficient bound |
|---|---:|
| High center $h$ | 640 |
| Ceiling of the high standard deviation bound | 35 |
| High fourth-root bound $m_H$ | 52 |
| [Middle linear sum](../harmonics/argument.md#four-first-harmonics) $L_1$ | 2 |
| Middle matching sum $P_1$ | 8, with nonnegative minimum cost |
| Middle remainder second moment $v_R$ | 31,700 |
| Opening center and second-moment parameter in columns 0–239 | $c\le4816,\ n\le157353$ |

Other columns have $c=n=0$. The two middle sums use real units. Their recorded numerators are scaled by $10^9$. These inequalities imply $a_2\le285494$ and $a_4\le244544729536$. The [five price checks](prefix_cost.log) give $w\le1192$ with opening and $w\le1072$ without. Even after the center gap, the largest ratio $Q'_j/Q_j$ is at most 0.939420. Increasing only the center bound to 641 makes the 0.94 check fail on one price row. This tests the sufficiency of the constants, not the necessity of a cap on any protocol value.

All [seven reconstructed sources](source_cases.log) meet these limits. The largest price ratio using their measured inputs is at most 0.927562. These tests say that the **remaining statistic** vanishes on those sources. They do not certify the mixed moment event on any specified tape. The moment guarantee averages over setups. To complete even the L3 part we still need to bound how often honest prefixes exceed the cost budget, or equivalently for the zero-budget rows how often $D_*>0$. The sufficient limits give a more restrictive event one could bound instead.
