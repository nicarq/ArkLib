# Two statistics that would suffice for a 1% L3 bound

## Target for the earlier folds

Fix an admitted root and ordinary query before the ideal setup and prover coins. Let $I$ be reaching the L2 search. If it has probability zero the event of interest is impossible. Otherwise work with the law of the earlier prefix **conditional on $I$**, including the actual reused setup, the earlier nonce selections and the packed physical input. Set
$$
 A=\sum_{j=0}^{511} a_j,\qquad B=\sum_{j=0}^{511} b_j .
$$
Here $a_j$ is the fixed price and $b_j$ the upper bound on the expected penalty of a valid local column certificate. Use [the fixed rule](averaging.md#one-rule-before-all-draws), or any other rule that makes a valid choice for each column from the earlier inputs. Keep the rule local to use the two-column interpretation below. The units are those of the [integer price table](../columns/table.txt).

It suffices to prove **both** inequalities for each root and query
$$
 \boxed{\quad\mathbb E[A+101B\mid I]\le496\,000\,000\,000,\qquad
 \operatorname{Var}(A\mid I)\le(1\,250\,000\,000)^2.\quad}
$$
Under these hypotheses and the [conditional price inequality](argument.md#charging-a-pass), the probability of reaching L3 and exhausting its 4,096 coefficient attempts given $I$ is at most $1/100$. The unconditional joint probability is at most $\Pr(I)/100$. The 1% target here is a diagnostic chosen for the calculation. It is not a protocol target or an end-to-end error budget. The general threshold tradeoff below allows other values.

The price inequality is needed even for unusual earlier inputs. The [fallback](averaging.md#one-rule-before-all-draws) makes the scalar hypothesis automatic on missing certificates, but also increases the cost. Another option is to restrict to prefixes with certificates and add the probability of the omitted prefixes separately.

## Proof

For a reached prefix let $p_0$ be the conditional probability of the joint event and put
$$
 t=(199/200)^{4096},\quad p=(p_0-t)_+,\quad
 K=509\,440\,000\,000,\quad x=A/K,\quad y=200B/(199K).
$$
The price calculation gives $(K-A)(p_0-t)\le200B/199$ whenever $A<K$. Since $B\ge0$ and $p_0\le1$, we always have $0\le p\le1$ and $(1-x)p\le y$, including $A\ge K$.

Take any real center $m$ and $0<c\le1-m$. From $(x-m-cp)^2\ge0$ and $p^2\le p$,
$$
 c(2(1-m)-c)p\le2cy+(x-m)^2.
$$
For a target $\epsilon>0$, the conditional moment conditions
$$
 \mathbb E[y\mid I]\le\epsilon(1-m-c),\qquad
 \mathbb E[(x-m)^2\mid I]\le\epsilon c^2
$$
give $\mathbb E[p_0\mid I]\le\epsilon+t$ by averaging. The proof permits arbitrary dependence of the two costs and the event. The center may depend on the fixed root and query. It must be fixed across the random prefixes when using this argument.

Use $m=\mathbb E[x\mid I]$, $c=1/40$ and $\epsilon=9999/10^6$. The first boxed threshold implies $m+\mathbb E[y\mid I]/\epsilon\le39/40$, since $200/(199\epsilon)\le101$. The second gives a normalized standard deviation below $249/100000$, whose square is at most $\epsilon c^2$. Finally $t\le10^{-6}$. This proves the claim.

[PairBudget.lean](PairBudget.lean) proves the scalar inequalities, the weighted finite average in `PairBudget.average`, the full conversion in the original units in `PairBudget.sufficientUnits` and the tail in `PairBudget.retryTail`. The hypotheses include nonnegative normalized weights summing to one, nonnegative penalties, the pointwise price inequality, and both moment bounds. These statements do not prove that the honest prefix distribution satisfies the hypotheses.

## Why two columns suffice

By linearity the mean condition uses just $\sum_j\mathbb E[a_j+101b_j\mid I]$. For the second condition let $\mu_j=\mathbb E[a_j\mid I]$. Then
$$
 \operatorname{Var}(A\mid I)=\sum_{j,k}
   \left(\mathbb E[a_j a_k\mid I]-\mu_j\mu_k\right).
$$
The finite square expansion is [twoColumns](PairBudget.lean). Equivalently, take two independent uniform column indices with replacement and evaluate both costs on the **same** earlier prefix. Multiply their mean product by $512^2$ and subtract the squared total mean. Equal indices have probability $1/512$. One must also handle distinct indices that use common response pairs, opening data or setup entries. Columns sharing no address can still depend on the same earlier masks and acceptance events.

An explicit center close to the true mean could avoid proving a sharp lower bound for the mean. In that version estimate the squared deviation around the chosen center in the general threshold tradeoff. The [degree-six bound](averaging.md) remains available if the variance criterion is too costly or too restrictive.

## What has been tested

[The 13 diagnostics](pairs.tsv) evaluate $A+101B$ **once per input**. The maximum is 492,849,925,852 on the field input. Its gap to the mean threshold is 3,150,074,148. None of these comparisons bounds a mean or a variance. There is no averaging across roots and no assertion that another prefix obeys the same ceiling.

The next useful calculation is a bound on the sum of the diagonal variances, followed by the covariance contribution from shared physical pairs and setup addresses. For distinct columns the three response pair sets overlap exactly when the column differences modulo 512 are $\pm1$ or $\pm2$. This follows by cancelling the invertible factor 171 in the [column layout](../residue/argument.md#column-layout). Thus 512 of the ordered pairs are diagonal, 2,048 more share response pairs, and 259,584 have disjoint response pairs. These last counts do not classify other common sources of randomness.
