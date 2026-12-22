# One signed list and both rejection thresholds

The input of [the fixed-total comparison](rounding.md) is a list of at most 372 integer magnitudes between zero and 16. On this support let $X=\sum_i\varepsilon_i a_i$ for independent fair signs. Negacyclic signs are absorbed into these signs on this one rotation. Let $v=\sum_i a_i^2$. For $0<p\le 1/50$ write
$$
 D=\prod_i \left[1+p\,(a_i^2/256)(1-a_i^2/256)\right].
$$
This auxiliary factor only appears in the one-attempt calculation. It is unrelated to the pooled response charge. We need to bound
$$
 2^{60}\big(\Pr[X\ge496]+\Pr[X\ge529]\big)/D
$$
for every such list. By symmetry the sum of probabilities is the probability of falling outside the actual interval.

## Table state

For $0\le v\le110\cdot256$ and maximum permitted magnitude m, [steps.cpp](steps.cpp) computes upper bounds U and W, both divided by D and scaled by $2^{60}$. U counts the upper tail at t. W counts the upper tails at t and $t+33$ together on a single list. We need W at $m=16,t=496$. At positive t we always have $U\le2^{59}$ and $W\le2^{60}$ as valid ceilings.

The m = 0 table is zero at positive t. Either tail at t is empty for $t>372m$ or $t^2>372v$ at positive t. For $t>1664$ use one unit in U and two in W. Indeed the moment generating function of X is at most $\exp(s^2 v/2)$ by the series of $\cosh$, so for positive v the probability is at most $\exp(-t^2/(2v))$. The exponent has magnitude at least 48 and $(27/10)^{48}>2^{60}$. The v = 0 case is empty.

The only nonpositive thresholds needed are $t=-u$ with $0\le u<16$. Use the [central atom bound](../../columns/argument.md#a-bound-indexed-by-variance) in U before discount. If $v>372u^2$ and $m>u$, at least $\lceil(v-372u^2)/(m^2-u^2)\rceil$ signs have magnitude above u. The center is an antichain in those signs. Use the scaled upper central binomial proportion with upward rounding on each odd step and equality on each even step. Otherwise take the full unit, also valid on impossible states. For W take the sum of this upper bound and U at $33-u$, capped at the full unit. The two events after reflecting the second are disjoint, including when $u=15$. The undiscounted ceiling for the first event is valid since $D\ge1$.

## Two recursions

For either table at positive t, handle the case of no magnitude m by the row with maximum $m-1$. If $v\ge m^2$, the case of at least one such magnitude uses the two states at $v-m^2$, with thresholds $t-m$ and $t+m$, still allowing m. Sum the two bounds and multiply by $1/(2d)$, with $d=1+p(m^2/256)(1-m^2/256)$. Removing this sign divides the product D by d. Take the larger ceiling over the cases.

When $m\ge2$, $v\ge2m^2$ and $t>m$, also use the following maximum.

* Skip m as before.
* For exactly one copy remove it as before and use maximum $m-1$ in both branches.
* For two or more copies use the three states at $v-2m^2$, thresholds $t-2m,t,t+2m$, maximum m, with weights $1,2,1$ divided by $4d^2$.

Each recursion covers every actual list. Use their minimum when both apply. The two-step condition keeps $t-2m\ge1-m$. At each positive threshold W can also take the sum of the two U bounds. Induction on v and then m proves both inequalities. The same support and signs enter both tails in W.

The ring buffer has 513 variance slices, so neither positive decrement can overwrite a predecessor. The multipliers are rounded upward on the $2^{-29}$ grid and the final multiplication is rounded upward to a whole probability unit. Input sums are bounded by $4\cdot2^{60}$, the product fits in 128 bits and the result fits in 64 bits. For larger v use the sum from [the original recursion](../../columns/signs.cpp), checked against [the pinned digest](../../columns/signs.sha256). This remains an upper bound after division by D.

## The energy grid

Each row of [knots.txt](knots.txt) supplies $1000p$, a tail ratio in millionths, and the initial nonnegative integers $u_k$. Extend to 375 integers by multiplying by that ratio and taking ceilings. For $0\le k\le372$ and $s\in\{0,1/256,\ldots,255/256\}$ use
$$
 B(k+s)=(1-s)u_k+s u_{k+1}
 -s(1-s)\frac{p}{1-p}\big(2u_{k+1}-u_k+2u_{k+2}/5\big).
$$
These lists came from numerical linear optimization. Only the displayed rational formula and the exhaustive integer inequalities in [reprice.py](reprice.py) are used for the bound. In particular $B(v/256)$ dominates the corresponding signed ceiling for every integer $0\le v\le95232$.

The proof combines a written recursion, finite checks and [the Lean exchange lemmas](../pool/modules/GridRounding.lean). The C++ recursion, the combinatorial map on actual supports and the application to the sampler remain outside those lemmas.
