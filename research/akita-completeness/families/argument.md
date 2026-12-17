# A retry bound using one group at a time

## Statement

Fix any admitted root and ordinary query independently of the ideal setup and coins. Use the [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) with no offloading and the [uniform setup model](../fullrank/review.md#why-the-setup-comparison-is-exact-here). Repeated addresses denote the same draw. Independent ideal outputs are available at fresh labels. Let $I$ denote reaching the L2 coefficient search. Let $J$ denote reaching L3 and exhausting all 4,096 coefficient proposals there. This section concerns that joint event.

At a completed earlier history, use a valid [column certificate](../variance/argument.md#probability-space). Let $A$ denote the sum of the fixed prices and $B$ the sum of bounds on the expected penalties. With $K=509440000000$, $\kappa=200/199$ and $\tau=(199/200)^{4096}$, the price argument gives

$$
 p=(\Pr[J\mid\text{completed earlier history}]-\tau)_+,\qquad
 0\le p\le1,\qquad (K-A)p\le\kappa B .
$$

It already covers the common L2 proposal, first-passing selection, the one shared opening point and fresh L3 attempts. Use $A=K,B=0$ as a fallback without a certificate. Choose any real $m<K$ on each history, for instance from the L2 input. Define

$$
 h=K-m,\qquad X=(A-m)/h,\qquad Y=\kappa B/h .
$$

Then $(1-X)p\le Y$ even when $A\ge K$. All quantities are finite on the experiment considered here. In particular **$m$ may vary with the earlier history**. For any probability law on the completed histories, assume

$$
 E X\le d,\quad 0\le E Y\le b,\quad
 \mathrm{sd}(Y)\le t,\quad
 \|X\|_2\le u,\quad \|X\|_4\le v,\quad \|X\|_8\le r
$$

with nonnegative bounds. The following estimate requires no independence hypotheses on these costs.

$$
 \boxed{
 E p\le b(1+d+u^2+uv^2+2v^4)
       +t(u+v^2+vr^2+2r^4)+2r^8 .
 }\tag{1}
$$

For the law given $I$ the bound plus $\tau$ controls $\Pr[J\mid I]$. If $I$ is impossible, $\Pr[J]=0$. If a stop depends on setup directions intended to be hidden, extend the unused draws and drop that stop in the joint event. One may use the larger reached event for the calculation and multiply by its probability. Conditioning on a stop that reveals those directions needs a separate justification.

## Proof of the inequality

Set $G(x)=1+x+x^2+x^3+2x^4$. It is positive on the real line because $2G(x)=(1+x)^2+(x+x^2)^2+1+3x^4$. Also

$$
 1-(1-x)G(x)=x^4(2x-1)\le 2x^8 .
$$

Indeed $2x^4-2x+1=2(x^2-2/5)^2+(8/5)(x-5/8)^2+11/200$. Multiplying the price inequality by $G(X)$ and using $0\le p\le1$ gives $p\le YG(X)+2X^8$. This is valid for negative $X$ as well. A finite even-length geometric series beginning at degree zero can have the wrong sign below $-1$.

For $f=X,X^2,X^3,X^4$ use $E[Yf]\le (E Y)E f+t\|f\|_2$. The four respective upper bounds for $E f$ are $d,u^2,uv^2,v^4$. The upper bounds for $\|f\|_2$ are $u,v^2,vr^2,r^4$. The third entries follow from Cauchy–Schwarz on $X\cdot X^2$ and $X^2\cdot X^4$, respectively. Summing proves (1). The weighted finite proof is [Marginal.average](Marginal.lean). It uses the pointwise inequality, nonnegative weights and the displayed moment bounds.

For comparison, the positive quadratic $1+x+2x^2$ leaves residual at most $x^4$ since $x^4-(1-(1-x)(1+x+2x^2))=x^2(1-x)^2$. The same calculation gives $E p\le b(1+d+2u^2)+t(u+2v^2)+v^4$. See [Marginal.four](Marginal.lean).

## What would suffice across all earlier folds

A sufficient budget for a 1% L3 diagnostic is

| $d$ | $b$ | $t$ | $u$ | $v$ | $r$ |
|---:|---:|---:|---:|---:|---:|
| 0.005 | 0.0093 | 0.00065 | 0.15 | 0.20 | 0.30 |

The right side of (1) plus $10^{-6}$ is 0.00991926. [Marginal.budget](Marginal.lean) checks the 1% inequality and [PairBudget.retryTail](../harmonics/PairBudget.lean) bounds $\tau$. This is an implication for arbitrary honest witnesses. The moment hypotheses have yet to be proved over the reached law. A useful feature of rescaling is that a large fluctuation of the price center between two histories need not itself incur a variance cost.

There are two ways to use (1). One can apply it on the whole reached law with $X,Y$ computed from each history. Alternatively, apply it conditionally before reading the T2 images and average the resulting upper bound. The conditional route avoids requiring small variation of the normalized penalty mean across earlier observations. In that route the statement is

$$
 \Pr[J]\le E[{\bf1}_I\min(1,\tau+\Lambda(S_2)+D)] . \tag{2}
$$

Here $\Lambda$ is (1) for the reference group laws below. $D$ is their total marginal discrepancy from the actual conditional laws. One can condition on more than $S_2$ to bound $D$ if the remaining uniformity is justified. Use the value one for the whole integrand inside the indicator on an observation lacking the necessary hypotheses. The omitted mass is then charged explicitly, as in [EarlierSetup.badMass](Uniform.lean). Observations may have arbitrary probabilities. The three saved observations do not supply those probabilities.

## Computing the reference bound from the L2 input

For the three cases, use the [earlier local rule](../variance/argument.md#choosing-a-price-without-consulting-a-hidden-value) with all 300 images unobserved. Remove **every** T2 image cell before choosing the offer. Keep 224 for each of the 192 binary cells, including both D2 and B2 outputs, regardless of their dependence. The remaining response moments and opening basis are computed from $S_2$. The menu is fixed from these data. It uses the nominal image mean to choose the penalty ratio and cut, then uses the actual energy to compute each price. The numerical bound can be computed without reading a single realized T2 image. The [prices](prices_all.py) use the same proposal law and thresholds as before.

Group $g$ consists of columns $8g,\ldots,8g+7$ for $0\le g<64$. It contains $n=4$ or $5$ whole images at indices $u$ with $(414+u)\bmod64=g$. Let the reference marginal of each group be the uniform tuple of its images. Each group may use its own conditional rank calculation. There is no requirement for simultaneous uniformity of two groups. Within a group the eight digits of one word need not be independent.

On the full digit grid $P_g$ the eight columns are independent and their image energy distribution is given by the [integer counting polynomial](../variance/argument.md#the-digit-grid-and-the-field-law). The reference field law $Q_g$ satisfies $dQ_g/dP_g\le D_n=q/(q-99\cdot128n)$, where $q=2^{32}-99$. Let $A_g,B_g$ be the two group prices. Set $m_g$ to the sum of the eight floors of grid mean column prices for $A$, and $m=\sum_g m_g$. For $k=2,4,8$ take

$$
 M_k=\sum_g\left\lceil (D_n E_{P_g}(A_g-m_g)^k)^{1/k}\right\rceil,\qquad
 L=\sum_g\left\lceil (D_n\operatorname{Var}_{P_g}(B_g))^{1/2}\right\rceil .
$$

The $n$ in each summand belongs to that group. Use the density once on the entire nonnegative centered power, then Minkowski to get $\|A-m\|_k\le M_k$. For $B$ one may use the grid mean as the comparison center within each group, then apply Minkowski to $B_g-E_{Q_g} B_g$. This gives $\mathrm{sd}(B)\le L$. These steps allow arbitrary dependence between groups. See [sumBound](../reference/Reference.lean) applied to absolute deviations, with zero terms omitted, and the [group density estimates](../variance/GroupMoments.lean).

For $F=A,B$, compute $f^+$ by summing the group grid means and adding an upper bound for $\sum_g\sqrt{(D_n-1)\operatorname{Var}_{P_g}(F_g)}$. This is the earlier density comparison. Now use

$$
 d=(a^+-m)_+/h,\qquad b=\kappa b^+/h,\quad
 t=\kappa L/h,\qquad(u,v,r)=(M_2,M_4,M_8)/h .
$$

All computations use integers and rationals with upper rounding. [marginals.tsv](marginals.tsv) gives the unscaled values and six parameters rounded up to parts per million for display. The final probabilities use the full rational parameters. The [older second-order comparison](prices.tsv) also uses the 11 dependent pairs identified in the [setup calculation](setup.md). The two marginal bounds are independent of that pair count.

## Allowing imperfect group laws

Fix the earlier data on which the prices and the target marginals depend. Write $P_g^{\rm real}$ for the actual conditional law of group $g$ and $Q_g$ for its desired law. Define

$$
 D=\sum_g d_{\rm TV}(P_g^{\rm real},Q_g).
$$

This sum may exceed one. To see (2), draw the actual joint vector. For each group apply a coupling kernel to its observed value. In a finite alphabet put $\min(P(x),Q(x))$ on each diagonal entry. If the mass remaining is $t>0$, take the outer product of the remaining row and column masses divided by $t$. Their supports are disjoint. Dividing each row by $P(x)$ for positive rows gives the kernel. The output marginal is $Q$ and the mismatch probability is exactly total variation. Zero rows are irrelevant. These identities are checked in [GroupCoupling.mismatch, residualRows and disjoint](Coupling.lean).

Each changed group is charged once. The union bound requires no independence of the mismatch indicators. Keep $p$ only when every group agrees and set it to zero otherwise. On agreement its price inequality uses the reference vector, and off agreement it still holds since $Y\ge0$. Apply (1) to this truncated variable on the coupling. The expectation of the original $p$ is at most the result plus $D$, as in [truncate and lift](Coupling.lean). This construction never asks an honest prover to run on an artificial image vector.

For the three verified observations the rank proof supplies $D=0$ on the indicated fibers. With the same reference costs, a **sum** of at most 953 parts per million would still fit 1%. With only the general six-parameter budget, 80 parts per million suffice. These are tolerances. There is no estimate of $D$ here for a general root. If a group is forced to be zero, comparison to a uniform tuple can be useless. Charging such cells at their actual fixed cost and recomputing the reference price is permissible.
