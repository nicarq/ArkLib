# Transporting the honest witness distribution through nonce selection

## Any finite chain with shared setup

At one reached history let $q$ be a proposal's rejection probability and $A(h,j)$ the joint probability of passing and going to child history $j$ in **one raw draw**. Histories retain the setup and all earlier values needed by the next law. Include fresh downstream randomness conditionally on the successful candidate. The kernel may have row sum below $1-q$ when some successes end the experiment without the event of interest. A stop being counted must be assigned a child of loss one.

Suppose attempts are independent and identically distributed conditional on the history, and a successful draw determines the continuation law without the rejected candidates. For a continuation cost $0\le f(j)\le1$, put $x=\sum_j A(h,j)f(j)$, so $0\le x\le1-q$. With $N$ tries define
$$
 G_N(q)=\sum_{i=0}^{N-1}q^i,\qquad z=q^N+G_N(q)x .
$$
This is the cost of exhaustion or the first success followed by the mark. The upper bound also holds with a common upper value of $x$ across indices. For the kernel form use a common dominating kernel satisfying the same mass limit, or include the index dependence explicitly. Direct substitution of an index-specific raw law is unwarranted.

For any $0\le a<1$,
$$
 (1-a)(z-a^N)\le(q-a)_++x .
$$
At $x=0$ this is [exhaustionChord](../directl3/Direct.lean). At $x=1-q$ the identity $G_N(q)(1-q)=1-q^N$ gives $z=1$ and the right side is at least $1-a$. Interpolate in $x$. This remains valid at $q=1$. See [selectedChord](HalfRows.lean).

Choose $a_i(h)$ using the current history. Start from the initial mass $w_0$ and propagate the raw kernels with weights
$$
 w_{i+1}(j)=\sum_h\frac{w_i(h) A_i(h,j)}{1-a_i(h)}.
$$
The weights need not sum to one. The total loss through $m$ folds is bounded by
$$
 \sum_{i<m}\sum_h w_i(h)\left(a_i(h)^{N_i}
     +\frac{(q_i(h)-a_i(h))_+}{1-a_i(h)}\right)
 +\sum_j w_m(j) f_m(j).
$$
[transport and chain](HalfRows.lean) prove the finite comparison and telescoping sum. Arbitrary finite history spaces fit a common space using disjoint union and zero mass. Taking the terminal cost to be any event indicator bounds its joint probability with reaching the terminal, also charging prior exhaustion. This expresses the missing distribution estimates under one proposal per level, retaining the dependence on the original setup. Large local debits can still make it vacuous.

## Application to L3 and L4

Use the [admission test](../admissionlaw/selection.md#what-to-measure) with $\eta=646/10^6$ and $N=4096$. At each reached L3 history, $x$ now denotes the probability of a raw L3 pass leading to an uncovered L4 input. Coverage includes the energy test $E\le25{,}033{,}103$ and the alternative correlation test in that note. One can also mark successful successors by $(f-\eta)_+/(1-\eta)$ for an exhaustion ceiling $f$. This retains the actual images, partial openings and digit correlations. The joint conditional cost is at most $\eta+(1-\eta)z$.

Let $X=\mathbb E[1_{R_3} x]$ under the actual reached law and $Z=\mathbb E[1_{R_3} z]$. The earlier [one-column experiment](../directl3/marginal.md#the-statement-on-the-initial-law) bounds the expectation of $(q-a)_+$ on this law by $\gamma D_{\rm init}$ at $a=399/640$, where $\gamma=(251/250)(200/199)$. Thus
$$
 Z\le a^N+\frac{\gamma D_{\rm init}+X}{1-a},\qquad
 \Pr[H_3\lor H_4]\le \eta+(1-\eta)Z .
$$
[reachedLaw and joint](HalfRows.lean) check the averaging and the second inequality. The coefficient on $X$ in $Z$ is $640/241$. The [old cutoff](../directl3/README.md#relation-to-the-full-task) used 50 on histories with $q\le .98$ and paid for the rest separately. The new variable includes all histories. They are different charges.

With the same [early selection assumptions](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2), $X\le\gamma X_{\rm init}$, where $X_{\rm init}$ uses a single proposal at L0 through L2 with all reach indicators, then the same raw mark. For a **1% two-level diagnostic** it suffices that
$$
 D_{\rm init}+X_{\rm init}\le 0.003493047 .
$$
Alternatively $D_{\rm init}\le0.001492$ and $X\le0.002019147$ suffice. These are targets. No estimate here establishes that either test holds for every honest root.

## Charging the mark against the shared image prices

Use the [140-image test](README.md#the-price-of-140-images). At a raw passing L2 proposal let $y=(z-t^N)_+$, $0<t<1$. Then $0\le y\le1$ and
$$
 (t-q)y\le x .
$$
For $q\ge t$ the left side is nonpositive. Otherwise $y\le G_N(q)x$ and $(t-q)G_N(q)\le1$. See [selectedCap and truncatedMark](HalfRows.lean).

Let $S=512U$, $K=tS$, $\alpha=3/5$, $\beta=(37/25000)(200/199)$. At the L2 history set $p=\mathbb E[1_{R_3}y\mid h_2]$ and $u=\mathbb E[1_{R_3}x\mid h_2]$ on the selected law. Multiply the [raw energy comparison](../directl3/images.md#averaging-before-selection) for $Sq$ by $y$. Charge the penalty using $y\le1$ and the first-pass factor $200/199$. The intercept stays multiplied by $p$, and the mark stays on the actual law. With $w=W_{\rm all}+D_{140}$ this gives
$$
 (K-\alpha w)p\le\beta w+S u .
$$
This uses the cutoff restrictions on the designated images. The scalar step is [proposalCost](HalfRows.lean).

On the budget event let $w\le M+\Delta$, $g=K-\alpha M>0$, $d=\alpha\Delta/g$, $p_*=\beta M/g$, $c=\beta K/(\alpha g)$ and $v=Su/g$. Then $(1-d)(p-p_*)\le cd+v$. For $0<r<1$ define
$$
 L_r=\frac54+\frac{507}{500}\frac{3125}{46656r^5(1-r)},\qquad
 f_r(d)=p_*+c(d+\tfrac54d^2)+L_r d^6 .
$$
When $p_*\ge c/5$ and $0\le c\le7/500$,
$$
 p\le f_r(d)+v/(1-r).
$$
For $d\le r$ apply the [reciprocal comparison](../unseen/Binary.lean#L149) at $d$ to $p-v/(1-r)$. For $d\ge r$ use $p-p_*+c\le507/500$ and $d-r\le3125d^6/(46656r^5)$. Apply the same comparison at $r$ after subtracting $v/(1-r)+(L_r-5/4)d^6$ from $p$. The original polynomial increases on $[r,\infty)$. [sixthBound, charge, average and prefixMark](HalfRows.lean) check these inequalities including the weighted average for dependent image groups.

Average $f_r$ by the same local comparisons as for L3, replacing only the sixth coefficient. Pay for histories over budget once. Since $\mathbb E[1_{R_2}u]=X$, the extra coefficient is $S/(g(1-r))$. At $M=520U$, $t=.995$, $r=.13$, [rounding upward](prices140.log) gives
$$
 Z\le 0.004123632+\Pr[R_2,\ T_{140}+D_{140}>520U]+2.980682 X.
$$
For example a zero budget exception and $X\le0.001756$ would suffice for the 1% diagnostic. A nonzero budget exception consumes the same allowance. This route and the one-column route above are alternatives. Neither proves the frequency of the remaining expensive histories.
