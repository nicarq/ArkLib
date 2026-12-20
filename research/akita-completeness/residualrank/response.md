# Pooling the response before charging the excess

For the [same fixed request and ideal law](../general/README.md), the no-merge reference for joint L3 exhaustion falls to **3,899,691 ppb**. The remaining **100,309 ppb** must cover both the image and response costs. This gives a sufficient test. The actual expectations remain open. No proof field or retry limit changes.

## One raw proposal

Keep the [column prices and allowances](../general/README.md#where-the-two-extra-costs-come-from), $V=\sum_j W_j$, $S=512\cdot10^9$, $\alpha=3/5$, $\beta_0=37/25000$, $\gamma=200/199$ and $\beta=\gamma\beta_0$. Set
$$
 M=509958579976,\quad g=S-\alpha M,\quad t=1-g/(100S),\quad
 p=\beta M/g,\quad c=\beta S/(\alpha g),\quad h=\alpha/g.
$$
Here $M$ is the [exact inventory](../collective/mixture.py) of rounded allowances. The new denominator uses $S$ even though the retry cutoff is $t$.

At a reached L2 history $h_2$, take the selected conditional mean $y$ of $1_{R_3}(q_3^{4096}-t^{4096})_+$. For one raw L2 pass with $a=\alpha V\le tS$ put
$$
 P=\min\{S-a,(\textstyle\sum_j C_j-a)_+\}.
$$
Put $P=0$ on a stop or when $a>tS$. For $a\le tS$, the [pooled proposal inequality](Response.lean) gives
$$
 (S-a)(q_3^{4096}-t^{4096})_+\le P.
$$
Indeed for $q_3\ge t$ use the chord from $t$ to one and $(S-a)(q_3-t)\le(1-t)(Sq_3-a)$. A cheap column can now offset an expensive column on the same draw. The [first passing comparison](../directl3/marginal.md) gives, when $a\le tS$,
$$
 (S-a)y\le\gamma\mathbb E_{\rm raw}[P\mid h_2]\le\beta V+u,
 \qquad u=\gamma(\mathbb E_{\rm raw}[P\mid h_2]-\beta_0 V)_+.
$$

## The response multiplier

Use the [same centered prices, weights and polynomial charges](../general/README.md#reducing-the-degree-of-the-test) with the new $p,c,h$. Let $A$ be the uncapped sum and $x=h\sum_i z_i$. As before $A$ covers $L(x)$ plus any tangent to $H$ at $s\in[43/200,99/100]$. The correction in the degree-twelve image charge still has coefficient seven.

If $x\ge99/100$, the tangent at $99/100$ alone covers one. Otherwise $V\le M+gx/\alpha$ gives $a\le tS$ and
$$
 (1-x)(y-p)\le cx+u/g.
$$
For $x\le4/5$, [reserve](../general/General.lean) and the tangent at $\max(x,43/200)$ give $(1-x)(A-p)\ge cx$. Hence $y\le A+u/[g(1-x)]$. For $4/5\le x\le99/100$, multiply the displayed inequality by five and use $y\le1$ to obtain
$$
 y\le p+(5x-4)(1-p)+5cx+5u/g.
$$
The tangent at $15/16$ covers $(5x-4)(1-p)+c(4x-4x^2/3)$. Use $p\ge0.0036$, $0\le c\le0.0062$ and $4x-4x^2/3\le8/3$, then compare affine functions at $4/5$ and one. [Response.lean](Response.lean) verifies these inequalities assuming the stated support and reserve bounds.

Thus take $D=0$ at $x\ge99/100$, $D=u/[g(1-x)]$ at $x\le4/5$, and $D=5u/g$ elsewhere. After proving $y\le A+D$ one may cap individual charges at one since $y\le1$. A separate upper bound $B$ on this new $y$ permits the earlier fallback $\min(D,(B-L)_+)$ with $L$ a lower bound on the recomputed capped charges. A bound for the old, larger retry cutoff needs the difference of the two retry powers added first.

## Integrating the test

Use $d=1.003291$ for early selection. The [L0 and L1 failure bounds](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) give $[(1-0.0032792826)(1-0.0000000015)]^{-1}<d$. Recompute all image charges and reference means with the new constants. The earlier spectral upper bound still holds because $p,c,h$ only decrease in the absolute-coefficient estimate. With the [expanded tests on 56 positions](README.md#charging-the-comparisons), use $d$ in the positive excesses for the other 104 positions. Including the earlier error allowances, zero-rank exceptions and the new mean bias fees in the rounded reference gives
$$
 \Pr[H_3]\le0.003899691+\mathcal L_T+\Delta_{104}+\mathbb E[1_{R_2}D].
$$
For a sufficient test on a single raw draw per level through L2, keep the same setup, assign zero across stops and let
$$
 D_0=\mathbb E_{\rm initial}[(P-\beta_0 V)_+]/S.
$$
Moving the positive part inside the raw mean and restoring early selection gives $\mathbb E[1_{R_2}D]\le(5d\gamma S/g)D_0$. If both unresolved image terms vanish, $D_0\le8006\cdot10^{-9}$ suffices. The [exact calculation](response.py) runs from `columnlaw/sparse` with `python3 -B ../../residualrank/response.py`. It uses the existing reference moments. The selected-law transfer and application to the honest sampler remain written arguments.

## Carrying a later failure

At each reached L3 history use the [first-success assumptions](../halfrows/transport.md#any-finite-chain-with-shared-setup). Write $m$ for the joint mass of a raw pass followed by a mark, with a mark allowed to be a conditional loss between zero and one. Thus $0\le m\le1-q_3$. Put
$$
 Z=q_3^{4096}+m\sum_{i=0}^{4095}q_3^i.
$$
At $a\le tS$ we have
$$
 (S-a)(Z-t^{4096})_+\le P+Sm .
$$
At $m=0$ this is the pooled proposal inequality. At $m=1-q_3$ the right side covers $S-a$ since $P\ge Sq_3-a$. Interpolate by convexity in $m$, with the single point at $q_3=1$ already covered. [The Lean proof](Response.lean) uses the upper line obtained by taking the positive part of the exhaustion excess before adding the mark.

Apply the raw comparison to $P$ only. Add $S\mathbb E[1_{R_3}m\mid h_2]$ to $u$ in the response estimate, keeping the actual selected law in this term. At $x\ge99/100$ the tangent still suffices because $Z\le1$. The uniform multiplier five gives
$$
 \mathbb E[1_{R_3}Z]\le0.003899691+
 \mathcal L_T+\Delta_{104}+\frac5g\mathbb E[1_{R_2}u]
 +\frac{5S}g\mathbb E[1_{R_3}m].
$$
Marking subsequent L4 exhaustion bounds $\Pr[H_3\cup H_4]$, with any other counted stop charged explicitly. The exhaustion-only fallback and 8,006 ppb sufficient test do not pay for the added mark. This leaves the selected mass of later failures to bound.
