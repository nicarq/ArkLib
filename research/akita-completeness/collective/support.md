# Pricing the full column under the raw proposal

Fix an L2 history and all data used to choose bounds. Keep the shared proposal signs, masks and the single opening point in [the original experiment](../directl3/argument.md#experiment-and-target). Use [the same notation](README.md#from-the-l2-history-to-an-affine-inequality). Each alternative for a column gives an integer center $s$ including **all actual images**, a remainder cap $b$ with $\mathbb E R^2\le v$, and a fourth norm bound $w$ on $Z'$. On a pass
$$
 E\le s+|R|+|Z'|,\qquad |R|\le b.
$$
These moment bounds hold under the raw draw before selection. Use $L=U R^2+k|Z'|^4$ and $m=Uv+kw^4$. The replay uses the [archived harmonic and raw-middle estimates](../columnlaw/exact/charge.py), [opening tuples](../columnlaw/exact/exact.md) and [actual low-digit bounds](../columnlaw/exact/mod8.md). It never uses the hypothetical ideal low fourth moment. The split harmonic route uses $b=4710$, the unsplit route $7520$, and the raw-middle route zero. If an estimate is unavailable the constant upper price $S$ is always valid. Replaying an archived estimate relies on its source hypotheses.

## An upper envelope

Let $j_0=\max(0,\lceil s/50\rceil)+1$. For $j\ge j_0$ use the [existing integer lower penalty](../columnlaw/sparse/price.py) at gap $50(j-j_0)$,
$$
 x_j\le\min_{0\le z\le\min(b,50(j-j_0))}
       Uz^2+k(50(j-j_0)-z)^4 .
$$
If the rounded energy index is $j>j_0$, its gap above $s$ is at least $50(j-j_0)$. Thus $L\ge x_j$ by truncating $|R|$ at the gap. For all smaller indices use the first point with penalty zero. The last point covers the whole constant tail. Use just the constant price when $50j_0\ge142500$.

Compute the upper concave hull of $(x_j,C(50j))$, continued horizontally at the last price. [support.py](support.py) verifies every input point lies below the interpolant and successive slopes decrease and stay nonnegative. Any segment extended in both directions dominates all points. This yields a nonnegative affine majorant $C(E)\le A+B L$ for an actual draw. There are two ways to use the same hull.

## A direct trial at one history

The [extended replay](../middlebound/README.md) keeps the following trial unchanged and adds tighter moment choices for the six earlier misses.

Set $r=3997/10^6$. Evaluate the upper hull at $\gamma m/r$. The segment there gives the value $A+B\gamma m/r$. On the horizontal tail use the constant. Round upward. Minimize per column over the available $(s,b,v,w,k)$ **using only the history**. Put $A_*=\sum_j A_j$ and $B_*=\gamma\sum_j B_jm_j$ for those choices. The chosen lines need no independence across columns. [`proposalCost`](../halfrows/HalfRows.lean) and first-passing transfer give
$$
 (K-A_*)y\le B_*+Su .
$$
If the sum of the rounded quotes is strictly below $K$, then $A_*+B_*/r<K$. By [`trial`](Trial.lean), $y\le r+Su/(K-A_*)$. For $x=0$ this bounds conditional L3 exhaustion by $r+t^{4096}<0.004$. It does not bound the L4 mark without a margin for its denominator.

[The replay](support.log) includes [the zero-root shortcut](../blockcover/budget.md#a-necessary-distinction). The source and images of `zero_s0` vanish by the root identity in that experiment, also checked by [the archived reconstruction](../columnlaw/exact/fixtures.py). Other histories with small image energies receive no such shortcut. The same six histories miss the trial if the test is restricted to distinct arrays by retaining one appearance of each duplicate with identical source inputs.

## A price compatible with the 140-image comparison

[combined.py](combined.py) minimizes an alternative quote over the same moment bounds. For $m>0$ use
$$
 V_j=\left\lceil\max_i
     \frac{25000\,m\, C(50i)}{15000\,m+37x_i}\right\rceil
$$
with the maximum over hull vertices. If $m=0$, the loss is zero almost surely under the raw law and the intercept at the first point suffices. At the last index use the constant price divided by $\alpha$. A finite support law with null sets can discard null proposals before first-success selection.

Along the concave upper hull this ratio increases up to a maximum and then decreases, with ties allowed. Indeed, after a nonincrease the slope to the next vertex is at most the slope of the line from $(-15000m/37,0)$ through the current vertex. The slope from that point to the next vertex lies between the two slopes. Every subsequent hull slope is no larger, so the nonincrease persists. Binary search finds a maximum. The code checks both neighboring ratios. A positive denominator and linearity between vertices show that the same ratio bound holds for all grid points. Consequently [`ratioLine`](Joint.lean) gives
$$
 C(E_j)\le \alpha V_j+\beta_0 V_j L_j/m_j .
$$
This is exactly the premise of [equation (1)](README.md#from-the-l2-history-to-an-affine-inequality). A cheap response can lower the net image charge, and a weak bound on a source increases it. The joint calculation can be more expensive than the direct trial because it fixes the intercept to slope ratio and also maximizes over the choices of residual rows.

[Independent checks](checks.log) compare 4,212 toy envelope values with direct enumeration, and both price calculations with direct rational comparisons on 6,077 physical grid points across three sets of inputs. Each call to the main hull builder also verifies the grid and concavity inequalities. The integer price computations assume the [input moment calculations](../columnlaw/exact/exact.md#result), some of which use floating-point evaluation with outward margins.
