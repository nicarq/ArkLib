# Two lifts on a single sign

Use the same affine law at z as `disjoint_lifts.md`. Let an interior i vary on both signs before exposing the target. On one chosen sign suppose i has two lifts, linear on that component, moving respectively only i and the products in A, or i and the products in B. Here A and B are disjoint. For a miss we must have
$$
 Z_{K_i}\subseteq L+\operatorname{span}(B_i,B_A,B_B)
$$
on **each** sign. The notation on the right denotes the whole-product rows and $K_i$ consists of the eight multiplier addresses of i.

Otherwise take a third shift fixing i and all products in A and B but moving a target slot of i on some sign. A section onto that component of the slot exists by the failed inclusion. Apply the three successive differences of `disjoint_lifts.md`. Every other product is again fixed on at least two of the three directions. The third difference fixes the digits of i, so its uniform parameter tests the vanishing of a linear combination of the first two digit differences of i projected onto one big sign. At least one slot coefficient is nonzero.

Condition on the first two shift parameters. Since both signs of i are free before taking differences, the basepoints of its 2,048 scalar words are independent uniform. This holds even though the **steps** at sibling positions are related. Hold the basepoints outside the selected slot fixed, and for a single active small factor also hold one word of every pair fixed. As in `cube_forward.md`, a successful equation requires a specified eight-vector difference on each of the remaining N words, with $N=256$ for both active small factors and $N=128$ for one.

For a scalar digit vector D put $M(h,k)=\max_t\Pr_x[\Delta_h\Delta_kD(x)=t]$. Its square is at most the collision probability at those steps. Averaging over the steps gives
$$
       (\mathbb E M(h,k))^2\le B_3
$$
by Jensen, since the two independent basepoints at common steps are opposite faces of a three-cube. Here $B_3$ is from `interiors/cubes.md`. The first two steps are independent across the selected N words. Consequently the eighth power of the bias is at most $B_3^{N/2}$. This gives 100 and 50 bits, respectively, by `two_short.py`. The inequality holds pointwise in z and is priced as in `interior_projection.md`.

## When a row has many interchangeable companions

Suppose i belongs to a set of independent products modulo L on sign s. For each other index in that set suppose the two lifts can be chosen with companions only in the independent set and omitting that index. Applying the inclusion on s to every choice and intersecting the right sides gives
$$
                         Z_{K_i}\subseteq L_s+\operatorname{span}(B_{i,s}).
$$
If $Z_{K_i}$ is not contained in $L_s$, this forces $B_{i,s}\in L_s+Z_{K_i}$, a **known** space of dimension $\dim L_s+1$. If i was inactive on the opposite sign, its row there already had cap $\dim L_{-s}$, without applying the two-lift result.

If instead $Z_{K_i}\subseteq L_s$ and there are three lifts on s moving pairwise disjoint companion sets, use a comparison. On their span all multipliers of i are fixed, including their opposite components since the shifts are on s alone. All other terms disappear after the three differences. Add two more differences using any of these lifts, so the fifth-order estimate of `paired/README.md` applies directly on the whole paired target. Indeed the first three differences already annihilate all other terms, and all five target shifts are independent uniform on one component. On each coset the target phase has precisely the sibling form there. Thus the same pointwise moment comparison and subsequent original-tape average apply. It allows the actual offset and covers all choices of signs and interior indices.

The only use of this observation in `two_short.md` is with either no companions or with three alternative single companions, any two of which suffice. For a row with no companions, one may repeat the same lift.
