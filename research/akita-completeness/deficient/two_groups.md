# Testing a pair with two groups of other products

Fix z and any affine restriction of the uniform product law obtained by fixing chosen T1 products or the opposite component, as in `cube_forward.md`. Write X and Y for the two retained endpoints on the remaining sign, or for the two whole products when the input is an interior and both signs vary. In the latter case only a retained half of the output need appear in the equation. The proof uses just the selected slot of that output and its preimages in X. Assume their varying parts are related by an invertible scalar monomial map
$$
                               Y=aT^k X+b .
$$
Here T denotes the ring generator, and $a\ne0$ belongs to the prime field. In coefficient order this is a cyclic permutation with prescribed nonzero scalar weights $a_j$. The output offset b can use the held values. Use `monomial_graph.md` for ordinary digits, their canonical translations and all slope conventions. The following hypotheses suffice.

1. The other products appearing in the equation are covered by two disjoint groups. For each group the input X can vary arbitrarily while that group stays fixed. Empty groups are allowed.
2. Conditional on just the T0 images locally specifying the two rows, and for the fixed monomial, the offset at the 256 positions of the selected output slot has independent uniform coordinates on the original tape. It is enough that this holds on a condition known under these local observations. For example, for two retained endpoints varying on one sign, use the offset at their actual values, before conditioning on the other sign. It is enough that the difference of the two rows with the scalar monomial and the retained-half scalings on this sign lies outside their local T0 space **on this sign alone**. The contribution on the opposite sign may then be held fixed.
3. A missing equation in the relevant projection contains a nonzero coefficient at the selected slot of Y.

Then the same bounds of `monomial_graph.md` hold, below $2^{-196}$ for two active small components and $2^{-98}$ for one, before the finite union over the monomial choices. In particular the statement permits the offset to depend on the setup and takes its marginal only after applying a pointwise bound. This is a comparison in the original shared-tape law.

## Two parallel edges

Apply the two-group differencing proof of `cube_forward.md` to the simultaneous necessary equations. Treat both X and Y as a single target. The fourth power of the hit probability is at most the probability of hitting the alternating equation on the resulting square. The input corners in coefficient order have the form
$$
                         x,\quad x+\delta,\quad x',\quad x'+\delta
$$
with $x,x',\delta$ independent uniform vectors. The same coordinates after the monomial use the corresponding slopes and offsets.

Take the 256 selected scalar positions S in the output pivot slot, or one of each matched pair for 128 positions. Fix all input squares except the preimages of S. At the remaining positions condition on the common step $\delta_j$ and the two input digit differences along its edges. The contribution of the input row to the alternating equation is now fixed. The contribution of the output outside S is also fixed. Inverting its pivot coefficient determines the alternating eight-vector at each position in S by the shortness argument of `cube_forward.md`.

For a scalar position with its actual slope and offset fixed, write $p_{\delta,t}$ for the conditional mass function of the output digit difference on the edge when its input step is $\delta$ and the input digit difference t. The two conditional edge laws are independent. At a prescribed difference of their output vectors, conditional success is at most
$$
                    \|p_{\delta,t}\|_2\,\|p_{\delta,t'}\|_2 ,
$$
with unnormalized Euclidean norms of masses. This holds even if the desired difference uses all the input conditioning. Average over the independent edge labels t and t' at fixed step. By Jensen the cost is at most $\mathbb E_{t\mid\delta}\|p_{\delta,t}\|_2^2$. The probability bound factors over S. Averaging also over $\delta$ gives a single-edge collision cost $C(a_j,b_j)$ per scalar. The edge label t determines its field step, so this is exactly the true scalar collision probability conditioned on the digit difference and then averaged over that label.

## Padding after conditioning

There is an important distinction between true and padded inputs in a collision calculation. If $m_{t,z}$ counts true input edges with labels t and z, the scalar cost is
$$
        C(a,b)=q^{-2}\sum_t \frac{\sum_z m_{t,z}^2}{\sum_z m_{t,z}},
$$
using zero for an empty term. Enlarging the counts can also increase the denominator. Instead use
$$
     \frac{\sum_z m_z^2}{\sum_z m_z}
       \ \le\ \frac{\sum_z M_z^2}{\sum_z M_z}
           +\sum_z(M_z-m_z),\qquad 0\le m_z\le M_z.
$$
Indeed the part due to changing the denominator alone is at most the number of extra edges, since $\sum m_z^2\le(\sum m_z)^2$. Enlarge to all $Q^2$ padded edges as in `monomial_graph.md`. Translating to true probabilities and then averaging over the uniform scalar offset gives
$$
  \mathbb E_b C(a,b)
  \le (Q/q)^2\frac{\sqrt{\sum A^2\sum B^2}}{qQ^2}
         +(Q^2-q^2)/q^2 .
$$
The signed carry sums A and B are exactly those in `monomial_graph.py`.

The fourth power bound depends only on the offset, selected positions and slopes. Drop the choice indicator after this bound and average over the stated marginal law. The fourth root of the product of the displayed costs proves both estimates. `two_groups.py` checks the padding inequality on small multisets, the collision interpretation on small scalar grids and the final rational inequalities by upward rounding.

## Endpoint use

Let A consist of interiors independent on sign s. Suppose one endpoint on s is a linear combination of A with at least two nonzero terms, and the other is a nonzero multiple of the first modulo L on s. The first endpoint alone adds its four projected positions by splitting A into two groups, each omitting a supported basis index. To add the second endpoint, fix the opposite component. For a nonmonomial multiplier use the split of `interior_projection.md`. Merge each of the two groups of A with one of the two groups of input-endpoint coordinates. In each merged group, arbitrary changes of the entire input endpoint remain possible before its assigned coordinates are held fixed. Thus the split still gives the chosen 128 output words. The third group is the output complement. For a monomial multiplier use the parallel-edge argument above. Therefore a failure of full projection of A and both endpoints requires a monomial and the second endpoint row on s to belong to $L_{08,s}+\operatorname{span}(B_{\rm first,s})$.

As in `monomial_graph.md`, after the local T0 labels touching the first endpoint are held, the second has a known cap $t+1+\lfloor(t+21)/10\rfloor$ with $t=\lfloor(H+20)/11\rfloor$. The same reasoning applies to two whole interiors, provided every section is free on both signs. No assumption of independent fresh tape is made.
