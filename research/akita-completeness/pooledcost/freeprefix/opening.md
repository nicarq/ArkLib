# The last ten images from a pair of honest points

Work on one raw proposal on [prefix success](README.md#a-test-before-the-later-masks). Fix the independent L0 coins, requiring its response to pass. Let $K$ be the degree-four point field and $Q=q^4$. We prove a bound below $2^{-170}$ on every nonconstant additive character of each full block-29 image on one common restriction, with no additional rank assumption. This argument uses the point twice in the proof of the bound. The prover still takes the original single point.

## The source of uniform differences

Choose one active root label i in advance. Write $256r+h=16768+11i$ for the first big slot of its eleven slots. Its 2,048 entries are the first eight balanced base-eight digit layers of the first 256 words of $T_0[i]$. See the [digit order](../../law/prefix.hpp#L11) and [placement of the native images](../../moving/history.hpp#L117). As throughout, use the [corrected root response](../../reference/README.md#correction-to-the-root-response) for the earlier part of the layout.

Think of the slot as 16 lanes of 128 times, taking entry $16t+j$ for lane j and time t. Require the seven columns for lanes 1 through 7 minus the column for lane zero to be independent over F. At the marginal uniform $T_0[i]$, comparison with the full centered grid makes those first eight layers independent uniform digits. Given lane zero, successively expose lanes 1 through 7. At dimension j at most j pivots are free in a vector of length 128, so the total failure is at most
$$
 (2^{32}/q)^{256}\sum_{j=0}^6 8^{j-128}<2^{-360}.
$$
Only this one image was used for the estimate, before any prefix restrictions.

Fix the [full ordinary and binary observations](prefix.md#exposure), including the first 32 tape entries, thus fixing $S_1$. Let y be the three lowest lane bits of the [L1 opening point](../../moving/points.hpp#L87). The other nine K coordinates form $\rho$. With $\rho$ fixed the K vector $E_1[r]$ of length 128 is affine in the seven nonreference weights of y, since the eight weights sum to one. At the Boolean point of $\rho$ selecting h and high lane bit zero the seven coefficient columns are the differences just tested. Therefore a minor of size seven is a nonzero polynomial of degree at most $7\cdot9$ in $\rho$. Exclude its zeros at cost at most $63/Q<2^{-122}$. A fixed rule selects the minor using $S_1$ only. On the retained event the vector determines the seven weights. They determine y, since summing over the vertices with each bit set to one gives that coordinate.

For distinct $y,z$ the opening digits at r therefore differ. They use just addresses $2r$ and $2r+1$ of U, both in $[32,220)$. Their sixteen chunks of width 256 are free on the stated fibers, since the prefix test includes the first 256 entries. Change one such chunk holding all the others and all other D1 inputs fixed, using a lift past the tested entries. The difference polynomial multiplying this change has coefficients of magnitude at most 15 and is nonzero. It is a unit in the width-256 ring by the [short-pair test](../twosides/setup.md). Thus the reduced D1 difference $\delta=D_1(y)-D_1(z)$ in that ring is uniform on $F^{256}$ by translation. This is a statement about the difference only.

## Squaring and restricting the phase

Use the [extension off L1 stops](../box/comparison.md#the-part-depending-on-both-draws). With the masks fixed, the character of the target at $64a+[0,64)$ is a product of a phase independent of y and a factor $G(U,\rho,y)$ for the terms depending on y. The latter includes consistency. The [block layout](../../lastviews/README.md#one-observation-order-per-position) in big offsets is as follows.

| Offsets | Terms of G |
|---|---|
| 12 and 13 | Consistency |
| 26 | High quotient of D1 |
| 43 through 46 | Bits of the negated reduction of D1 |
| Within 47 through 52 | The D1 side of the later binary stages |

In [the two chains](../../moving/history.hpp#L74) the opening side only reads tape entries below four. All earlier data needed for G are fixed or use the two ordinary D1 products, the first 32 entries and the listed target entries. Packing is linear. The ordinary D1 product here uses the opening digits at the point in question.

Put the indicator I of prefix success and both exclusions into G. Cauchy–Schwarz over all variables except y bounds the squared absolute raw mean by the expectation, on two fresh independent points sharing $\rho$, of
$$
 I\,\Re\big(G(U,\rho,y)\overline{G(U,\rho,z)}\big).
$$
Here G denotes the original factor before multiplying by I. The mask-only part has disappeared. [PairClasses.comparison](../pool/modules/PairClasses.lean) gives this order of averaging. Diagonal pairs cost $Q^{-3}$. For distinct points fix the above $S_1$ fiber, both points and the masks. The uniform difference holds there.

## Counting the remaining bit patterns

Let $W=64a+[43,47)$. Before observing the two D1 products, vary W arbitrarily holding the rest of the tested prefix fixed. The available lift preserves all earlier observations. All D1 inputs lie inside the tested prefix. Imposing both **ordinary** D1 products costs at most $d=2\cdot511$ base dimensions on W. The resulting subspace depends on the earlier observations and the two points, before seeing either product. On fibers of these products all terms of G are now fixed except the final multiplication of the target cells in W by their setup entries. The paired phase sums to zero unless the pullback of the logical bit difference belongs to the annihilator of that subspace.

This annihilator has dimension at most d. When both small factors of the character are active, invert multiplication and packing. A logical pivot has at most three choices. For one active factor intersect with that component and use the [paired packing identity](../../frequency/argument.md). A projected value $v+\sigma w$, with $\sigma^2=-1$, determines its two logical differences in $\{-1,0,1\}$ since $2\cdot2^2<q$. A pivot has at most nine choices. Thus at most $9^d$ full patterns are possible for the given character. The four big addresses together contain all 32 bits of every one of the 256 reduced words. The [negative bit encoding](../../law/prefix.hpp#L25) implies that a bit difference pattern determines $\delta$ by recomposition modulo q. Consequently the admissible differences are in a set of at most $9^d$ elements fixed before observing either D1 product.

Use the uniform difference on this earlier fiber. The paired phase is bounded by one in real part. Off the set one can choose a phase-changing translation separately on each product fiber and combine those permutations. [OpeningTranslation.count](../pool/modules/OpeningTranslation.lean) gives the sum bound. The resulting squared estimate is
$$
 Q^{-3}+9^{1022}/q^{256}<2^{-340}.
$$
The exclusions were uniform in the target and the character. The [checker](prefix_layout.py) also counts the planes and tests the mass arithmetic.
