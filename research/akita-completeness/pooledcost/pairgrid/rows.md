# Direct comparison after the native products

Write $T_0=MU$ for the [native products and setup](../../historymass/README.md#experiment). A big address has 2,048 scalar coefficients. Observations in this argument are made on the raw law with the independent data through a passing L0 proposal fixed. We use [local passage](../residues/translation.md#keeping-a-total-function-of-the-tape) of the contributing response scalars when testing a particular block. Remove unrelated restrictions on nonnegative tests. All L1 masks are the original independent draws.

## How many equations concern one target

Let $T$ be the F-dual span of the native observations. The field order is $q=2^{32}-99$. The dimensions of their spans over the two large factors are the two ranks of M. Let $\tau$ denote the sum of the decreases of those ranks on deleting columns 0 through 639. For the dual space Z supported in these columns,
$$
 \dim(T\cap Z)=1024\tau .
$$
Indeed this is the kernel of projection onto the other columns, using the two factors of degree 1,024. We assume $\tau\le2$ and every native row active.

For blocks 6–9 fix the following additional observations. Use the [actual order](../../moving/history.hpp#L74), the [suffix lists](../residues/translation.md#linear-measurements-from-the-suffix) and [block enumeration](window_rank.log). Only these measurements need to be fixed.

| Block | Additional observations | Scalar cost $\beta$ |
|---|---|---:|
| 6 | A0 high and B0 high on bands 0 through 6 | $2047+7\cdot255=3832$ |
| 7 | D0 high, B0 high on bands 6 and 7, all eight B0 reductions | $255+2\cdot255+2048=2813$ |
| 8 | All B0 reductions, D0 reduction, F and H high, F reduction | $2048+638=2686$ |
| 9 | All B0 reductions, D0 reduction, F and H reductions, G and I high | $2048+638=2686$ |

F,H denote the two width-128 stages and G,I their width-64 successors. The D0 high part is followed directly by the bits of the B0 reductions. The block 7 window ends before the D0 bits. All B0 multipliers are fixed by $T_0$. Later chain multipliers are fixed by the earlier answers. Conditional on any consistent transcript, U is uniform on the affine fiber of these observations, since fixing the answers successively selects exactly this set. Its dual span H contains T and has dimension increment at most $\beta$. The transcript determines the contributing $S_1$ data before drawing the masks.

For $a=0,\ldots,9$ take the space $Z_a$ supported on $[64a,64a+64)$. Write $p_a=\dim(H\cap Z_a)$. Then
$$
  \sum_a p_a\le 2048+\beta ,
$$
by disjoint supports and the dimension increment on $H\cap Z$. Each width is known before the masks.

Use the [physical packing comparison](../centered/rows.md#observations-and-dual-spaces). A fixed nonconstant additive character on target a cancels on translation along the observation fiber unless its pullback is in $H\cap Z_a$. A hit is this inclusion and local passage. At hits the logical digit vector projects into a linear space of dimension at most P, fixed by the transcript and the character.

* For two active small components put $k=1$, use the identity projection and $P=p_a$.
* For one component put $k=2$, taking $x+\sigma x'$ in each pair at distance 64 in each consecutive 128-cell, with the appropriate $\sigma^2=-1$. Use $P=\min(p_a,\lfloor(p_a+3832)/2\rfloor)$.

Indeed the latter pullback lies in the corresponding paired subspace, disjoint from its negacyclic shift by 64 by the antiperiodic boundary. The sum of $H\cap Z_a$ and its shift contains two disjoint copies of the paired intersection. Both shifted and unshifted spaces contain $T\cap Z_a$ because whole native products are observed. This common subspace has codimension at most $\beta$ in $H\cap Z_a$. Thus twice the paired dimension is at most $p_a+\beta$. See [WindowSigns.localize, sign and bands](../pool/modules/WindowSigns.lean). A change of coordinates and a restriction to selected low planes preserve the upper bounds.

## The other eight response blocks

For blocks 0–5, 10 and 11 use just T. Take any four targets fixed before the draw, in particular the four outside the [original 198 assignments](../bridge/README.md#what-to-measure). On the observation fiber and fixed masks the mapping to these four images is affine. Failure to be onto requires a nonzero character with pullback in $T\cap Z$. If at least one target uses both signs, invert on that target. There are at most $q^{512}$ characters, with at most $16^{2048}$ possible logical sources per character on passage, by taking pivots in the projected space. Otherwise use any active sign. Allow all $3^4$ sign or absence patterns and $q^{256}$ choices per pattern. The paired logical pivot has at most 256 values and determines both digits since $2\cdot15^2<q$. Even charging all 2,048 dimensions gives a fixed list of size at most
$$
 L=q^{512}16^{2048}+81q^{256}256^{2048}.
$$

Each block has a complete active eleven-slot native product in one row below 109 with both low and middle digits present for every slot. [The enumeration](window_prices.log) gives an explicit index. On a common tape fix the other masks and use two independent copies of that row's mask. If the copies differ and both give list hits, each pair of list elements determines every one of the eleven slots by the [two-mask argument modulo 256](../../response/response.md#a-list-and-two-masks). Recomposition determines the entire native product, marginally uniform on $q^{2048}$ values by its short unit entry. The list uses just M and the target choice. It need not describe the other mask contributions. By conditional squaring and Jensen the single hit probability r satisfies
$$
 r^2\le2^{-129}r+L^2/q^{2048},\qquad L^2/q^{2048}<2^{-16000},
$$
so $r<2^{-128}$. The diagonal term is the mass of an equal pair with a hit. Off the list on local passage, translation gives the joint uniform law of the four outputs. This argument only uses their own response block, even when the native labels or other images are completely dependent.
