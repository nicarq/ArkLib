# Lists with one missing setup direction

Work on the [single-equation condition](README.md) for the chosen H. Use the [same exposure and passage convention](../freeprefix/prefix.md#exposure). A raw loss calculated before the condition applies also on its success event. Every time a comparison is made on the smaller projected space, disintegrate a larger space along its cosets first.

## A list on one band

Fix a nonzero functional on the ten images of a block and choose one target a where it is active. For a marginal estimate use the single target. Restrict changes to whole big entries in that target and keep the rest of H fixed. Correct outside H through the tested projection. Only this target contributes to the change. Each active small sign uses the same nonzero field functional across all small multiplications at the target.

The restriction $\sum c_j v_j=0$ costs at most 2,048 scalar constraints. Before any other constraint its dual consists of one length-2,048 vector repeated with coefficients $c_j$ on the strip. Intersection with the paired space of one active small component has dimension at most 1,024. Indeed, if any coefficient is nonzero the vector itself must be paired at distance 64 in each 128-cell. Otherwise the restricted dual is zero. Invert multiplication on the active factors and use the [projected packing identity](../../frequency/argument.md). Logical pivot digits have 16 choices with both signs active and at most 256 per paired pivot with one active. Consequently the total number of possible restricted sources at rank failure is at most
$$
 L=q^{128}16^{2048}+2q^{64}256^{1024}.                    \tag{1}
$$
The list uses c and the chosen strip only. No knowledge of which lift above the strip works on the current tape is needed.

More generally additional fixed projections with d scalar observations allow
$$
 L(d)=q^{128}16^{2048+d}+2q^{64}256^{2048+d}.            \tag{2}
$$
This charges every observation in either sign. If the restricted source determines a uniform affine readout of dimension $d\ge1024$, the chance of a list hit is at most $L(d)q^{-d}<2^{-6100}$. The ratio decreases with d. The two counts are [checked exactly](single_count.py).

## Twelve response blocks

For each of the twelve blocks vary offsets 0 through 63 except in blocks 6 through 9 where we use 32 through 63. In the latter blocks fix the ordinary observations and the first 32 entries, as in [the suffix proof](../freeprefix/prefix.md#a-single-slot-in-blocks-6-through-9). In the others only $T_0$ and the independent coins are needed, and the projected changes still exist. The source is determined after these observations and the L1 masks, on local passage. For each target rank failure implies a hit of (1).

At least 48 labels have five slots in a single row below 109 where both low and middle planes are in the strip. Fix an active one for each block, possible even with 47 missing. The list is determined before seeing $T_0$ and remains the same for both draws of the selected mask. By the [two-mask proof](../../response/response.md#a-list-and-two-masks), hits for distinct masks on a common tape determine the five slots. For each pair of list elements fill the remaining $88-40$ digit layers of that native image, at most $8^{256(88-40)}$ choices. Its original marginal is uniform. Thus the mass of such pairs is at most
$$
 L^2\,8^{256(88-40)}q^{-2048}<2^{-4000}.
$$
The mask pair is averaged with the other masks fixed. For the single hit probability p, conditional squaring and Jensen give $p^2\le2^{-129}p+2^{-4000}$, hence $p<2^{-128}$. Charge all 120 possibilities. When the rank test holds, the required uniform comparisons on the remaining setup fibers follow by translation. Only the local passage used to form the source has been kept.

## Products through block 28

For blocks 12, 13 and 16 through 22 use the [unconditional whole-block comparisons](../../exterior/argument.md#which-images-are-covered), dropping the prefix condition in the nonnegative comparison.

For blocks 23–28, after $T_0$ and the fixed earlier coins the [raw T1 readout](../../frequency/argument.md) is linear on the first 256 entries. Use the projected subspace with the single equation on H and condition on its coset. In a given block, if one contributing row has nonzero variation in either large component field, the readout has dimension $d\ge1024$. Indeed the whole row varies onto that field, and either half is injective on a single field ideal. In detail the full variation is a module over the big ring, since the equation uses scalars, and contains the changes of just that component. A single ideal consists of pairs at distance 1,024 with a fixed nonzero ratio. This argument applies to both endpoints.

To see that there is such a row except on small mass, take a complete live native label in one of rows 66 through 108 represented in this readout, including an endpoint. Even in the first block there are 67 candidate labels. Such a slot belongs purely to the T0 part of $S_1$. Pick the first two slots of the eleven in this label. If the row variation is zero, its two big multipliers satisfy a nonzero scalar relation. Choose it before the setup using these two c entries. Indeed one can vary those two entries by any common big multiplier times a nonzero scalar solution on the pair. This imposes 2,048 independent equations on distinct digit positions, so the [digit pivot count](../strips/repair.md#counting-actual-digit-solutions) gives probability at most $2\cdot4^{-2048}$. This is an estimate on the original marginal, even though other T0 rows might determine this one.

On the positive-rank branch fix the raw readout. The whole strip of a target contains all its packed digit cells, recovering the readout by recomposition. On the variations the readout imposes at most d extra equations. Their maps are fixed on the earlier fiber, so apply (2) before observing the readout. Charge 60 target tests for rank and list. The good fibers give the uniform output laws.

## The product strip in block 15

Omit target zero. Fix the full ordinary observations and the first 32 entries as in the response proof. This fixes the opening part when the point is given. Inside H the remaining changes satisfy the single equation on the other entries. Its coset can again be held. Let d be the rank there of the first four T1 products and half the fifth. As above either d is zero or $d\ge1024$. At positive rank use (2) on offsets 28 through 63 of an active target $a\ge1$. These are the complete digit representation of the readout. None touches the first 32 entries. Count ten such tests. At zero rank the product part is fixed on the current fiber. The remaining [opening argument](opening.md) uses no hypothesis on this value.
