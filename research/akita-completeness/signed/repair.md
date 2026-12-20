# Ten outputs at once in each of the first 29 blocks

Fix [the four-shift input and the zero query](../middlecost/openings.md#exact-input) before the ideal shared setup and honest draws. Use $F=\mathbb F_q$, $q=2^{32}-99$, $R_d=F[X]/(X^d+1)$, $U_j\in R_{2048}$ for the setup entries and $x$ for the common T0 image before the row sign. Begin on one raw draw at each earlier level. Keep the L0 pass and the [rank event for T1 rows 0 through 108](../middlecost/signed.md#a-single-fiber-for-t1-rows-0-through-108), using the four-shift pivots. On each block from 0 through 28 we give a local comparison to ten independent uniform elements of $R_{128}$. The extra exceptions together cost less than $2^{-122}$ after early selection.

A local comparison bounds the expectation of a nonnegative function of these outputs times the reached good indicator. Enlarge to the block's own good fibers before taking the uniform mean. The good sets and the averaging orders can differ by block. We make no independence claim across blocks or after the pass tests.

## Preserving the ordinary products

Fix the setup-independent coins. Expose $x$, then the ordinary response relation A0, the eight ordinary B0 products and the ordinary D0 product of [the first fold](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). **The first 640 entries of the tape remain independent uniform.** Each fiber is affine because the multipliers are fixed in this order. We show surjectivity of its projection to the prefix by giving corrections outside it for arbitrary increments inside it.

At each active root column $c_r=43r+1<640$ subtract its increment at $c_{r+48}$ if $r<12$ and at $c_{r+32}$ otherwise. These 15 distinct positions are at least 1,408. The corresponding root polynomials $V_r$ repeat every 16 steps. This preserves $x$ and the unreduced A0 relation, since the response polynomials at the paired columns also agree. In particular the [ordinary quotient](../reference/profiles.cpp#L63) is kept even when it is nonzero.

For B0 and D0 split a big entry into eight length-256 taps. Write a tap address as $88j+t$, $0\le j<128$, $0\le t<88$. The [two products](../moving/history.hpp#L118) read exactly this range. At fixed $t$ the multiplier in slice $k$ of B0 is tap $t$ of the T0 digit string of $\sigma_{j+128k}x$. Any function of one sign is a linear combination of 1 and that sign. The D0 multiplier vanishes unless $t=11b+2$. There it is the scalar $2\sigma_{8j+b}$ because the root opening is $128\sigma_i$ at zero and vanishes elsewhere.

Take all $59\le j<128$ for which the eleven big entries from $11j$ through $11j+10$ miss every root column. There are 52 such positions. For each $0\le b<8$ the matrix with their columns
$$
    (1,\sigma_j,\sigma_{j+128},\ldots,\sigma_{j+896},\sigma_{8j+b})^\top
$$
has rank ten in $F$. For a given $t$ take $b=\lfloor t/11\rfloor$. Add corrections to these 52 taps to make the ten weighted sums of tap increments vanish. Solve coefficient by coefficient. This cancels every B0 and D0 increment as an ordinary polynomial. Different $t$ use disjoint taps, and the corrections miss all root columns and the first 640 entries. The [rank calculation](repair.py) checks the eight matrices. A [second replay](taps.py) places every sign and opening digit in forward order and solves for all 5,120 input taps. It verifies cancellation separately for each B0 orientation and rejects each [omission of one nonzero correction](taps.log).

## Blocks 0 through 15

Fix $U_0,\ldots,U_{31}$ as well. The [two binary chains](../moving/history.hpp#L74) use only these entries. This fixes all of S1, including the last row. The L1 mask responses and partial openings E1 are now fixed. The first five T1 products use columns at most 19 and are fixed too. By the [assembly](../moving/history.hpp#L161), this fixes S2 through small entry 16,383. No later observation is necessary.

In each block find a nonzero small source entry among offsets 512 through 1,023. Every one of the ten physical rows uses a different free tape entry there, since row $a$ starts at $U_{64a}$. Each nonzero packed short entry is a [unit](../carry/argument.md#local-linear-observations). Its multiplier therefore gives uniformity on each row and joint uniformity on the ten.

* For blocks 0 through 11 take the first multiple of 48 from the midpoint onward in absolute small-entry indices. This selects one complete low cell per block. The [low-character estimate](../earlierenergy/earlier.md) bounds the raw exceptional mass on a pass for a zero cell by $16^{-128}+(2^{32}/q)^{2048}2^{-390}$ by Fourier inversion. Use the unconditional comparison on the same root, dropping the pass on the nonnegative indicator with its raw residue extension. Packing is invertible.
* For blocks 12 through 14 take the full 32 small entries for E1 row 16, 48 and 80 respectively. Each S1 row is nonzero on the rank event. A Boolean choice of lane and position in the [partial evaluation](../moving/points.hpp#L87) selects a nonzero coefficient in some output coordinate. At least one of the extension-valued multilinear polynomials is thus nonzero. Its total degree is at most twelve. The independent point over $\mathbb F_{q^4}$ gives probability at most $12/q^4$ of simultaneous vanishing per row. Count this before restricting the point by any other event.
* For block 15 take T1 row 1 in its entirety, starting at small entry 15,936. Before fixing the 32 entries, this is uniform in $R_{2048}$ on the rank event. Its zero probability is $q^{-2048}$. Nonzero raw data have a nonzero packed digit.

## Blocks 16 through 28

Now expose just $x$ and fix the independent coins. The first 640 entries are uniform by the same root pairing, and the needed S1 rows through 108 are fixed. In block $b$ expose exactly $y$ consisting of the last half of T1 row $8b-124$, seven interiors and the first half of row $8b-116$. These 16,384 scalar linear observations have full rank by the T1 event. The [digit string](../law/prefix.hpp#L10) of $y$ supplies all 1,024 small multipliers for each physical row.

For a fixed nonzero functional of the ten outputs, choose its first nonzero row. Surjectivity can fail only if some such functional pulls back into the observation space. Project to the tape coordinates of this row. The other nine outputs contribute nothing there. The projected observation space has dimension at most 16,384 and is fixed before seeing $y$.

Use [the field-pairing argument](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). In one active small field undo the fixed nonzero functional on each multiplier and discard the other component. This gives a linear image of that space in which a coordinate has form $a\pm ib$, $i^2=-1$, with both packed coefficients in $[-16,16]$. Each coordinate has at most $33^2$ choices and identifies its pair by shortness. Choose at most 16,384 scalar pivot coordinates of the space. They determine all multiplier pairs and hence all of $y$. Summing over functionals and blocks costs at most
$$
   13 q^{1280}(33^2)^{16384} q^{-16384}.
$$
Outside this list the ten outputs are jointly uniform on the remaining affine fiber. The [arithmetic](repair.log) checks the union of this exception and the three previous lines with the early multiplier $1.003291$. The rank exception for T1 is charged separately.
