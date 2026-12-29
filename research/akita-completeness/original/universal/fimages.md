# Eighty F-source images through their group partners

In [fgrid.md](fgrid.md) with either set of linear tests, replace the T₂ projection condition as follows. Partition the 64 eight-column tiles into the eight groups below. Each listed even tile includes the immediately following odd tile. Within each group test only the products **outside rows 15 through 22**. The deleted eighty products are onto through the remaining ones except on joint mass below 2⁻³⁰⁸, including all earlier comparison losses. Use [fcharge.md](fcharge.md) to relate these comparisons to L3. The [frequency.md](frequency.md) and [repeat.md](repeat.md) argument uses Hölder over eight groups and then the individual column factors. Contiguity is unnecessary since whole tiles are retained, there are still exactly eight equal groups, and each group uses at most forty field products.

    52 20  4  6
    62 30 14 16
     8  0 12 26
    18 54 22 36
    28 40  2 24
    38 10 56 34
    48 60 32 44
    58 50 42 46

Use the actual pre-T₂ observation with points, proposals, root images, both levels of high quotients, formal B and D readings and formal compression products, and all T₁ images. This does not include the extra U[0:32] used in the **pricing** comparison of fgrid.md. All passages through L2 are determined once this observation is made. A proof of rank through a finer observation for the remaining rows suffices. The new outputs are projected on the actual kernel.

## Separating the two digit lists

The tile of row r and band b is (30+10r+b) modulo 64. Each group has exactly one F-source row r∈[15,23) on each band. This row is common to bands 0,1, and another is common to 2,3. On band b use only big slots j=64b+v with 0≤v<64 and v mod 8≥4. At an F-source row use the slots among these with

    0 ≤ 64r+v−988 < 480.

At such a slot the T₂ multiplier is from big digit slot (64r+v−988) mod 120 of the F grid. Each addressed digit slot has residue **below four** modulo eight. For each individual band there are at least twenty distinct such slots. The union for the two different low rows always has cardinality at least 52. These are literal layout checks in [fimages.py](fimages.py).

For every setup change make the opposite change at j+660. These corrections are beyond all T₂ bands but within [640,1408). By the packet periods five and eleven they preserve root images, upper product and formal B₀,D₀. Preserve all T₁ on these changes by the big equations described next. Also impose these scalar restrictions:

* The two root first compression products cost 510. The second products read only the first two big slots.
* The L1 upper product with Z₁ costs 2047. Formal D₁ and the four formal B₁ products cost 5·511. The B₁ bit compression costs 255. Its D₁ counterpart reads only the first four big slots, and both second compressions only the first two.
* Impose every group output outside rows 15 through 22, costing at most 40·128.

The scalar cost is at most 10487. All directions involved have j≥4. Crucially, at every such j the B₁ products that read F use digit slots congruent to j modulo eight, hence at least four modulo eight. Their coefficients can be frozen before pricing the target digits. The compression multipliers are fixed by the substituted formal products of fgrid.md. All other maps above are fixed on the same pricing comparison.

## Directions for a nonzero dual

Consider a nonzero output dual on the ten F-source products of a group. If it is nonzero on a high band b≥4, use that band only. No T₁ restriction is needed. Use the twenty or more distinct slots there. This test needs only the high band's own dual.

Otherwise there are at most q^(4·128) choices of the whole low dual. If it is active on each of the two low pairs of bands, pick one active band in each pair. For every distinct F digit slot in the union choose one of its occurrences and use only the resulting at least 52 positions. Impose all T₁ directly. Their rank is at most 28 on either large sign since there are fifteen F, eleven phase sums for rows 60,…,64 and 66,…,108, and the two boundaries. This leaves at least 24 big coordinates on each sign.

If the dual is active on only one pair, use one of its active bands with at least twenty positions. Allow corrections on both bands of the inactive pair at the permitted residues. Prescribe the corrections so that all sums of the total changes on residues modulo 30 and modulo eleven vanish. Indeed the permitted positions on either pair give a connected bipartite residue graph, checked in the script. A spanning tree permits all vertex sums with the two totals equal. Use a fixed linear section. These changes preserve all T₁ except possibly rows 65 and 109 by the stated periods. Impose those two equations, leaving at least eighteen big coordinates on either sign. The corrective positions have zero coefficient in the dual.

## Transpose rank and probability

At each of the distinct target slots choose one active small sign of its output dual. The sixteen ordinary cells there read distinct packed grid letters, separately for every targeted slot. In the scalar transpose rank calculation the raw letters span both small signs by invertibility of packing. Restrict their formal variations to the one chosen sign. This makes the dual test on setup increments equivalent to projection to that small sign in each ordinary cell, since the nonzero output functional acts by a unit under the perfect pairing.

For clarity, the chosen sign may differ between slots. On either pure large sign the first eight ordinary cells of a big increment are arbitrary and the last eight are equal to these times a fixed scalar square root of −1 up to sign. Thus projection to the selected small sign on all sixteen gives rank 512 on each pure large sign, with complementary images by the two opposite scalars. After the ring equations above, at least eighteen coordinates can be freely prescribed on each large sign. Apply the 512-rank observation on those coordinates, using potentially different information sets on the two signs. The total rank is at least 18·1024. Imposing all the scalar restrictions loses at most 10487 of these ranks. The rank of the transpose on raw grid letters is the same. Arbitrary linear changes in the rank calculation do not assert that the actual short grid is closed under those changes.

On the actual comparison grid each scalar pivot costs four bits. The grid is used only to price failure of this test on the earlier marginal with the other readings retained. The dual count leaves over 9500 bits even after paying q^(4·128). A union over eight groups, six high-band tests and the low test, with the grid density and earlier losses, proves the stated bound. Extra rank or selection indicators depending on these letters are not imposed in the pricing. On the true successful leaves the affine image through the remaining group outputs is onto, as required.
