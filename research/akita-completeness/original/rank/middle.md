# Local ranks on ordinary cells 512 through 1023

Use the fixed instance of variant.md, the grid substitutions of fullrank.md, next_rank.md, forward.md and combine.md, and the opening conclusions of global_open.md. These estimates charge only failures on paths with the preceding true ranks through the two first L3 compression reductions. Use middle.py with fullrank.py.

On the ordinary setup interval [512,1024), use only positions in odd big slots. On these positions the following products have joint ordinary rank, except on additional mass below 2⁻²⁰⁰.

1. The 30 products of T₂ band 0, the 12 products of T₃ band 1, the 16 products of T₄ bands 2,3, and the first B₃ product.
2. In addition, all 28 products of T₅ bands 4 through 7. This assertion is on the event of full T₄ rank before its observation, with L4 passage.

This is local linear algebra. In the first assertion all products are restricted to the indicated positions, ignoring their portions elsewhere. For assembly one needs an exterior lift of the other earlier equations and the T₄ products of bands 4 through 6, including the second B₃ product and B₂, leaving [0,1024) fixed. In particular the local rank by itself does not show full T₄ rank. All the costs below are joint bounds. Successful ranks are used for grid domination only at the corresponding actual reading. Drop unrelated indicators after taking their implications. Use the auxiliary grids in reverse observation order, keeping all binary lists fixed when varying image digits. A selected response test uses all 4096 prospective tuples separately and the implication of passage, with the unchanged admission law.

## A joint row test

Work on one degree-64 CRT field at a time. Multiplication identifies each ordinary reduced-product row with its vector over that field. Suppose a group of new rows appears on m consecutive disjoint bands, one product per row per band. Reserve a different local position for each row, using the same position on every band. Suppose the preceding products can be corrected away from all the reserved positions, keeping fixed any additional positions on which varied multipliers occur. Suppose also that varying one independent raw input per row changes the tested coefficients only on its own reserved position, there setting the same unknown field element xᵣ on every band. The earlier equations on the allowed directions and the chosen lifts must be independent of the varied inputs.

Lift a unit at each reserved position on each band, with the other reserved positions zero. On these directions the matrix is a fixed matrix plus a diagonal with xᵣ repeated m times. Its determinant has leading monomial ∏ xᵣ^m of coefficient one. Thus the failure probability is at most m times the sum of the largest atoms of the xᵣ, by polynomial root counting in each variable, inductively using the leading coefficient. For response inputs define xᵣ by the balanced low residues of the integer response whether or not that proposal passes. These agree with the actual low digits on passage. Packing and projecting any short cell to one sign determines its raw entries by fullrank.md. The response estimates of proof.md then give atoms ≤2⁻³²⁰ for Y₂ pivots and ≤2⁻⁴⁰⁰ for Y₃ lower pivots. No rank or admission event conditions the draws in this estimate.

## Reservations

Subtract 512 from the ordinary addresses, so W consists of the offsets j in [0,512) with odd floor(j/16). The following choices may be made separately on the two signs.

Choose three ordinary pivot coordinates for the three T₂ opening rows from big slots 41,43,45,53,49,57 by global_open.md. Start with the list 112,114,116,118. Swap entry 2 with entry v, where 0≤v<4, writing the result as lᵣ. Use the four low and four high positions lᵣ and lᵣ+1 and the three positions 124,125,126 on each of the four 128-cell bands. Call this set A. For cᵣ=64r+lᵣ/2 remove also the eight positions cᵣ and 256+cᵣ, called G. A avoids all the opening markers, and G meets them only at 184+v. Choose v so this is not an opening pivot. G and A are disjoint.

On each 256-cell band choose the same four even low positions among 16,18,…,30 and their high partners, avoiding the chosen opening pivots. Only the second copy can meet a marker. Write these positions as yᵣ,yᵣ+1. Also reserve on the first 256-cell band an unused position u in [16,28) with 512+u not congruent to 6 modulo seven. These choices always exist by the checker. All positions are in W.

## The 42 preceding products

The 30 and 12 earlier products together are onto away from all the reservations, including G. For this step keep the three opening pivots and otherwise use just

    V = W minus A, G and both copies of [16,32).

After the three openings add the twelve Z₁ rows. Use two low planes per row as in wide.md, with the two big positions chosen from (45,57), (41,53), (37,43) according to row index modulo three. If m ordinary cells of these 32 are in V and the row number is b, projection of a dependence would allow at most 2^(512(3+b)) choices there by coordinate selection in the preceding span and short injectivity. Allow 2^(512(32−m)) completions and use the 14400-bit full-cell entropy argument, with the same internal columns and preceding independence as in wide.md. This leaves ≥256 bits. Next add rows 15–28 on fresh T₁ digits with more positions in V than earlier rows. Row 29 uses 32 independent binary cells in slots 37 and 41, within the B₁ bit interval [27,43) in big slots. Its derived suffix is outside these positions.

For the 12 T₃ products repeat exterior_local.md on V. For each response row b, keep complete triples with 512b+j divisible by three, hiding every address c−512 for the eligible columns c=(512b+j)/3. As there, vary the donor of S₂ row 16. The complete triples determine these inputs on passage. Their number exceeds 30+b, and each costs 512 bits against at most 512 bits per preceding dimension. The five fresh rows have ≥41 usable cells in [240,512) and the last binary row has ≥43 in [80,272). This proves the claimed correction after the earlier comparisons. All tests use the fixed position lists for each v, without needing to condition on how the opening pivots were selected.

## The sixteen T₄ rows and first B₃

Keep A,G and u fixed. For the four Z₃ rows use the joint row test with m=2, at the four low positions yᵣ. Vary the Y₂ digit of S₃ row 7 at c=128r+yᵣ/2. Its occurrence in T₃ is outside W, and it affects only this response pair among the tested new rows. Keep the high partners fixed. The lifts are therefore independent of these raw inputs. This gives all eight products.

Now add rows 4 through 6 in order, separately on each 256-cell band. Each uses more independent lower Y₃ cells than the 42 earlier rows plus the preceding rows of its own band. Indeed the raw index is 256k+j−1108 in row k at local offset j, and the checker excludes all top indices. For a dependence on those positions the row is in a subspace of strictly smaller dimension on one sign, fixed by the preceding rows. One dependent coordinate is forced by the others. Its short projection determines its 128 raw entries. If its top can enter the previous data, replace that top by an independent five-value grid at a cost below 2⁴² per cell of 128 words before counting, unioning over the pivot positions. This saves at least 640−42 bits. Row 7 has at least 53 binary cells below offset 180, with preceding dimension ≤49. The other rows see none of these auxiliary bits on this restriction. Apply the corresponding 128-bit coordinate count.

Restore u and add the first B₃ product, whose coefficient there is the unpacked digit Y₃[512+u]. In T₄ this cell occurs only in row 6 at local offset 84+u, outside W on both copies. After the same one-top comparison all earlier restricted rows are fixed. Thus the one-position test applies and costs at most 2^(-640+42). This proves the first assertion even away from A and G.

## The twenty-eight T₅ rows

Use the joint test at lᵣ for the four Z₄ rows on m=4 bands. Keep the high partners and G fixed. Vary the Y₃ digit at p=256s+cᵣ−1108 for one s in 4,5,6 with 0≤p<512 and p mod 7 different from 6, as verified in the checker. Its occurrence in T₄ is confined to G, and it is absent from the restricted first B₃. The four pivots are independent after comparing at most four affected tops, so the cost is at most 16·2^(−400+4·42) per proposal and sign. All sixteen products are now free even with the remaining positions 124,125,126 held fixed.

Finally use the uniform T₄ comparison on the indicated event. The last three rows of S₅ at their respective positions 124,125,126 read lower Y₄ cells of indices 128r+j−560 for r=4,5,6. Each occurs solely at this row and position across the four bands. Apply the joint test with m=4 and three independent lower pivots of 768 bits each, after at most three top comparisons. This proves the second assertion.

The checker unions the four choices of v, both signs, candidate tuples and the position choices for lower-digit tests. Choices of yᵣ and u in the determinant tests can be made from the opening pivots alone before the relevant raw draws. For the T₄ lower and binary row tests one may discard the whole first-band interval [16,28) as in the checker. The external factor four covers both signs and the representative and binary grid costs, which together are below two at each application.
