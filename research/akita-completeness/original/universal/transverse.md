# A test on the two low bands

Use the weak root lift of [suffix.md](suffix.md) or the variant in [damaged.md](damaged.md). Keep the reached experiment through X₂ including its L2 selection, opening and response, the first 32 big setup slots and every T₂ product outside the chosen list. This prefix fixes D₂ since 32·16≥480. One may take all 126 high products in [outerbands.md](outerbands.md) and any of the products

    r = 24,…,28,   b = 2,3

passing the tests below. The chosen products are jointly uniform on good affine leaves, with a joint exceptional price below **2⁻¹⁷⁴**. The tests involve the initial 65 multipliers F of X₁ before setup. There is no bound here for failing them or the root hypothesis.

* On the single band [64b,64b+64) sum the two big sign ranks of F. A sum at most **74** suffices for every indicated r. In particular rank ≤37 on each sign suffices, even when both ranks on the whole tape are 65.
* For r=26 an alternative is rank ≤38 on each sign on [32,256).
* More generally use the direct scalar rank test below. Each product may use its own test.

Thus the four- and three-row designs of [bridge.md](bridge.md) apply automatically for the first rank bound on both bands. The two-row design still requires row 23 separately. For the two integrals in [hashlaw.md](hashlaw.md), this supplies the low projections after removal of the first binary reading. The high comparison can retain the first 256 big positions. The second B₂ correction in [extension.md](extension.md) leaves the low products and the first B₂ reading fixed. The result here alone makes no assertion of uniform B₂ after T₂.

## A bilinear map before observations

Write J=[32,256) in big setup positions, D=2048, q=2³²−99. Regard setup increments U on J as zero outside J. Each big position is sixteen ordinary cells. At row r the corresponding raw array y has 64 positions of D letters. At position j its logical index is i=64r+j−988 among the big radix-16 slots of the T₁ products. Thus floor(i/8) lies in [65,110). Use the actual grouping and Stock.pack on the sixteen ordinary cells. Write P_c(U,y) for the sum of these packed products against the sixteen setup cells at 64c+j, summed over j, reduced in the ordinary ring of degree 128.

Before packing, y also occurs in formal B₁ products. Its big address is i−8a for a=55 when i<656 and a=82 otherwise. On J only one slice can be affected, a=55 at r=24,25 and a=82 otherwise. The last 20 positions of row 25 in the other slice use addresses below 32. Write Q(U,y) for the sum of the corresponding formal products in that affected slice, using eight matched chunks of width 256 in each big position. Other contributions to that slice are independent of y.

Choose scalar duals λ_c on all four ordinary products c=0,…,3 with λ_b nonzero. In the ordinary test choose any scalar dual ν on the 511 coefficients of the affected formal slice. Define a linear map from setup directions to scalar forms on y by

    Ψ(U)(y) = Σ_c λ_c P_c(U,y) + ν Q(U,y).

In the alternative test at r=26 omit ν and require both ranks of F on J to be ≤38. Put I=[32,84), exactly the affected addresses in J for this row. In this test require U on I to be zero when measuring Ψ. The other test has I empty.

The **direct test** is that for every such choice of duals the scalar rank of Ψ on ker F with U on I zero is at least 31858 in the ordinary case or 28281 in the alternative. This is finite, constructed solely from the input and the displayed maps. The easier band tests above use a separate count and do not need this enumeration.

## Preserving the map through the interior readings

Include the projection onto I as additional outputs of Ψ for this step. Let H denote the scalar row space of the augmented map. On restriction to either big sign, its dimension is at most (64+|I|)·1024. Indeed, on each big position the quarter turn (x,z)↦(−z,x) on its two halves is multiplication by X¹⁰²⁴. The two halves use identical cell operations in P and identical chunk operations in Q. Applying this turn to both U and y leaves the pairing unchanged. When U is in one eigenspace, only the opposite eigenspace of the turn on y contributes. This gives 64·1024 dimensions, plus |I|·1024 for the projection. This argument uses no alignment of the small and big signs.

Add the 43 interior T₁ readings t=66,…,108 to F. Except at the price below they preserve the entire image of the augmented map on ker F, simultaneously for all the duals. To see this, add touched rows of damaged.md first. Test the scalar rows of each new reading on both big signs modulo the old readings and H. It suffices on each sign to exclude every nonzero scalar dual γ of this new sign reading from their projected span. A dependence involving either sign would restrict to such a dependence there.

Work on the earlier T₀ marginal, fixing the exceptional blocks. Use [32,254) and delete the at most 22 positions meeting exceptional blocks in a touched row. All eleven-plane groups meeting the retained slots lie internally to the current row, so F and every preceding multiplier are fixed as these groups vary. No boundary, opening, quotient or later reading is imposed in this test. There are at most five prior rows in the touched case and 42 otherwise. For fixed γ≠0 the transpose of multiplication on the big sign identifies each projected multiplier invertibly with the corresponding functional on the setup sign. The map from all letters in each slot onto that sign has rank 1024. Thus membership in the projected span forces at least

    (222 − max(22+5,42) − p − 64 − |I|)·1024

scalar pivots, where p bounds the two ranks of F on J. This gives 51·1024 for p=65 and 26·1024 for p=38 in the alternative.

Each pivot costs at least two bits on the complete 32-bit grid of [suffix.md](suffix.md). For clarity, fix nonpivot letters before solving. In a word with n lower pivots, if the top is a pivot there are at most 8^(10−n) assignments to the rest out of 2³² words. Otherwise for n≥1 there are at most 5·8^(10−n), of fraction at most 4^(−n). Unused words cost nothing. The independent nonexceptional grid density is at most (2³²/q)^(1024D)<2. The union over γ,λ and ν costs at most 32(1024+512+511) bits, or 32(1024+512) in the alternative, leaving over 38000 bits or at least 4096 respectively before density.

Consequently any starting directions in ker F with I zero lift linearly to directions preserving F and the 43 interior readings with I still zero and exactly the same Ψ. Indeed independence modulo the old readings and H permits correcting the new readings in their common kernel at every step. The section can depend on the multipliers and duals, independently of y. The lifted directions need no longer be supported on the starting band.

## Remaining constraints and the direct estimate

Use the actual affine observations in [bridge.md](bridge.md) with the first 32 big positions fixed. Both earlier compression layers are then specified by the retained readings and prefix. Impose on the lifted directions T₁ at 65 and 109, D₀ and D₁ formally, the upper product with Z₁, and the 116 low products in the other 29 rows. Include all formal B₁ slices except the affected one in the ordinary case, and all four in the alternative. The total scalar cost is at most

    d = 2·2048 + 511 + 511 + 2047 + 116·128 + (4−m)·511,

where m=1 in the ordinary case and 0 in the alternative. These are 23546 and 24057. The upper product suffices since T₁ is held. In the alternative the y-dependent summands of the affected slice are identically zero on the directions. All imposed coefficients are therefore fixed as y varies on the comparison grid. Root directions preserving D₀ lift by the exterior correction beyond the first 640 positions. No high T₂ product changes.

Failure to vary the target through the three other low copies and all previous observations gives a scalar annihilator on these directions with λ_b≠0. Indeed a nonzero dual vanishing through the kernel of the other observations factors through their joint image and extends to their codomain. This gives the other λ_c and the ordinary ν. One can take this annihilator on the full allowed kernel before choosing its particular section above, so the dependence of the section on the duals is harmless. The y-dependent part of the equations is exactly Ψ on the starting directions. Contributions from the rest of the affected slice give fixed offsets.

Price these equations by [complete.md](complete.md) before L2 selection. Its 45-product comparison retains the other data in X₂ and earlier multipliers. Extend all 45 to complete digit grids, density below two. The 64 positions of y are disjoint raw digits, even at the two ends of the row. The rank test is independent of L2 masks and points. On the direct test imposing the d further equations costs at most d dimensions. Thus at rank R the surplus before density is at least

    4(R−d) − 32(512+511m) ≥ 512.

## The automatic band estimates

Instead start with all ker F directions supported on band b. This already avoids I. For any position j whose letter also enters Q on that band, the receiving setup position has local index

    k = j + 64r − 988 − 8a − 64b.

The offset is constant and nonzero on the affected slice. Order the slots so every such k is later than j. For the alternative there is no Q. Use the increasing filtration of starting directions supported up through successive slots in this order. After lifting, pull the d additional restrictions back to the starting space. Before these restrictions the leading space at j is a big-ring submodule of one position, hence a sum of n_j big signs. The sum of n_j is at least 128−2p for p=37 in the band test and p=38 in the alternative. After restriction its dimension drops by d_j≥0 with Σ d_j≤d by telescoping filtered dimensions.

In equations from a direction through j, the current y_j appears only in P_b at j, and all other letters are earlier. This follows on the starting directions by the order, and on the lifted directions by equality of Ψ. If λ_b has s active ordinary signs, the rank in the current letter is at least 512s n_j−d_j. In fact one big sign allows the first eight ordinary setup cells freely, with the next eight a fixed multiple ±ι of these, ι²=−1. On each active ordinary factor multiplication against the nonzero dual gives an invertible pairing. The two choices of big sign give independent images by the two distinct multiples. Restriction loses at most d_j.

Count these equations successively. With two ordinary signs each pivot costs four bits by invertible packing. With one sign use the projected raw pairs x±ιz before packing as coordinates. Packing on these coordinates is invertible by [mixedphase.md](mixedphase.md), and every pair of digits is determined by its projection since 2·15²<q. Each pivot thus costs eight bits. No field-uniformity of these coordinates is required. There are at most two choices of the active sign set at fixed s. Before this factor and grid density the surplus is at least

    (8/s)((64−p)·1024s−d) − 32(384+64s+511m) ≥ 2000.

The new tests together cost less than 2⁻⁵⁰⁰ by [transverse.py](transverse.py). Adding the earlier 45-product price, the exterior price and the 126-product price gives the stated bound. Each individual low projection fixes the other low products, so their images add. The high directions fix all the low products and the longer prefix. This proves the simultaneous assertion on the common good affine leaves, with no conditioning of the earlier prices on later acceptance.
