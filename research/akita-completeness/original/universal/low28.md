# The pooled seventy products from tests before the phase values

Use [high42.md](high42.md) for any repeated nonzero native block and arbitrary ordinary query. The following additional tests are all made after X₁, the L1 mask and point, and F[0:60], **before** seeing the eleven interior phase values, the boundary values or later readings. They suffice for the 28 low products on rows 23 through 29 to be jointly free through all remaining T₂ and earlier data, except on joint mass below **2⁻⁶³⁰** on reaching these tests and meeting them. Together with high42.md this gives all seventy late T₂ readings through their complement on the actual setup outside mass below **2⁻¹⁵⁴**. The conditions themselves are not priced here. They are sufficient deterministic tests that need no weak lift, no rank of early X₂ rows and no independent law for 45 T₁ products. Run [low28.py](low28.py).

Use big positions of 2048 words unless ordinary positions are specified. Denote the eleven interior phases by Y, identified by T₁ index modulo eleven. The phase change between rows 66 and 67 is a generator. Put V for the eleven prefix sums modulo eleven. Work with the earlier observation B of [twinB.md](twinB.md). Thus the root witness and first 32 big slots are fixed in the **pricing marginal**. In the actual projection only the first 16 big slots need to be fixed.

## Earlier marginal tests

Select width w equal to 2 or 3. One may use a fixed deterministic rule based on the tested ranks. Take the digit offsets h=4,…,3+w within each eight-big-slot T₁ expansion. Each offset contains all eight digits of 256 field words.

* After B and the sixty F values, hold all Y words outside the selected offsets. Require the projected rank of the selected field words to have deficiency at most 460 if w=2 or 1200 if w=3, relative to 11·256w.
* After B, the sixty F values and V, require rank at least 1100 for T₁[65].

These are ordinary linear ranks calculated without reading the indicated products. Dependence on the realized fixed-input multipliers causes no difficulty. The ranks depend on the known root observation, not on values of the F readings. For example the first test follows if Y retains every direction of coordinatewise sum zero given B and F, with w=3, since then the loss is at most 768. The second uses the two half-prefix sums as in high42.md.

## A common earlier linear system

Allow setup changes on [16,256) and exterior changes at j≥640 only. For j<256 let v=j mod 64 be its local position in the T₂ band. Use only v<60. The following equations G have known direction coefficients:

* Keep the eleven sums W on [0,1408), the common native product, the high setup product with Z₀, and the first formal B-branch compression map at the root. This preserves X₁. All other root compression inputs use the fixed prefix or lie below j=16.
* Preserve F[0:60], V and the two boundary readings T₁[65],T₁[109]. This preserves **all** T₁ because 60 through 64 have period-eleven opening multipliers and the interior rows are the phase products.
* Preserve the high setup product with Z₁, the formal D₁ and the first two formal B₁ products. Their multipliers use the earlier arrays and only T₁ readings below 55.
* Preserve the 92 low T₂ products of rows 0 through 22. On the indicated positions their multipliers use only X₁, the L1 masks and point, and T₁ indices below 60. The excluded last four positions of a band contain the F[60] contribution.

There are three correction tests. For each active set require that its G image is contained in the G image on the prescribed correction positions together with j≥640. Thus the active big slots can be varied arbitrarily through G with a fixed linear section. This is a scalar rank equality, with no demand on the intrinsic rank of G. In the following definitions L is the set of allowed j in [16,256) with v<60. The corresponding high T₂ bands never change.

1. For the interior products let S be L excluding [40,88) and [216,224). For each b=0,…,3 take the active positions j in S in that band with j modulo eight in [0,w). Use a common correction set C in S with j modulo eight outside [0,w) and [4,4+w). This C has 86 or 43 big slots according to w.
2. For the boundary use the active positions v in [36,44) of each band. Take C in L excluding these local offsets in every band and excluding [80,88),[216,224). It has 176 big slots.
3. For the last row use active ordinary cells [436+8i,440+8i) for i=0,…,31 in each band. Use the actual ordinary cells as directions, or test their enclosing big positions. Take C in L excluding local big offsets [22,26), [27,43), [47,53). It has 120 big slots.

The same G matrix suffices for all the tests. They do not involve either late B₁ multiplier, a product of row 23 or higher, or the late binary answers. On the actual setup subsequently impose both late formal B₁ products, costing at most 1022 scalar equations. The first 16 fixed slots suffice for all L1 compression maps, so these constraints and G preserve the whole X₂. We prove the successive image additions through these constraints, allowing separate pricing marginals.

## The twenty interior products

Suppose a nonzero dual tuple annihilates the simultaneous products of rows 24 through 28. Take a band with nonzero component and use its first active set and the section on C. On the selected active positions the target multipliers use only the varying Y offsets. On C no product of any of the five rows sees these offsets. The two late B₁ multipliers on all these positions use indices 55+floor(j/8),82+floor(j/8) if present. Their digit offset is j modulo eight. By the exclusions they never see a varying offset, a boundary reading or F[60:65]. Impose the two late B₁ maps and all fifteen products on the other low bands directly. The latter see only the correction positions on the directions used, so the full cost 1022+15·128 has coefficients fixed over the variation. No union over other bands' dual components is needed.

For the chosen band a fixed dual with s active small signs has full projected multiplier rank on the n active big slots, where n≥3w. Indeed, for fixed h and fixed ordinary offset within the big slot, the contribution of the five rows on one sign is a cyclic combination of the eleven packed phase entries. Each step in the active local positions by eight shifts the phase by one, and the five rows are spaced by eight phases. The polynomial of the five coefficients in the generator with step eight has degree at most four. Every nontrivial eleventh root has degree five over the small sign field. Thus the cyclic combination has rank at least ten, with any proper subset of translates independent, as in [repeatfive.md](repeatfive.md). There are at most eight different translates and their phases are distinct. The same argument applies separately on each active sign. The section's contribution in the target band on C is fixed and only translates the test.

For the 11·256w selected words the first marginal test permits comparison at cost q raised to the stated deficiency δ, then to complete signed digit grids at cost below two. As in repeatfive.md, use ordinary raw pivots for two signs and the independent logical pairs x±ιy after inverting the packing transformation on one sign for a single sign. The respective costs per scalar pivot are four and eight bits. The surplus after the dual union on the chosen band is at least

    (8/s)(3w·1024s−1022−15·128)−32(δ+5·64s) ≥ 656.

The earlier observations defining the marginal are fixed. The comparison omits both boundary values, including all derived suffix bits, rather than conditioning the Y digits on them.

## The four boundary products

At fixed B,F[0:60],V all other T₁ products except the two boundaries are fixed. Test row 23 on its eight active positions in a band. Exactly T₁[65] supplies them. The correction positions do not involve it in row 23, and the two late B₁ maps see neither boundary on the active or correction positions. All products of rows 24 through 28 now have fixed multipliers. Charge 1022 plus 23·128 for these prior twenty products and the other three copies of row 23 on the corrections. Before extending to the digit grid the target has deficiency at most 948 on its pricing marginal. The same sign calculation gives

    (8/s)(8·1024s−1022−23·128)−32(948+64s) ≥ 1424.

## The four last products

Use the independent two-slice comparison of twinB.md. For this failure estimate take the prior marginal **before** retaining the sixty F outputs, then use the actual T₁ observations in twinB.md. This avoids any extra conditioning in establishing their rank. At fixed T₁ and the stated earlier data, the two late formal B₁ direction maps are fixed. Every earlier X₂ row is fixed. On row 29 the correction positions omit the upper B₁ digits, the first B bits and all affected derived compression cells. The other positions are known from the earlier data, including the actual A₁,D₁ readings. Thus all maps on correction positions are fixed for the binary calculation. The active cells in one band supply exactly 128 independent binary cells. Charge both late formal maps and the other 27 late low products. A single sign test has surplus

    128·64−1022−27·128−2048 = 1666.

For clarity on the sign test, use active increments supported only on the tested sign. The section on C may mix signs. To ensure the other sign of the same target remains fixed, charge it directly on C for 64 more equations. Equivalently count duals with two active signs as well, giving the two-sign surplus 128·128−1022−27·128−4096. Either convention leaves over 1600 bits. The earlier tests counted both sign patterns.

All three prices are prior probabilities of failure of actual affine rank tests. Remove their union on the reached law before substituting independent late products. For the second and third prices irrelevant success indicators may be discarded, without retaining later data on the preceding grids. The four low sections fix every high band and the high sections of high42.md fix every low band. This proves the pooled comparison at the stated conditional price.
