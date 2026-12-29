# Holding all 64 prefix cells through the L3 outer readings

Use [repeatall.md](repeatall.md), [late42.md](late42.md) and [repeatC.md](repeatC.md) on arbitrary nonzero repeated blocks. Retain ordinary setup cells [0,64) as an actual observation during the T₂ and later comparisons, strengthening any necessary T₂ donor hypotheses accordingly. The unconditional high42.md donors already preserve these cells. Replace the Γ projection onto [32,512) by the projection onto [64,512) with [0,64) fixed. Keep its reserve and exterior Z components and the interior Z condition. No condition on H, no lift of the first 64 cells and **no independent V₂ or V₃ projection** are needed for the following rank assertions.

* Both reduced B₂ and both reduced D₂ readings project jointly through the earlier readings including the prefix and T₂.
* All T₃ products and then both reduced B₃ and both reduced D₃ readings have the preceding projections, with two exceptions for T₃. In the structural zero case omit row 9 as before. For s=16 omit only the interior row-9 product. This last omission is genuine for the stated technique when that row is supported on the frozen prefix.

For s=16 only, add [1176,1183) to the Γ reserve of late42.md. If the row is supported entirely within [0,64) the omitted product is already fixed and this enlargement is unnecessary. The B₃ and D₃ assertions hold through **all** observed T₃ readings even if the omitted product varies. No conditional uniformity of that product is asserted.

The new rank prices total below **2⁻¹⁶⁹** in addition to the unchanged earlier prices. Run [frozen64.py](frozen64.py). There is no assertion here about V₂ conditional on B₂,D₂ and this prefix. Those outputs are functions of these data. Their marginal comparison for bounded tests is given below.

## Earlier readings and row 11

All D₂ and B₂ corrections of the cited proofs already preserve [0,64). Use C₀,C₁ on their previous windows. Omit all tests of the first compression projections. At fixed prefix and reduced B₂,D₂, the entire [Stock.compressed](../StockFold.lean) value is fixed. In particular all binary translations stay fixed when drawing T₂ on the earlier comparison after integrating the outer readings.

For row 11 use just [168,208) within the existing [168,256) window. These 40 cells are negative bits of the D₂ outputs, independent on the reversed binary grid. Vary only one sign of the setup. As in [z24.md](z24.md), the formal C₁ now costs at most 191 scalar equations. The first D₂ costs 64, the C₀ obstructions at most nine and the low s=18 product if present another 64. For fixed target sign functional its test on the unconstrained positions has rank 40·64 on the binary variables by invertibility of packing and the sign pairing. Thus there is surplus

    40·64 − 191 − 64 − 9 − 64 − 2048 = 184.

The other sign is unchanged. On success the joint projection of the previous outputs and this product on [168,256) follows by first solving the previous outputs as before, then correcting this product. There is no restriction requiring those earlier outputs to be adjustable on the shorter interval alone. On the high corrections this row vanishes. The s=17 test after D₃ and all high row tests are unchanged. In the s=16 case keep the smaller high interval and do not impose the omitted product in the interior rank proof. Exterior corrections leave the whole first band unchanged.

## Two elementary marginal substitutions

On the comparison after reversing B₂,D₂, there are two independent 64-cell binary lists from their reductions, at the standard density (2³²/q)⁵¹². Write U for the 64 prefix cells. The first reductions are

    V_B = Σ Uᵢ bᵢ,    V_D = Σ Uᵢ dᵢ

in the degree-128 ring. The two binary lists are unpacked in these products. For any n cells of either list with all others fixed, and any different assignments, the collision probability over the original uniform U is exactly q⁻¹²⁸. A nonzero difference cell is a unit on both signs by shortness. Consequently for the corresponding reduction the statistical distance to a fresh uniform ring element, retaining U and the other list and all other input cells outside the n, is at most

    ½ sqrt(q¹²⁸ / 2^(128n)).

Indeed expand the collision probability of two independent assignments and use Cauchy on the output alphabet for each U, then Jensen over U. The seed is common to both lists. When discarding all 64 input cells per list, replace the two outputs successively at total error below 2⁻²⁰⁴⁸, retaining the common U. With only 48 input cells discarded the single error is below 2⁻¹⁰²⁴.

These are averaged errors on the original setup measure. Apply them **after** reversing the outer observations and dropping their rank indicators. At fixed U, the fresh lists are independent of all earlier history in the comparison. An error integral over any earlier subprobability is bounded by the unrestricted uniform-U integral, since the pointwise distance depends only on U. Equivalently retain all earlier variables via their true conditional law at U. This does not replace any part of the tape. It is useful for bounded tests on the reductions without retaining their omitted input bits. For T₃ tests these statistically substituted values are only needed in the next paragraph's two one-Boolean cases. V₃ similarly becomes a deterministic function of the prefix and its own outer inputs once those are known. The same marginal argument works there when the two fresh lists have the same lengths.

## D₃ opening without independent V₂

Use the row-11 opening of fourlate.md, allowing the list size 7 q¹³ 32¹²⁸ of repeatC.md. The first 80 cells of row 11 are from T₂, the next two blocks of 64 cells from B₂,D₂, the last two blocks of 32 from V_B,V_D. With no Boolean point coordinate keep just [32,64) and [64,80), fresh via high42.md after reversing the outer readings. At this comparison the binary inputs, including their two reductions, are fixed translations. Split the two faces at bit six. By the common ratio recursion of late42.md, now with child dimensions five and four both at sixteen bits per lane, expected single-lane chi-square divergence is less than 2⁻¹⁵⁸. Discard values above 2¹², costing at most 2⁻¹⁷⁰. On the rest the 32-lane second moment is at most (1+2¹²)³², which still leaves list probability below 2⁻¹²⁰⁰ by Cauchy.

With one Boolean coordinate use a surviving 16-cell face from the same raw intervals whenever possible, as checked in the script. For bit seven fixed to one, all [80,128) coefficients are inactive. Replace V_B by the 48-cell marginal comparison above, retaining the remaining B bits, all D bits and thus V_D. Use the surviving face [208,224). For bit eight fixed to one, all [144,208) are inactive. Replace V_D by the full-list marginal comparison, using [256,272). In these two cases every raw cell in row 11 is inactive, so there is no need for an independent T₂ draw. Only the obstruction list from C₀,C₁ must be retained, and that precedes the outer comparison. The new uniform reductions admit the binary grid at density at most (2³²/q)¹²⁸. For the resulting four-dimensional face use exactly the collision and threshold argument of repeatC.md, with four bits per lane even when more are present. The multiple-Boolean exception is unchanged.

Finally, for the subsequent B₃ projections the geometric pivots and grid letters in paired addresses [560,566) are from T₃ row 10. They are available even with row 9 omitted. When s=16 there may be one uncontrolled interior product, with index 72, appearing in the B₃ multipliers at [504,511) and [1176,1183). The first interval is frozen throughout the exterior correction. Keep the second fixed as well by the additional reserve, disjoint from all active pivots. Thus the B₃ rank test on these restricted directions never sees the omitted reading. The earlier T₃ comparison with that reading forgotten suffices for pricing this test. On the actual directions the omitted product is preserved since these exterior changes do not touch the first 512 cells. All D₃ corrections are also supported below offset 464 within the first band and above the frozen 64 cells there, so the omitted product stays unchanged regardless of the endpoint entries.
