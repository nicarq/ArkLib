# Forty late readings and the row-11 opening through both outer pairs

Use [triangular.md](triangular.md), changing the seventy-product test and setup geometry below. The four early tests are unchanged. The conclusions through all T₃ and both levels of B,D,V still have joint loss below **2⁻¹⁵⁵** on paths meeting the tests. The conditions are sufficient, with no charge here for their own failure. The arithmetic and reserves are checked by [fourlate.py](fourlate.py).

## Required projections

In the incoming T₂ image require the following for each band b. The four products on rows 26,…,29 are jointly free while holding all bands other than b and the products of rows 0,…,23 in b. Only the two products in rows 24,25 of this band may change as well. This also gives the forty products independent jointly when retaining rows 0,…,23 and dropping rows 24,25, by summing the single-band sections. If the T₂ image is intrinsic this follows from independence of X₂ rows 26,…,29 modulo 0,…,23 on each small sign. The intrinsic independence is priced by [aperture.md](aperture.md) for **every** repeated nonzero native block.

Use the 1420-cell reserve in fourlate.py for the Γ test. For the second B₂ replace the window by [4480,4800), with root loss at most 15000. All other directional tests of triangular.md are unchanged. In particular this is a conditional claim on the actual exterior Z and earlier equations, even in a repeated law.

## Keeping the two uncontrolled products out of the rank tests

For product (s,b) write raw(s,b) for the eight ordinary positions beginning at 8(10s+b) in the first B₂ map. In X₃ row r write slot(r,s,b) for those same positions translated by 3312−512r and intersected with [0,512). The checker uses ext for all seven exterior setup copies of offsets. As in triangular.md use the intrinsic or prescribed single-band comparison on the original T₂ fiber, **not** after observing the two uncontrolled products. For tests with a varying single product all other readings can be held except those two in its own band. Their digits are allowed to be arbitrary functions of the comparison data.

For the first B₂ take the first six addresses of raw(26,7). Freeze the other addresses of this block, all of raw(24,7),raw(25,7), and the exterior copies of all corresponding offsets in X₃ rows 10,11. These are reserved in the checker. Use the six-step projection both before testing the nonresponse T₃ rows and subsequently through those rows. For the second B₂ all 320 positions use only the forty fresh products on their joint marginal. The new exponent is at least 4(320·64−15000−30·128)−4096=2464, using only those positions with exterior root corrections. The remaining level-2 comparisons are unchanged.

For the exterior additions use the same pivots as triangular.md for rows 6,…,9, freezing every possible copy in the indicated band of the current row. Then add row **11 before 10**, on slot(11,29,2). There is no uncontrolled occurrence in row 11. Row 10 is not yet imposed. Finally add row 10 on slot(10,27,9), reserving every exterior copy of slot(10,24,9) and slot(10,25,9). In this test the product (29,9) is held, so row 11 does not change. The checker excludes collisions of each earlier pivot with the positions to be frozen for any later addition. The first B₂ comes last in the rank proof and the six paired B₃ addresses are always preserved. The exterior sections can therefore be used for the same interior corrections as before. In the interior high window use the five bands 0 through 4 of row 27 to test row 10, on their forty positions only. The two uncontrolled products are never seen there. All earlier interior rows have fixed coefficients in this comparison.

## Interior row 11 before D₃

On [168,256) the 88 positions of row 11 are independent binary cells on the B₂,D₂,V₂ grid. Indeed by [Stock.compressed](../StockFold.lean) the entire interval [80,272) consists of the 64 cells from each of B₂,D₂ and 32 cells from each of the two V₂ readings. All negative-bit arrays can be extended to uniform 32-bit grids, and packing is invertible. On [168,256) charge C₁ and the first D₂ directly. Correct C₀, the second D₂, and all other interior T₃ products in [272,512), where row 11 is zero. This is the row-11 argument of [prefix.md](../rank/prefix.md). For s active signs the surplus is at least

    88·64s−255−128−2048s > 3000.

The corrections for the first D₂ and C₁ on [168,256) can now preserve this additional reading. Neither D₃ equation reaches this interval.

## Opening row 11 for D₃

Use the seven positions [77,84) and their copies [161,168) for D₃. The possible obstruction through C₁ has dimension at most four, determined before the T₂ and binary comparison grids. All other preceding readings can be corrected as above. The list proof in [forward.md](../rank/forward.md) permits at most 7·q⁴·32^128 < 2^771 exceptional opening vectors. Use the independent L3 point of nine coordinates over the field of size Q=q⁴. In this calculation retain only the row-11 marginal. Its first 80 cells are from products 290,…,299 and its next 192 are the independent binary cells just described. No translation involves rows 24 or 25. The reverse comparisons of the binary reductions and T₂ thus allow independent cell grids at total density below 1.01.

With no Boolean coordinate, use the first 64 cells exactly as in forward.md. The expected single-lane divergence is below 2⁻¹⁸⁹. At divergence at most 1/64 the full likelihood has second moment at most two. The list bound by Cauchy and the discarded endpoints together cost below 2⁻¹⁸⁰.

On a stratum with exactly one Boolean coordinate, choose a surviving four-dimensional face of 16 cells in [80,272). For a bit below four restrict the aligned interval [96,128) to the indicated value. For a higher bit use a surviving aligned length-16 block. Freeze all other cells as translations. Each logical lane now has sixteen independent four-bit inputs. Let H be the collision probability in one lane at the fixed point. The same H applies to all 32 lanes and they are independent. Before fixing the point,

    E H ≤ 2⁻⁶⁴ + 4/(Q−2).

Indeed equal input arrays cost 2⁻⁶⁴. Otherwise after factoring out the nonzero fixed-axis weight the difference is a nonzero multilinear polynomial on four axes, as seen by evaluating it at vertices. Schwartz–Zippel on the non-Boolean coordinates gives the second term. Discard H>2⁻²⁷ by Markov. Else the full collision probability is at most 2^(−27·32), since the lane representation is invertible. Cauchy against the list gives conditional probability below 2⁻⁴⁶. Weight these estimates by 18/Q and discard multiple Boolean endpoints at 144/Q². Including the grid density the entire D₃ cost is below 2⁻¹⁶⁰.

Use the paired B₃ test and the [four binary reductions](fourbinary.md) of the updated triangular argument. This needs no eight-cell H test and allows four C₁ restrictions on [32,64). Row 11 on the interior and both D₃ readings were tested with the first 64 setup cells fixed, so the V₃ rank proof uses the same corrections. The revised costs fit the numerical allowance of beyond.md.
