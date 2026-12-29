# Another source of digits for the last row

Use the strong root conditions and the actual seven affine comparisons of [shape.md](shape.md). The same conclusion and price hold with the alternate tests of [recovery.py](recovery.py). For its W,C use the same two CRT rank increments of F, at most one on each sign, or at most three for the opening calls in bands 1,2,3. The new choices all avoid using any of slots 4 through 11 in W. There is no requirement that those slots be free on the affine leaf. See [pinned.md](pinned.md) for a family where none can change.

In particular the rank part of [reserve.md](reserve.md) may use these tests. The pre-mask matrix and root conditions remain. This result concerns the analysis of the original random variables with no increment in message length.

## The last eight positions

For row 29 in band 0 the last eight whole raw slots usable by shape.md can all be fixed by the early observations. Use instead the high quotient already in [Stock.aQuotient](../StockFold.lean). The layout in [suffix.md](suffix.md) puts it in cells 29920 through 30047, precisely local slots 14 through 21 of row 29. On the comparison of [complete.md](complete.md), given the earlier data, T₁ and the late formal B₁ readings, the actual quotient has 2047 independent uniform words followed by a zero. Indeed the high term involving the reduced images is then fixed, and subtracting an independent uniform upper product is a translation and reflection. Extending to the full digit grid costs less than two even together with all 45 T₁ products.

The **values** of these words are not the coefficients of the linear map fixing A₁. The map uses Z₁ and the earlier T₁ maps. Consequently we can count a failure of the later affine projection on the independent grid without changing the maps that specify its kernel. The two compression layers do not read A₁. All other products on this row in the group have these same relative positions excluded from the correction set. No B₁ address of a raw digit has to be excluded in this case. After fixing the earlier comparisons, varying the A₁ digits therefore changes only the chosen product's multiplier on the directions used in the count.

Use the same high and low correction arguments for T₁ as in shape.md. In bounding the transpose rank on a full grid subtract eight scalar coordinates for the last word. For s=1,2 active small signs and eleven other low products the remaining exponent after counting duals is at least

    4 ((8−1)1024s − 5112 − 11·128 − 8) − 2048s ≥ 512.

All remaining late calls use the raw proof of shape.md with the new indicated sets. Corrections avoid both the other copies in the same group and the corresponding B₁ addresses.

## Other calls

For row 14 or 15 in band 0 take the fourteen interior opening slots 12 through 25, freezing all other copies. Their D₁ copies lie in bands 2 or 3 by [arbitrary.md](arbitrary.md). The non-overlap argument there applies with at least thirteen full positions per sign after the F test, even paying the 511 D₁ equations. Other opening calls are unchanged.

For responses, add row 1 in band 0 first in group 4, after the opening products. This step has only six other low equations of width 128. All other responses can then be tested jointly in their group, counting up to fifteen other low products as in shape.md. In band 0 take eleven triples for row 1 and twelve for each other row. For these calls there are at least 90 correction positions in [130,254). On these first add T₁[65] after F, using the same high-set argument as for a late target. Now add the 43 interior products on C, with at least 130 positions. The surplus is at least 2(130−66−42)1024−32768. All these restricted T₁ maps are fixed over the seven-donor variations, since the source columns are excluded. Hence among the two boundary products only T₁[109] still needs to be charged as 2048 scalar equations. The low plane entropy bound of [fullrank.md](../rank/fullrank.md) works for any positive number of these internal columns. With h other low products the exponent is at least

    7200 |W| − (8/s)(5112 + 2048 + 1024s + 128h) − 2048s ≥ 700.

For other bands the response proof of shape.md applies directly. The total number of calls, comparison densities and earlier exclusions are unchanged. In particular the late and response estimates fit inside the same allowance for new failure tests. No independence of two groups is used.
