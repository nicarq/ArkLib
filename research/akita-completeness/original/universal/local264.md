# Joint retention of X₂ and all 36 early low products

Keep the strong root and affine observations of [retain.md](retain.md). The qualification below replaces every test on F in that note. It allows all 36 early low products E of [keep.md](keep.md) to be retained in **each** separate group comparison, with no requirement on their rank. The probability of reaching X₂, meeting the tests and losing any stated projection is below 2⁻¹⁵². There is no price for not meeting the tests.

For the 84 geometries of [shape.py](shape.py) use the scalar map H=(F,E) and require

    rank H(W∪C) − rank H(C) ≤ 1536.

Use the fixed L1 point and the actual F values to form E. No T₀ value, variable T₁ value, selected L1 proposal or E value is used. This is the codimension of the attainable W changes after preserving H with corrections in C. One can calculate each scalar rank on a column set by taking the CRT rank of F times 1024 summed over both signs, then adding the rank of the at most 4608 scalar E equations on a basis of that kernel. The difference of the resulting two numbers is the test. In particular when F vanishes, each test costs at most the nine E readings on the chosen band alone, since C corrections can be set to zero. The same proof allows any fixed sublist of E including the group's E using that list in H. As in shape.md one may alternatively omit failed low targets, with no guarantee that the omitted targets are preserved.

## Openings and variable T₁

Use the order of [arbitrary.md](arbitrary.md), retaining all E as potentially dependent constraints. In estimates of failures use [complete.md](complete.md) and the independent actual root quotient, exactly as in [keep.md](keep.md). In particular the F values, and thus E direction maps, can be computed on the earlier setup prefix independently of T₀. No values of E must be retained in this auxiliary comparison. The two early B₁ readings are kept and the two late ones can be independently substituted before counting the rank with both first Y compressions included. No D₁ value is needed to determine these maps. For the later rank failures the independent T₁ comparison supplies all 45 readings.

First add D₁ on [132,218), keeping F, all E and both early B₁ maps. The Y compression inputs are outside this range. The ring cost is at most 65 and scalar cost 5630=36·128+1022. By the paired shortening of [row29.md](row29.md) and ordinary projection, the rank at Hankel rank r is at least 8·21r−⌊5630r/128⌋ for r<64 and 8·21r−5630 otherwise. The same interior opening law as in arbitrary.md applies.

For openings on rows 14 and 15 use the 22 local positions of shape.md and a section on the attainable W changes preserving H. Its coefficients are fixed over the varied opening letters. The rank before the scalar costs is 22·8·52 on the overlapping D₁ band, and 22·1024 on other bands. Charge 1536 for the lost W directions, 1022+510 for the early B₁ equations and first Y compression equations, and 3·128 for other openings. On the overlapping band count all D₁ duals. Else charge 511 more scalar conditions and count only the opening dual. The former surplus is over 2000 bits and the latter larger. E needs no further charge.

Next add the 45 variable T₁ products and A₁ as in arbitrary.md, but use the [keep.md](keep.md) treatment of both first Y compression equations so that one can work on [4,254). The scalar cost is now

    d = 36·128 + 4·128 + 1533 + 510 = 7163.

The non-anchor exclusions of arbitrary.md leave at least 24 positions beyond ring costs. For the anchor t=96 in group 5 and 66 elsewhere take [4,254) except 218,219 and 2t,2t+1. The anchor affects no retained opening coefficients. Use the strong root formula of keep.md with 137r, 23r top hits and this larger d. In the middle range 64≤r<128 the loss is ⌊1533r/256⌋+5630. This gives an anchor price below 2⁻¹⁵³ over all seven groups and 4096 prospective proposals. For both late B₁ readings take [80,216) exactly as in keep.md, adding 4095 equations to both d and the large-width part 1533. The two new multiplier slices use only variable products and no E or opening maps use those digits. This proves the needed opening projections with all E retained.

## Responses, late raw rows and the high bands

Use the calls and sections of shape.md, this time on the W projection of ker H of codimension at most 1536. To extend W corrections through interior T₁ readings, add 36·128 scalar equations for E in each rank test on C, leaving more than 5000 bits. The same additional cost for the two boundary readings on the late raw calls leaves over 7000 bits. These costs are only for the correction tests. The resulting sections preserve H automatically, hence the response and raw counts charge only the 1536 lost directions, with no further E equations.

In the response tests charge the two boundary T₁ maps directly as in shape.md. With h other non-E low products through row 22, the surplus is at least

    14·7200 − (8/s)(5112+4096+1536+128h) − 2048s ≥ 1500.

In the late raw tests with h other non-E low products the corresponding bound is

    4(|W|1024s − 1536 − 5112 − 128h) − 2048s ≥ 500.

The restricted section maps in both counts see none of the varied donor digits through F or E. The high-band tests keep the whole prefix and hence all E. The anchor allowance, the earlier complete comparison, the opening comparisons, the high-band estimates and 2⁴⁰·2⁻³⁵⁰ for the remaining counts sum to less than 2⁻¹⁵² as checked in [local264.py](local264.py).
