# Local high donors with a scalar rank loss on every window

Use [localouter.md](localouter.md) for the 114 products, the four faces and the unchanged price 2⁻¹⁷⁶. Keep the exterior B₀ condition and local native isolation tests, with new response windows and sources below. Replace its first test by this scalar test.

For each required high band and window take setup changes only there, on one pure ordinary sign at a time. Compute their image under (T,D,A) modulo the image of the setup slots [640,2560). Require the scalar dimension of this quotient image to be at most

* 3200 for the response windows below,
* 2700 for the opening and late windows of localouter.md.

This uses only the fixed input and returned root proposal. It suffices, in particular, that **T alone** can be restored beyond slot 639 for each window. Lift T linearly, then enforce the pulled-back D,A at cost at most 511+2047=2558 arbitrary scalar equations. No independence of T from P and no correction of A separately is required. One can also allow T loss within the joint scalar bounds.

## A sharper count

Use the allowed directions at fixed T,D,A, then correct B₀ on the exterior. For a nonzero ordinary sign functional on a tested product, the same trace-pairing argument puts the projected target in the span of p other arrays over the small sign field, plus a scalar space of dimension at most d, the stated rank cost. These spaces are counted on the earlier marginal. Determine the field span by at most p cells at 512 bits each as before. For the remaining affine slice undo packing on the projected sign by [mixedphase.md](mixedphase.md). This is a prime-field invertible map. Every determining scalar now takes only 16² possible values, from a raw digit pair, and projection is injective by shortness. Including the nonzero dual the list costs at most

    p·512 + 8d + 2048 bits.

## Responses first

Use W={j in [39,64) : 64r+j divisible by 3}. Choose the seven source rows 77,78,79,80,96,101,102 or any seven with the same exclusions as localouter.md for this W. Require the local isolation on the native blocks meeting their selected response columns. All peer multipliers on W are fixed in the pricing variation **except possibly row 29**. As before, none of the tested response columns sees the actual first quotient. The opening of row 15 at these offsets is past its opening portion. The seven sources avoid the openings of row 14 and all raw T₁ products seen on W.

List every possible row-29 multiplier at these positions. From [Stock.foldParts](../StockFold.lean) and the offsets of [suffix.md](suffix.md), in ordinary-cell indices the two quotient intervals are [30448,30464) and [30528,30536). Each cell in them costs 512 bits. Other used cells below 30536 are negative bits costing 128 bits each. The rest are zero. For r modulo three equal to 0,1,2 respectively the list costs 10240,14336,12288 bits. This needs no assumption about the distribution of those cells. With p=29 and d=3200 the 7200 bits per column leave at least 768 bits beyond both lists. Test all prospective L1 masks in pricing these failures. For d=2558 the minimum surplus is 5904.

## Other rows

Drop all twelve high response rows of the band from the peers in testing each remaining high product. They can be added back through all other products by the preceding directions. Use exactly the opening and late windows and source hypotheses of localouter.md. At most 17 peers remain, so even d=2700 leaves over 400 bits against q¹⁰²⁴. Thus the same hashes and opening comparisons apply. In particular the D,A pullbacks on allowed directions are fixed independently of the varied native letters, even if the actual value of A is not held on the pricing marginal. The nonresponse tests involve no mask choices at L1 once the response products are removed.

The numerical checks are in [widelocal.py](widelocal.py) and localouter.py. The 2³⁰ copies of 2⁻⁴⁰⁰ still fit beside the previous exterior and opening prices. This argument permits no loss of the whole high setup when retaining T. If T itself determines every high position, changing the high products at fixed T and X₂ is impossible.
