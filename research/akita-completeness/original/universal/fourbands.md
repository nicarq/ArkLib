# Four joint late images per row for every input

Use the original setup, input, ordinary query and returned root proposal of [threebands.md](threebands.md). For each X₂ row 23 through 28 choose four of its ten bands. These choices may use the touched native readings T, before the T₁ readings Y. On the reached law each selected quadruple separately has a uniform field upper comparison, preserving its indices, except for structural zeros. A common removal below **2⁻³¹⁹** suffices. Together with [grouped.md](grouped.md) this gives 114 images in thirteen lists. No joint law across lists is claimed. Use [fourbands.py](fourbands.py) with the earlier checks.

Write Gᵢ,Wᵢ,G,P,E,T,Y,X as in threebands.md, with local indices 0 through 8. Let Q be the sum of the two big sign ranks of the native map on G, A the sum using just E, p=Q−A. The projected setup kernel on P through T has codimensions p₊,p₋ totaling p. For any native subset J write Q(J) for its full-tape rank sum.

## The two counts

Suppose each prescribed X costs at least 1024h field words on a common good prior. With T fixed write x,y for the two big sign ranks of all nine Y readings on the remaining kernel, with u,v their respective increments from the two endpoints after the seven middle products. These ranks are T-dependent. The uniform affine law on this kernel gives a second atom bound, conditional on T,

    h₀ = x+y−min(u,v)

in the same units. Indeed the whole middle products expose their full ranks. Through those products the visible endpoint halves retain at least the larger endpoint increment by restricting to that pure sign. Use the following counts, truncating below at zero and interpreting the second as zero when h₀=0.

    high count = 6−⌊A/(8 max(h,h₀))⌋,
    low count  = 4−⌊(p+x+y)/(8h₀)⌋.

Take up to four high bands and then as many low as needed. For the high ones repeat the smallest-drop deletion of threebands.md, preserving P,T and earlier high bands. The order is fixed by the native map alone. Each counted band loses fewer than 8 max(h,h₀) ranks across signs. Apply the pullback counts of [everyraw.md](everyraw.md) using h on the earlier marginal when h≥h₀, and the conditional h₀ otherwise. In the latter case the relevant losses and annihilators are still fixed before Y. In the former, to price a rank failure drop the restriction on h₀ and retain the earlier atom bound.

For low bands take the projected kernel on P through **both T and Y**. It has codimension p+x+y across signs and depends only on T. After requiring zero changes on earlier low choices, the resulting codimension on the remaining bands is no larger. The sum of losses in projecting to individual remaining bands is at most that codimension by disjoint support of annihilators. Again choose a minimum each time, so each counted band has loss below 8h₀. Use the pullback count conditional on T, before observing any Y values. The script checks each extra failure costs below 2⁻²⁰⁰⁰.

On the resulting affine leaves at T,Y all tested multipliers are fixed. The selected products are jointly onto. Indeed the low directions preserve earlier low choices, and the high directions preserve all low choices and earlier high choices. Thus the law is the product uniform law even with the chosen indices retained. All rank indicators in this step are determined at T,Y. Other restrictions can be dropped first for nonnegative tests.

## Increasing h before observing T

When there is an ordinary middle product in the sense of everyraw.md, start with it for h=2. At a stage with j products used and J the union of their touched native indices put q₀=Q(J). For a new index i let w=Q(J∪Wᵢ)−q₀. Append it for a gain of one half whenever

    32767w−6144(⌊(q₀+w+4)/2⌋+j) ≥ 500.

For a middle index gain two halves instead if

    32767w−6144(q₀+w+4+j) ≥ 500.

Process the middle indices first, stopping when none is eligible, then the two endpoints, also stopping when no further one is eligible. A deterministic choice among eligible indices suffices. To prove the gains hold the old touched readings and then the new ones. The two partial packets increase the total rank cost by at most four beyond q₀+w. The annihilator on P before adding the old products costs no more than this total on the two signs. Each previous product costs at most one further rank per sign. The cheaper sign proves the first gain, both signs the second. In detail, at fixed old native readings the annihilators including the previous product equations are known. Each determining position costs at most 6144 bits by [marginal.md](marginal.md), whereas a specified new multiplier determines the whole packets and costs at least 32767w bits. Charge rank failures here before imposing the old Y values. Integrate the successful projections in reverse order as in threebands.md, dropping each last good indicator after use. This proves the required h atom bound without conditioning it on all T.

Here are explicit upper bounds on Q for a stop. Write

    a(q₀,j)=⌊(3072(q₀+4+2j)+499)/(32767−3072)⌋,
    b(q₀,j)=⌊(6144(q₀+4+j)+499)/(32767−6144)⌋.

If the one-half test fails then w≤a. If the two-half test fails then w≤b. Each appended index costs at most 50 ranks from its at most 25 touched packets. Hence for a middle gain of one the rank increase is at most min(50,b+4). For a given number of middle gains evaluate the upper bound putting the two-half gains first. This gives an upper bound because moving a 50 increase before the smaller increase can only increase the latter by monotonicity in both arguments. If m middle products and e endpoints were used, k=m+e, the number of two-half gains including the start is h−k.

At the end of the middle stage bound each omitted middle whole increment by a at that stage. After adding at most 50e bound each omitted endpoint whole increment by a at this later stage. By submodularity these costs still suffice over the final selected set. Add 2(10−k) for the packets outside the selected touched sets and all omitted whole sets, checked in geometry(). This gives upper(first,h), maximized over m,e, where first bounds the starting rank sum.

## Excluding short lists

For either sign write z for its Y rank and pᵢ for its native codimension on P. The whole-array argument of threebands.md gives

    32767(Q−4−50z) < 6144(pᵢ+z)(9−z)+500

outside failure at most 2⁻⁵⁰⁰ per basis. Namely the touched packets of z basis products cost at most 50z rank units to specify. The remaining multipliers are in the native annihilator plus that basis on this sign. Together they determine all but at most two boundary packets. The script uses the resulting minimum pᵢ as required(Q,z). Also first≤50. When one sign has middle rank zero, the starting multiplier lies in that sign's native annihilator. Its whole packets have at least first_actual−4 rank units, where first_actual is its touched rank sum. The same count gives

    first_actual ≤ 4 + ⌊(6144p+499)/32767⌋

outside a further 2⁻⁵⁰⁰ per sign.

Suppose the high count is c<4 and the sum of counts is below four. Then

    p ≤ Q−8(6−c) max(h,h₀),     p+x+y ≥ 8(1+c)h₀.

Use the upper bound for p throughout, including in the bound on first. Loop over x≥y by exchanging signs, all endpoint increments with middle ranks at most seven, all Q≤422, c from zero through three and h from two through sixteen. Whenever that upper bound also covers both required codimensions and the low inequality, ordinary() verifies Q>upper(first,h), a contradiction.

## No ordinary middle product

Use the sparse geometry of threebands.md. If neither endpoint is ordinary, at most two active packets remain, so at least four high bands can be chosen with zero loss. Structural zeros stay zero. Otherwise the visible 128-word comparison excludes X=0 up to the earlier marginal price and q⁻¹²⁸, as in everyraw.md. With an ordinary endpoint use h=1. For A<24 this already pays four high bands.

For A≥24 and Q≥64 take the joint high hash of threebands.md, retaining four fixed indices. Only the image comparison is needed. For 54≤Q≤63, the layout check shows one endpoint has at most 25 possible active packets outside its whole set, so gains at least Q−50 through the other endpoint. Both have whole active packets, since each touches at most 24 possible active ones and r=23 has Q≤46. Start with the other ordinary endpoint and append the first on the cheaper sign through T and that reading. Its cost is ≤⌊p/2⌋+1 positions, so h=2 as checked.

In the remaining cases with fewer than four high bands and Q≤63, one endpoint has at least ⌊A/2⌋−4 whole ranks by subadditivity. Its multiplier escapes the native annihilator on both signs by the same count at cost ≤p positions on each. Thus h₀≥1 outside the stated sign prices. Since x+y≤2h₀, sparse() checks that the low count always completes the four.

The common marginal exclusion below 2⁻³²⁰, fewer than 2¹³ further basis or sign tests of cost 2⁻⁵⁰⁰, the band tests and the negligible hash and zero events fit 2⁻³¹⁹. As before trim any variation on the relevant marginal and lift the trimming to the original histories. All comparisons precede the later nonce choices.

## Residual price

Use [smallbill.md](smallbill.md) with 912 planes instead of 768. The six rows use the four selected indices even when adaptive. The penalty proof uses just the distribution of a list of fixed size, and all sixty possible slots of these six rows still have distinct tiles. Thus at most three products cover each tile. The sufficient residual ceilings are 52350, 47500, 42650 and 37800 for zero through three covered products. The joint price remains below 2⁻¹⁴³ and the complement remains unpaid. Run [bill114.py](bill114.py).
