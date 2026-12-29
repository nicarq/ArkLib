# Full paired-column comparison for the last 45 T₁ products

This written result uses the exact shared-tape process in original/{StockSource,StockFold,Challenge}.lean. Run python3 -B suffix.py in this directory. Its only input condition is the first, weaker lift test of original/rank/root.md. No rank condition on the fixed T₁ rows, no root opening test, and no exclusion on either point is used.

## Statement

Set D=2048, q=2³²−99. Fix the input, the ordinary point, and any returned root proposal. The proposal search at the root is independent of the setup. Regard U as 2560 big entries in R=F_q[X]/(X^D+1). Require T₀ to be onto, and require the combined T₀ and upper product with z₀ to have the same image on [1408,2560) as on the whole tape. It is enough that the combined map is onto on that tail. If this test is only imposed on some returned root proposals the others are outside the conclusion.

Fix j in [0,512). On arrival at S₂ all the raw products T₁[65:110] admit replacement by independent uniform field products at cost <2^−167 in total variation while retaining:

* all point and mask tables, T₀, the initial 32 big setup entries, the formal D₀ and B₀ products, the actual aQuotient₀, hence all S₁,
* all T₁[0:65], the selected L₁ mask, response, opening, consistency, and
* every remaining suffix cell of S₂ at j+512i, 0≤i<60.

This means comparison to the actual retained marginal times independent field products. It is a joint subprobability comparison with earlier stopping, not a claim after conditioning on reaching S₂. No L₁ nonce multiplier is needed. Extend the replacement to complete independent radix-16 grids at cost (2³²/q)^(45D)<1.01 on nonnegative tests, before packing. The comparison preserves no L₂ passage. It is separate for each j. The covered T₁ cells are precisely positions [24128,29888) of S₂, so in the pair there are 11 or 12 of them and at least five per cell. This theorem alone does not give eleven donors per response cell.

## Which readings suffice

In units of 128-word cells, the three initial pieces end at 12288, 15808, 29888. The consistency quotient ends at 29920. The A₁, B₁, D₁ high quotients end at 30048, 30112, 30128. Compression pieces end at 30384, 30448, 30456, 30464, 30496, 30528, 30532, 30536. Padding follows. The only possible hits in the suffix are:

| i | j | data |
|---|---|---|
|58|192…223|consistency|
|58|224…351|A₁ high quotient|
|58|352…415|B₁ upper|
|58|416…431|D₁ upper|
|58|432…511|first B₁ bits|
|59|0…175|first B₁ bits|
|59|176…239|first D₁ bits|
|59|240…255|first compression highs|
|59|256…319|second bits|
|59|320…327|second compression highs|

For 352≤j<416 only one cell is present and it uses a single B₁ slice floor((j−352)/16). Likewise 416≤j<432 uses only a D₁ upper cell. In every other case hold the **reduced** D₁ and all four reduced B₁ products. The retained prefix then determines both compression layers. If j∈[224,352), also retain the one underlying 128-field-word interval of A₁, starting at 128((j−224) mod 16); the last formal coefficient is always zero. There is no need to hold the entire A₁. This distinction is used below.

## Root comparison

Follow the root affine tree, observing T₀, the upper product with z₀, D₀ and U[0,256). Before observing that prefix or D₀, every prefix through big slot 1407 is freely adjustable at fixed T₀ and root high product, by the lifting assumption. In particular the actual root high product need not be independent of T₀. The prefix and D₀ together are independent of T₀. D₀ has a fixed multiplier, with 511 scalar equations.

Outside a joint event <2^−15980, the formal B₀ products can be replaced by independent uniform formal readings while retaining those data. Indeed vary [256,1408), lifting through the far tail as above, and impose D₀. For any nonzero eight-tuple dual of concatenated Hankel rank r, testing those directions against the independent raw T₀ digits gives at least 1152·8r−511 scalar equations. This is the transpose calculation in original/rank/tile.md. There are ≤2q^(9r) choices for r<256 and ≤q^(8·511) at r=256. Extend T₀ to its 32-bit grid at density <2 and charge two bits per pivot as in local.md. The check in suffix.py gives the price. This failure test uses only T₀. On good leaves arbitrary directions on [0,256) preserving D₀ there lift through the earlier measurements, by first correcting the root high product and T₀ on the far tail, then B₀ as just proved. Equivalently one can replace B₀ by new uniforms before any further rank calculations, paying the exception once. The same comparisons of the later laws follow since no later observable in this theorem uses setup outside the retained prefix.

In the substituted experiment expose the first 32 slots, D₀, and all 65 fixed T₁ products, called F. Jointly these readings are independent of T₀ since F has prescribed source rows. The remaining prefix directions include all directions on [32,256) preserving F and D₀. This is true even if their readings are redundant. Indeed on an affine prefix leaf the extension count in the unobserved slots is constant. The new B₀ is independent. The S₁[109] portion affected by the actual root quotient lies inside big slots [129,141): the T₀ digits end at local slot 128 and consistency takes 256·11 words before the D-digit-plane block of length D·11. Avoid this interval whenever varying T₀ in a rank proof. Also avoid [218,220), where D₁ would use that row's opening. The other root suffix quantities are fixed independently of T₀.

## Two linear algebra estimates

All scalar ranks below are over F_q. The ring has two degree-1024 CRT fields as in extraction.md. A kernel of p ring equations on n big slots has at least n−p free coordinates on each sign. For a fixed scalar map H on one big slot of rank r, its application separately to the n slots has rank at least (n−p)r on this kernel. Indeed the first sign contributes at least (n−p) times the dimension of its one-slot image. Quotient each output by that one-slot image and project the second sign to its own free coordinates to obtain the remaining dimensions. Additional scalar equations cost at most their number. For a single-sign negacyclic dual only one sign is needed. A concatenation of degree-256 maps on each of eight small slots has one-big-slot rank eight times its small-slot rank.

Here is a sharper estimate for low-rank endpoint maps. Along with p ring equations allow d scalar equations grouped into complete formal or reduced degree-256 products, with arbitrary fixed multipliers. On the remaining kernel the projection to the first r scalar coordinates of each big slot (or the last r), 1≤r≤256, has rank at least

    nr − floor((256p+d)/floor(256/r)).

To prove it, regard coefficient functionals as ordinary coefficient vectors via dot product. The ring equations span a submodule W, since their kernels are stable under the orthogonal shift by X. Let V be the span of the d other rows. In each 256-word chunk, away from its first coefficient, shifting an element v of V by X amounts to shifting its product dual: for formal products the entries of that dual are indexed i+k, and for reduced products the shift is negacyclic. The same shifted dual works on every chunk, so Xv=v' plus a vector supported at the chunk starts, for some v' in V. For a formal product one can set the new dual at index zero arbitrarily, since all indices in question are positive. The analogous backward shift has a discrepancy only at the chunk ends. Thus reversal reduces the last-coordinate case to the first. The reversed W is again a submodule since reversal conjugates the shift to its inverse.

Let m be the loss from full coordinate projection. Then m independent low-coordinate rows belong to W+V. Project to one degree-1024 sign field L and use its subfield E generated by X^256. The order of q modulo 16 is four, giving [L:E]=256. The E-span of W+V there has dimension ≤256p+d. For each such row w, shift by X^a with a=0,r,2r,…,(floor(256/r)−1)r. By repeated use of the displacement formula, a row in W+V has that shifted value up to an error in the first a positions of each chunk. Over E these errors have degree <a in the basis 1,X,…,X^255. Thus the resulting rows are independent over E, by triangularity in blocks of r: the leading block for each shift consists of the original m independent scalar rows, still independent after extending scalars. Hence m floor(256/r)≤256p+d.

If all eight chunks per big cell contribute their first r or last r coordinates, an alternative bound is

    8nr − floor((2048p+d)/floor(256/r)).

The same triangular argument works directly over F_q, with the leading blocks now at each chunk's corresponding positions. No field projection is taken.

## Freely varying the 45 raw products

In the case of compressed cells retain first the reduced D₁ and the first two reduced B₁ slices. Their multipliers use S₁ and F only, so they impose ≤768 scalar equations in addition to D₀. For a lone B₁ upper cell in slices 0,1, retain both formal early products instead, with ≤1022 equations. For a lone D₁ upper retain its formal product, with ≤511. For a lone B₁ upper cell in slices 2,3 impose no such extra equations. With S₁ fixed, these are affine observations.

Add products 65,109 first, then all interior products except 66, and finally 66. For 65 use big directions in [141,218) ∪ [220,254). For 109 use [34,126). For interior t use

    C_t = [32,254) minus [129,141), [218,220), [2t,2t+2).

For the rank probability calculation at one step vary only the width-256 T₀ groups meeting its chosen cells. Every affected eleven-plane group is internal to row t as checked by suffix.py. On the selected directions all preceding multipliers and preliminary scalar constraints are fixed independently of those groups. Indeed D₁ uses two big slots per opening, and the two potentially varying openings t and 109 are avoided. All preceding T₁ multipliers on these directions avoid the root quotient and their own raw digits are unchanged. The fixed F and earlier B₁ multipliers are independent of T₀. This check is before imposing any rank event, any L₁ selection, or the value of the actual root quotient. The final affine leaf still uses the actual quotient.

For a proposed nonzero dual of the new product supported on one CRT sign, the transposed equations on the raw digits have rank at least 26·1024−1533. Both signs give at least 26·2048−1533. Indeed after the preceding ring equations each sign retains at least 26 big coordinates on the specified directions. The 1533 covers D₀ and the largest preliminary scalar cost. The digits cost two bits per pivot at density <2, and the one-sign and both-sign counts are ≤2q^1024 and q^2048 respectively. Every net exponent exceeds 16000. This suffices including 66 if no A₁ observation is made.

## The one A₁ interval together with product 66

For j∈[224,352) use the reduced preliminary constraints and a single prospective valid L₁ mask tuple. Take a union over 4096 proposals at the end. On C₆₆ there are n=208 big directions, p≤109 preceding ring constraints and d≤511+768=1279 scalar equations. The varying row's multiplier in the integer response is the reduced product by its expanded mask m, which is a unit by the short-pair test. For a dual λ of T₁[66] and ν of the specified A₁ upper interval (zero on its omitted coordinates), the variable part on a slot has the form

    θ · red(U P) − ν · upper(U P),    P=red(m S₁[66]),

where θ is obtained from λ and ν by applying the dual of the invertible change T↦red(mT). More explicitly θ·red(mT)=λ·T+ν·upper(mT). This is exactly the two-term Stock.aQuotient, because red(U P)=red(m T) with T=red(U S₁[66]) on that slot. Contributions from other rows are fixed offsets in these equations. Thus the Hankel dual h has low coefficients θ and high coefficients −θ_i−ν_i at D+i for 0≤i≤D−2. The map from (λ,ν) is injective. The product by m on the raw digits is invertible, so the rank on setup directions gives the equation rank on the varying digits.

For Hankel rank r≥22 the first linear estimate gives rank ≥99r−1279. The projective count is ≤4·2^(32(2r−1)) by original/rank/tile.md. For r≤21 the sequence is necessarily supported at one end, as follows.

Use the degree-r homogeneous recurrence of tile.md. Write its first and last nonzero indices as a and r−b, leaving ordinary nondegenerate recurrence order u=r−a−b on the middle of h after trimming a entries at the start and b at the end. The sequence ν_i=−h_i−h_(D+i) satisfies that recurrence on its own middle, indices a through D−2−b. The single observed interval has length ≤128, leaving a consecutive run of at least u zeros in this middle. Since both recurrence endpoints are nonzero, ν vanishes on its middle. This also holds for u=0. Now the middle of h satisfies h_(D+i)=−h_i throughout their overlap. Extend its nondegenerate recurrence to a two-sided sequence if u>0. The shifted sum of this sequence and itself then vanishes on at least u consecutive indices, hence everywhere. The recurrence polynomial is coprime to X^D+1 by its degree, so Bézout forces the whole extended sequence to vanish. For u=0 the middle was already zero. The only possible remaining entries of h lie at its first a or last b positions. Their contributions to ν occur at the corresponding two ends, so one length-128 interval permits only one of these ends. A sequence supported at an end of exact length r has Hankel rank r and tests precisely the first r or last r setup coefficients per slot by triangularity. This proves the claim and gives at most 4·2^(32(r−1)) projective choices.

Use the endpoint projection estimate with (208,109,1279), again charging two bits per pivot. Including density two, 16 possible intervals and 4096 proposals, the total cost of this simultaneous test is <2^−169. No conditional assumption on the passing mask is used. Thus the 45 products are jointly onto with the selected A₁ interval on good histories, modulo all retained earlier observations.

## Late B₁ cells

For each comparison requiring the late reduced slices or one late upper cell, condition now on all T₁. Use directions on [80,216). These 136 big slots see fresh multipliers from products 65…81 and 92…108 in the late two slices (the slice starts are 55 and 82). In the rank calculation these raw products can use complete independent radix-16 grids, density <2, by the just-proved projection. The direction kernel is determined before observing their values: it holds all 110 ring products, D₀ and the relevant preliminary constraints, and the one A₁ interval if present. Hence its definition does not involve the raw late B₁ digit multipliers.

For a nonzero reduced dual of the two late slices, the small-slot concatenated rank is ≥128 by the degree-128 CRT factors of X^256+1. The rank on this kernel is ≥8·26·128−511−768−128. Each scalar pivot on the fresh digits costs four bits. Even the full q^512 count leaves >16000 bits. The two reduced readings can therefore be made independent uniform on the comparison at negligible cost. Their values and the retained prefix give the required compression cells.

For a single upper cell of a late slice, no other suffix reading is needed. Hold the whole formal upper of that slice. A dual of its upper coefficients of rank r has at most q^r possibilities: if the first nonzero index in the full formal dual is k≥256, the Hankel rank is r=511−k by reflection and triangularity. For r≥3 the equation rank is ≥8·26r−511. For r=1,2 apply the eight-chunk endpoint estimate with (136,110,511). The sum over all 255 ranks at density two is <2^−290 by suffix.py (the ranks ≥128 already have surplus >16000). This supplies the required uniform upper reading on the comparison.

Each substitution is an affine uniform replacement on good leaves, with a joint exceptional mass charged before any later selection. The good tests may be discarded after each estimate. Combining the errors and allowing twice the change for the retained marginal gives the stated per-j bound. This does not replace the need for the input lift condition, the later T₂ projections, or the remaining tail estimates.
