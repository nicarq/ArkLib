# Pricing the remaining projection on Q

Use the original ideal experiment on the input and query of variant.md. Keep the earlier hypotheses and charges through wide.md. Here is a written proof of the projection condition in halving.md, without a further rank premise. It adds less than 2⁻¹⁶⁰ in addition to the marker bound below. The marker extension can be charged separately at 2⁻¹⁵⁵. Run qproof.py using globalsetup.py, wide.py and fullrank.py after the earlier checks. All uses of slots except where specified refer to big slots of 2048 words.

## Order and notation

Take Q exactly as in halving.md. We prove simultaneous rank on these 120 slots for 71 T₁ products, the upper product, formal D₁, all four formal B₁ products and all 90 T₂ products on bands 1 to 3. The 71 indices are 34 through 59 and 65 through 109, after holding all earlier singletons fixed. The zero and singleton rows do not restrict Q. Put

    J = {124,126,127,188,189,190,191,192,194,195,252,253},
    P = Q ∖ J.

On P first prove the 71 products, upper, D₁ and the nine T₂ opening products of source rows 12,13,14. Next add the 36 T₂ products of response sources 0 to 11. Return J for B₁, then add the mixed row 15, row 29 and the thirteen raw rows. This is a rank argument at the actual multipliers. Use the auxiliary comparisons from fullrank.md. In particular, when working with T₁ values the actual quotient is held rather than its unknown upper-product summand. The rank of a variation prior to these images is tested on the T₀ comparison. Successful indicators are used by implication and discarded before estimating each bad test. No calculation here conditions a comparison grid on the rank assertion it is pricing.

## Fixed rows and the opening markers

On any specified set S of slots use the fixed-row argument of fullrank.md. On residue 2b mod 6 with b=34,35,36 there are eight random terminal rows. Also take one leading row in residue 34 if any of 92,230,236,242,248 is present, and one in residue 35 if that class is nonempty. For m positions in a residue and k such leading rows, the earlier masked unit argument gives at least

    k + min(8,max(0,m−k−1))

dimensions on each big CRT field, except for the mask charge. Indeed in adding any of the indicated random rows at least two free positions remain beyond the previous span, with independent projected masks of atom 2⁻¹²⁸. This gives at most 48·2⁻²⁵⁶ per set. Write δ(S) for 26 minus the sum of these three dimensions, computed by deficit. The accounting section bounds the number of sets requiring these charges. For the high/low arguments we can choose common pivot sets across both signs by keeping ten positions per residue including the leading pivots and testing these positions as well. When only one sign is needed, an ordinary basis on that sign suffices.

Use global_open.md with the following replacement for the six odd markers in each retained band. Take slots 2t+1 with

    t ∈ {20,21,22,26,28}.

All five are present in P. In band 2 take eleven odd positions as in the second D₁ argument there, including these five. The same proof applies as follows. For row 12 the five columns in ratio order are 64,66,68,80,226. The new highest varying bits after division by the first weight are 1,2,4,7 respectively. Use rows 52,53,54,58 for row 13. The nonproportionality test still has four independent candidates. For a single Boolean direction in column bits 1 through 7 the columns above and the extra 11 cover both choices, as checked. The h-only and odd-column-only cases are unchanged because t=20,21,22 are retained. For the row-14 test all five positions use rows 84,85,86,90,92 and give three or more positions beyond the pair of pivots. Thus only one additional marker choice is needed in the global_open.md accounting, including the mixed D₁ test with nine remaining positions. The previous simultaneous 2⁻¹⁵⁷ bound can instead be used twice, since its calculation already allowed eight choices and the new one alone satisfies the same counts. Allow 2⁻¹⁵⁵ for the extension including its auxiliary comparisons. This gives joint rank d=511+9·128=1663 on the odd positions of P for D₁ and the opening products. The fixed rows use only even slots. Denote these d outputs by O.

## Pricing the incoming upper product

Use the high-product transformation of donor.md, with the final raw row t=96 and a prospective L1 mask tuple. As 192,193 are absent from P and the opening products use rows at most 95, O uses no digit of row 96 on this domain. The joint last reduced product and upper output are tested by a nonzero Hankel matrix H of rank r between 1 and 2048. Count at most 4·2^(32(2r−1)) projective choices by tile.md. In the dependence on raw row 96 every setup coordinate is first acted on by H and then paired with the row through the same invertible mask operator, as in donor.md.

For r<1024, on either single big CRT component the restriction of H has rank r. Indeed ker H consists of homogeneous multiples of a degree-r form, coprime with the degree-1024 irreducible whose multiples give that component. At larger ranks use the actual rank s on the positive component. The negative component maps onto the quotient of image H by that first image, of dimension r−s.

For r≥296, before O the 26 fixed and 44 other variable big ring equations leave at least 108−70=38 free big coordinates on each CRT sign. The projections can use different coordinate sets on the two signs. The positive directions therefore have H-image dimension at least 38s. Modulo the image of the full positive-component domain, the negative directions supply at least 38(r−s) additional dimensions. After O this gives ≥38r−1663. Even at two bits per pivot the margin is ≥256 bits after subtracting 32(2r−1).

For small r use a specified set of n slots and require the other 44 variable equations to be jointly correctable modulo the fixed rows, O and the H-images on those slots. For r>1 use the positive sign and take the specified slots away from a high pivot basis for the 26 fixed rows. Before O their H-images are arbitrary by coprimality. For r<64 imposing O loses at most 13r dimensions by the displacement proof of geom.md applied on the odd slots with d=1663. Otherwise subtract d directly. The following counts are used.

    r                 n
    1                 108
    2–24               82
    25–63              54
    64–127             60
    128–223            46
    224–295            40

For r=1 use all slots and both signs. On the even positions the fixed rows cost at most two scalar dimensions of the H-images, outside the following exception. An obstruction is a dual combination of the 26 products whose value on each even setup slot is a scalar multiple of the same rank-one form h. On the positive big sign the projected form h is nonzero. Work separately in each residue. Use a fixed pool of ten positions containing the available leading pivot if needed. On their rank success take up to nine pivot positions to determine the big-field combination coefficients from the scalar multiples there. For each possibility, if a terminal coefficient is nonzero, any additional position must meet one of at most q possible projected values. To justify conditioning, first fix the leading row and all ten positions in the pool. Each additional constraint costs ≤q·2⁻¹²⁸. There are at least 19 even positions in each residue, leaving at least nine independent additional tests. The projective h is one of at most q+1 choices. The fixed leading rows alone give a scalar space of dimension at most two across the three residues. Thus the rank-one test on all positions loses at most two dimensions to the fixed rows and at most 13 more to O. In every slot a repeated pivot can be chosen at the same raw position. At most twelve such positions are tops. The saving is at least (8(108−2−13)−2·12)/3 bits. No mask-dependent choice of this position enters the preceding T₀ grid.

For every small-r case the required variable products are obtained by the following direction counts. Let H₀ be the high slots of P at least 130 and L₀ the slots below 126. They have sizes 77 and 30. The fixed 26 rows have full rank on H₀ minus 218 and 219, so choose the 26 pivots there on the positive sign. For r>1 choose the n slots avoiding this basis as detailed below.

Add variable row 65 on H₀ minus 218 and 219, then row 109, then the other full rows except 96, in ascending order. For each new row temporarily freeze the positions seeing its opening in O. The bound of eight slots for u≤95 and two thereafter is the same as in fullrank.md. The tests only need full rank of each new product on these temporary directions. They do not need the previous equations to retain their rank under these temporary freezes. Restricting this way makes the tested directions independent of the pivot groups as in geom.md.

On either big sign, for row 65 there are at least 77−2−26−8=41 coordinates in big-field units before d+nr scalar conditions. For row 109, temporarily freezing 218 and 219, use the low projection. All changes to the fixed rows on L₀ can be cleared on the indicated high pivots, separately on each sign using a high basis. To maintain the specified H-images on the positive sign use the chosen positive basis. On the negative sign one may need a different basis. We give the precise count below. The impact on row 65 can then be corrected on H₀ by its already proved rank, provided the two temporary freezes are retained in the row-65 test. For the later full variable rows the worst dimension is at least 37 on either sign. Indeed for the early rows the count is ≥108−26−31−8=43 and for the late ones ≥108−26−43−2=37.

For the exact low count, on each big sign take ten retained high positions per residue including the leading pivot where applicable. These 30 positions avoid 218 and 219. Their rank holds simultaneously as above. Use H-images outside these 30 positions first, then any needed positions outside the 26 positive pivots. This permits different pivot choices within the 30 positions. For r>1 at most max(0,n−45) H slots can be affected by an arbitrary low variation and its fixed-row correction. For r=1 charge all n. Imposing the scalar equations for O and these affected H-images on the initial changes suffices. Row 65 is tested on the high positions with 218 and 219 omitted from the outset, so its correction is available. The low projection has at least 29 big units per sign before these scalar losses, using only L₀.

For clarity the savings for a prior dimension g measured in big-field units per sign and a subsequent loss e in scalar units are

    (8/3)(1024g−e)−32768
    2(2048g−e)−65536.

The first is for a single-sign functional. Its pivot columns can all be chosen lower, even on arbitrary scalar subspaces, since among each pair 1024 apart at most one is a top, and either member spans its projected column. The second uses both signs and the conservative two-bit pivot bound. For the H tests take the minimum and subtract 32(2r−1) more for the possible H. The checker retains a margin ≥1024. The fixed high positions and chosen sets can be selected from root-mask data before the interior grid is used. All tested pivot groups are interior to the corresponding source row. On success these direction counts permit correcting all 44 variable products while holding the indicated H-images and O fixed. The tests for the last row use only these restricted images, so any dependence of other lifted columns on unvaried data is harmless. For r>1 the checker uses two bits per pivot after the O loss. The margin is ≥180, and ≥256 except for the smallest ranks. The joint comparison uses the prospective-tuple union once at the end.

## Weighted projections for the remaining tests

Here is the main improvement over reserving all copies of the varied slots. In a test for the three products of one T₂ row let B₊,B₋ be the bands in 1,2,3 with nonzero dual coefficients on the indicated ordinary CRT fields. Omit empty lists. Write t for the number of active signs and n for the sum of the sizes of the lists. There are at most 2^(2048n) choices, and 2^(2048(n−t)) choices up to independent rescaling on the two signs. For a domain T of big slots and a set Z of local slots, take on each sign and at each l in Z the weighted sum

    Σ_{a∈B, 64a+l∈T} λ_a U[64a+l],

applied simultaneously on all sixteen ordinary positions of that big slot. Empty sums are omitted. These are the projected coordinates dual to the tested multipliers under the ordinary perfect pairing. On the unrestricted domain the weighted projections are jointly onto, since for each sign and local position one can use a nonzero component in that sign alone.

Let w(X) be half the number of nonempty pairs (sign,l) when the domain is X. The homogeneous restrictions on X cost exactly w(X) big-field units on each big sign. Indeed the big CRT components pair the first eight ordinary cells with the last eight by the scalar square root of −1. Each ordinary weighted operation is identical on all sixteen positions, hence commutes with this decomposition. On either big sign each active ordinary sign contributes 8·64=512 scalar conditions per nonempty local position, with disjoint target coordinates. The weighted kernel need only be a scalar subspace. No closure under multiplication by arbitrary big-ring elements is needed.

We claim the weighted projections remain free after imposing all 71 T₁ products when profile in qproof.py passes. Put U equal to T with all slots 64a+l removed for active bands and l∈Z, H equal to T restricted to positions ≥130 and L to positions below 126. Require δ(U)=0, which gives the fixed corrections avoiding the weighted positions. Add 65 on H, 109 via the projection on L and all remaining full products in order. For 65 the dimension before the random multiplier test on either sign in big units is ≥|H|−26−w(H). For 109 it is at least

    max(|L|−w(L)−δ(H∩U), |L|−δ(H)−w(T)).

For the first bound take low increments already preserving the weighted restrictions, then correct fixed products using H∩U, paying the remaining fixed-row deficiency on each sign. For the second take the low and high together, imposing the fixed products first at projection loss δ(H), then the full weighted constraints. In each case row 65 can be corrected on H in the same kernel. For every full row the dimension is at least |T|−70−w(T), by subtracting the previous big-ring equations and the scalar weighted restrictions on each big sign. In these tests O and the upper and B₁ equations are charged later, so there are no temporary opening freezes. The earlier T₁ equation multipliers do not see the interior groups used for the current row. Use the minimum g of the three bounds in the previous savings formulas with e=0. The simultaneous union over normalized weights costs 2048(n−t) bits. The checker retains at least 1024 bits in every call. This proves the claim.

## Response products

In the order ORDER of qproof.py add the three products of each response source. After i sources the extra scalar loss over the weighted projection is

    dᵢ = 384i+1663+2047.

It includes the preceding response products, O and the upper product. Vary the same set of s big cells in each of the seven S₁ rows 96,97,98,99,102,103,104. They are all full interior donors, and the entropy argument of fullrank.md is unchanged. In particular any fixed list of their resulting low response planes on passing proposals has probability at most 2^(−7200s), in the averaged comparison sense proved there. The positions c are 3≤c<252 with 3c=64b+l for the source b and chosen local low slots l. Freeze c in setup and freeze all D₁ positions for the seven donors, namely the four slots of D in the script that occur in P. The varied openings enter no other product of O. These freezes make the earlier equations independent of the variation. The weighted projection uses Z consisting of each l,l+1,l+2. The script checks a nonempty target at each selected low position on every active sign. The resulting weighted directions can be restricted to have every middle and high contribution zero with full projection on the lows before imposing the dᵢ scalar conditions.

As in fullrank.md, annihilating those directions puts the projected low coefficients into an affine space of scalar dimension at most dᵢ. The space is determined by all the nonvaried data. For one ordinary sign there are at most 2^(8dᵢ) short lists by the paired coordinates there. For both signs there are at most 2^(4dᵢ). The checker chooses s with

    7200s ≥ 224 + 2048n + 8dᵢ/t.

The full functional union is taken in this price. In particular normalization was used only when proving the earlier homogeneous projection success. This adds all 36 products at P.

## The reserve and row 15

Arbitrary increments on J can now be lifted through the established equations by corrections on P. Use the ten positions of J below 216 to add the four formal B₁ products. They contain 80 degree-256 positions, with four fresh slice multipliers at each. The checker verifies all indices and exclusions. Use the H(80,0) argument of tile.md. It applies to the projection even with 252 and 253 held fixed. The lifts at this stage do not inspect the fresh inputs, which are used only as B₁ coefficients. The success cost is less than 2⁻¹⁸⁸ on the comparison grid.

Row 15 consists of opening digits, zeros and four fresh T₁ slots at local positions 60 to 63 coming from T₁[4]. Those fresh cells do not enter B₁ anywhere on Q since their B₁ setup addresses lie below 64. For active signs with band lists B let m be the sum over the lists of the number of different local positions in 60 to 63 represented in J on at least one active band in that list. Varying J gives 1024m equations on the fresh digits before imposing B₁. Subtract at most 2044 dimensions after B₁. If both lists use only band 3, including the case of a single such list, subtract nothing. Indeed the 252 and 253 slots project freely and the other ten slots suffice for B₁ correction. No correction then touches a varied row-15 multiplier in band 3. The check in reserved verifies at least 256 bits after the functional union for each support. This proves the row-15 rank.

## Row 29 and the raw rows

Now use Q. Follow the order RAW with index i starting at zero. After the weighted projection the previous scalar cost is

    128(48+3i)+4602,

including the 48 opening, mixed and response products, the 2047,511,2044 prior auxiliary outputs and the subsequent completed products. The weighted sets are selected by raw in the checker. It uses a seeded search followed by verification of every margin. Each ordinary sign and selected local big slot with an active copy still represented gives 1024 scalar equations. The slot count may differ between the signs. For a raw T₁ position the map where in fullrank.py identifies its B₁ setup address, which is held fixed. In particular varying the digit changes none of the earlier restrictions at the tested positions. The projection and tests may thereby use only the restrictions on the smaller domain T. The upper product uses z₁ and does not depend on T₁ digits. Use the independent B₁ and quotient substitutions of fullrank.md.

For row 29 the local big positions permitted by the checker are 0 to 11 for T₁ digits, 14 to 25 for the actual quotient and upper B₁ and 27 to 46 for binary B₁ and D₁ reductions. The first and second compression data that might depend on the varied binary inputs live in positions 47 to 52. Hold these fixed in setup on every band in the tested lists. The consistency cells are not varied. The layout follows from Stock.foldParts and Stock.suffix in StockFold.lean. The comparison of the full formal outputs permits fixing the upper D₁ while varying its reductions, and makes the upper B₁ digits independent of the B₁ bits. A missing final scalar of the actual quotient and of each of the four upper B₁ products is charged by dropping up to 40 individual digit equations. Write N for the remaining rank bound after this loss and all previous conditions. Each independent equation saves at least one bit. If the rank of the binary columns is at most m then ≥N−m independent pivots can be chosen on radix-16 columns. The checker uses the upper bound 1024 times the total number of active binary copies summed over signs. This gives at least N+3 max(0,N−m) bits. For the other thirteen rows every equation saves four bits. The checker verifies at least 256 bits of margin over 2048n in all cases. There is no loss of density from introducing separate pivot conditions on an already used raw word because the full radix-16 grid is independent and every test is a separate joint bound.

## Accounting and scope

qproof.py checks 420 response and 490 later contraction designs, identifying support lists under interchange of the two signs. The same calls work after this interchange. For the fixed rows at most three rank tests per design and a bounded number of initial pivot tests fit within 4000 calls. The rank-one exception uses at most three residues, q+1 possible forms, q⁹ scalar choices and nine independent tests of cost q·2⁻¹²⁸ each. The incoming small-Hankel variable tests are unioned for every rank and the normalized homogeneous calls for every design, covered by the conservative variables term. For the small-Hankel final test, after the projective factor four, the r=1 margin is ≥205, ranks 2 to 24 have margins starting at 180 and increasing by 74, and the rest have margins ≥256. All 4096 prospective L1 tuples are covered. The error calculation includes the auxiliary comparison densities bounded by two, once per failure event. The opening extension is separate, as are previous failures through wide.md.

The extra price apart from the marker extension is <2⁻¹⁶⁰. This supplies the test of halving.md on the stated fixed family only. The proof gives a sufficient joint scalar rank even while holding all other big slots outside Q fixed on the displayed finite system. The root lifts and free higher bands are applied afterward as in fullrank.md. There is no change to the witness, mask filters or reveal order of the honest algorithm.
