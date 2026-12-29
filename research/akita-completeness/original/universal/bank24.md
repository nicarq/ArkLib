# Any twenty-four slots suffice for both bank tests

The following widens the support condition for the response opening table of [bankprice](bankprice.md). Fix any admitted native input and query. At each row r<12 pick c with [48c,48c+16) in that row as in bankprice, before the setup. Among the 44 slots u≡c mod 256 in [16768,28032) require **any 24** with active native packet floor((u−16768)/11). No pivot, rank, relative position or joint grid condition is needed. The 24 can all include a top digit. Another permissible row choice is the original twelve top-free slots via [banktwelve](banktwelve.md). Either criterion removes both bank tests on that row in the honest acceptance bound. With both criteria used on different rows, all charges together including the endpoint terms are still below 2⁻¹⁴⁵. Choose one route per row in advance. The checker charges both exceptional rank bounds over all twelve rows, uses a single uniform constant-factor bound per bank and pays the regular and singular endpoint sums only once. No conclusion about the ordinary score for the remaining rows follows.

Run bank24.py next to bankprice.py and lanedensity.py with ../l3 on PYTHONPATH. Also use bankconstant.cpp as in bankconstant. This is an analytic argument and finite arithmetic verification.

## A shared character bound

Take J=24. Follow [bankconstant](bankconstant.md) through the single grid word lemma, including Hölder over the chosen slots, the centered grid and the first-passage majorant once at overall cost 1.0001. The replicated sum B has atoms bounded by 2^(a_d−128d) modulo 2^d, with a₁=4, a₂=7, a₃=60 by charge(d,24). Each slot grid is uniform modulo four including the top because the four lifts modulo four remain uniform given all lower letters. Distinct stride classes are independent there, and also on the full grid because the 256-word chunks preserve the scalar residue mod 16.

If any stride class carries a character of order eight on the response, use the entire class, discarding the others inside the replicated average. Write v for the valuation of that test polynomial after reducing the order to eight. Its output under transpose convolution has atom at most 2^(v−324) modulo eight. The sum of moduli of the grid characteristic over these outputs is bounded by one for a top-free slot. For a slot with its top chunk at index i=0,…,7 use

    Tᵢ = (Σ_{t even mod 16} top(t,1+i Σ_{s even mod 16} S(s)))^16

in bankconstant notation. Indeed the preceding sign-weighted absolute sum starts at most one and increases by at most Σ S at each lower digit, since the factor 1/8 on the zero branch cancels the eight frequency choices. Each top letter has at most i preceding lower digits in this slot. There are 16 top letters in one stride class. The same bound works if summing over even residues modulo eight with the maximum lift to sixteen. There are just four available slots of each type i, since 8(u−16768) cycles modulo eleven four times. Taking the geometric mean T of the largest 24 bounds gives T<2⁵⁸. Therefore the character bound before common density is

    R·2ᵛ,   R=T·2⁻³²⁴.

If there are several such classes take the least valuation.

## Rank over the four axes

Use the same charts, multiplicities and reduction to modulo eight as in bankprice. Expand a fixed chart indicator by uniform dual labels, one four-scalar label for each equation in the quartic order A/(8). Even labels throughout have fraction 2^(−number of scalar equations). After dividing by two their contribution is this fraction times the modulo-four chart bound of bankprice. Indeed each characteristic on the replicated grid at modulus four is either zero or one conditional on B. Thus inversion on the even labels gives the uniform modulo-four grid image probability, and the valuation proof applies with bit count two instead of three. The code uses tail(256) for the zero case and the same bins as bankrank.py. No factor for a selected stride class occurs.

For m=11,k=1 and m=8,k=2 there are 2m rows and k kernel columns, with 8mk scalar equations. Any tuple with an odd label gives a binary nonzero stride test because the pivot chart has an identity on k axes. Write Z=1+R₀⁸ where R₀ is the polynomial variable. In each binary stride class the dual response test polynomial is

    Σ_{h=0}^7 R₀^h Σ_{j=0}^3 a_{h,j} Z^(2^j).

Indeed the two lanes sit at offsets floor(t/4) and floor(t/4)+4 modulo eight. Neighbor j adds a shift by 8·2^j and the center is subtracted. For a given bank and lane, its four scalar coefficients in direction j are precisely the four binary dual entries obtained by transposing multiplication by the chart entries on the k equation labels. All these addresses across banks, lanes and scalar components are distinct. A nonzero class thus has valuation at most 71 by degree. If every nonzero class has valuation at least 40 then Z⁵ divides each. By independence of the eight residues in the polynomial module over binary polynomials in Z, all a_{h,j} for j=0,1,2 vanish.

For k=2 some pivot lies among those first three directions. Its entire dual label must vanish modulo two in every row. This costs fraction 2^(−4·16). For k=1 the same reasoning costs at least 2⁻²² if any of the first three entries is nonzero modulo two. In fact multiplication even by a nonunit, if nonzero modulo two, has rank at least one since it acts nontrivially on one. The remaining charts have pivot in the last direction and all three other entries zero modulo two, a fraction 2⁻¹²/4 among the enumerated charts. Consequently in addition to the even labels the average bounds over charts and all labels are

    R [2³⁹ + 2⁷¹ (2⁻²² + 2⁻¹²/4)]   for k=1,
    R [2³⁹ + 2⁷¹ 2⁻⁶⁴]                for k=2.

## Pair rank

Here there are fifteen equations, hence sixty scalar labels. Use the even contribution as above with the pair bins of bankprice. For a tuple having any odd label the pivot lane has a nonzero binary coefficient at a noncentral vertex. If v≥8l on all nonzero stride tests, each polynomial is divisible by (1+R₀⁸)^l. The pivot lane sits entirely in one residue modulo eight per stride class, distinct from the other lane. In that residue the binary polynomial in R₀⁸ on sixteen coefficients is uniform subject to its sum being zero, when labels are drawn uniformly over all tuples. This is because the fifteen noncentral coefficients are unconstrained and the central coefficient is their sum. There are four independent such residues, one per scalar coordinate in its own class, due to the identity pivot. For l≥1 divisibility adds l−1 more independent binary constraints per residue. Thus summing over the least valuation v in [8l,8l+8) costs at most

    Σ_{l=0}^{15} R·2^(8l+7−4 max(l−1,0)).

Only fractions among **all** labels are used. The union of all rank charges including chart choices and density costs less than 2⁻¹⁵³.

## Constants

Use the first eleven vertices as in banktwelve, with N=22. In its comparison through the order-four terms use a₁,a₂ above. For maximum order eight take a class of least valuation v among those of maximum order, costing R·2ᵛ by the shared character estimate. For order sixteen with some order-eight class do the same on any such class. For order sixteen with no order-eight class but some order-four class the latter forces B divisible by π^(256−84) on each replicated grid. Therefore every primitive class output is even. Use the shared estimate on a primitive class of least valuation, maximizing the lift modulo sixteen. The counting bounds octal, mixed, other in banktwelve apply unchanged.

For m primitive classes and remaining orders at most two use the primitive proof in bankconstant, replacing its D(v) by

    2^(v−324) a^(128−v) b^v (t/a)^16.

The top correction is now paid in every slot and v≤84 leaves enough room to choose the consecutive constrained interval outside the top chunk. This gives ε<2⁻¹⁹. Use the same union on the eleven vertices and deterministic slope lemma as banktwelve, then the fresh-point minor charge. Across 192 banks the total constant-factor charge is below 2⁻¹⁵³, including ineligible-for-this-method rows served instead by the stronger constant bound of banktwelve. The final arithmetic assertion pays 2⁻¹⁵³ for constants and uses the exact computed rank charges.
