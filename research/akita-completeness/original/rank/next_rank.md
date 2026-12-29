# From the full T₂ projection to B₂,D₂ and the two first reductions

Use the fixed family of [variant.md](variant.md) and the same honest affine observation tree as in [combine.md](../terminal/combine.md). All indices in this note are ordinary cells of 128 field words, except where explicitly called big cells of 2048 words. All ranks are scalar over F_q for q=2³²−99.

## Required earlier result

At a reached S₂ require the following joint linear conclusions.

* With the first 512 ordinary setup cells held fixed, T₂ is onto on the earlier kernel. Equivalently its rank there is 300·128.
* Arbitrary changes to those first 512 cells can be lifted preserving the previous **noncompression** setup readings and T₂. This uses the homogeneous equations of T₂, without observing its value. The preceding noncompression readings include the formal B,D products of the two early levels, their T images and the high setup products. The compression conditions will be imposed below.

Use the full T₁ and B₁ auxiliary law of variant.md, including the root comparison of donor.md. The claims below count only new failures, with all earlier rank and comparison failures paid separately. The T₂ projection and prefix hypothesis are sufficient conditions for the argument. They must be checked by the preceding projection theorem. On this family S₁ rows 0–3 and 60–64 vanish. Root.md gives lifts of arbitrary changes on the first 640 **big** cells, with corrections thereafter, for the root noncompression readings. This last property is also used below.

Outside new joint mass <2⁻¹⁵⁷, these hypotheses imply the following actual conditional ranks.

1. T₂ has rank 38,400 before its observation.
2. The two reduced B₂ and two reduced D₂ products jointly have rank 512 after T₂.
3. The two first compression reductions at L2 jointly have rank 256 after those four observations.

In particular these give F₂,B₂,V₂ of combine.md on this class. The setup directions in this proof may be chosen on the actual leaf. A test whose coefficients depend on later data is priced in the order described below. No estimates condition the auxiliary grids on the success of a rank test.

## The prefix and D₂

Keep setup cells [0,32) fixed throughout. This preserves both early second compressions. As the ordinary query is zero, the root opening binary multiplier vanishes. The nontrivial earlier first-compression constraints are the following **formal** products, including their upper coefficients.

    label    setup cells    binary multiplier
    C₀        [0,512)        32 planes of the 2048 B₀ words
    C₁        [0,256)        32 planes of the 1024 B₁ words
    H₁        [0,64)         32 planes of the 256 D₁ words

These follow directly from Stock.compression and Stock.compressed. Each formal product has at most 255 scalar outputs. On [64,512) the pair C₀,C₁ is onto except with mass below 2⁻¹⁸¹. Indeed use [64,256) to adjust C₁ and [256,512) to adjust C₀ last. The earlier formal B₀,B₁ comparisons give independent uniform reduced words. Pass to the corresponding complete bit grids at factor η^(2048+1024)<2, where η=2³²/q. For n=192 or 256 independent length-128 binary polynomials, failure to span the degree-254 homogeneous product space requires a common projective root, by the coprime-combination argument of family.md. Two seed polynomials both vanish with probability 2⁻²⁵⁶. Otherwise the first nonzero seed has at most 127 projective roots. Each remaining polynomial vanishes at a specified one with probability ≤1/2 by a nonzero binary pivot. Charge 2⁻²⁵⁶+127·2^(−(n−2)).

The D₂ products use [0,240) and [240,480), each with exactly the same multiplier of 240 unpacked radix-16 opening cells. Project onto the eleven donor rows' positions in each interval, using eight positions per row. All these cells lie in [64,512). Make the projection on the kernel of C₀,C₁ there. Before the two formal conditions the two sets of 88 slots are free. Any nonzero dual on the two D₂ products, tested on all these directions, therefore gives at least

    88·64 − 2·255 = 5122

independent equations on the common list of 88 multiplier cells. Indeed one of the products has a nonzero dual on at least one degree-64 CRT field, with perfect multiplication pairing there. Vary the appropriate interval alone before imposing the two formal conditions. Each lost scalar direction can reduce the contraction rank by at most one. The remaining D₂ multipliers can enter as arbitrary fixed translations.

For the probability estimate discard the prefix and T₂ rank indicators after using their implications. The obstruction just exhibited depends only on the two earlier binary multipliers and the L2 opening. The earlier comparisons permit fixing those multipliers before varying the independent T₁ donor blocks. Non-donor openings are fixed by their own rows, and the same L2 point is kept for all rows. It is independent of the earlier data and decisions, since L2 admission uses no such point. Apply the protected-face endpoint estimate of [early.md](../terminal/early.md) without the response split. Outside its point exception <2⁻¹⁶⁰ the full joint donor-opening likelihood against 11·128 uniform field words has chi-square divergence at most

    (1+2⁻²⁴)^(11·32)−1 < 1/1024.

Here the complete radix-16 grid on input T₁ cells gives independent logical lanes. Packing on output is an invertible linear map. The likelihood bound is uniform in other fixed cells. On independent uniform field outputs the desired obstruction costs at most

    p = 2^4096 η^(11·128) 2^(−4·5122),

by extending the 88 cells to a complete radix-16 grid, testing each nonzero dual and using scalar pivots. The conditional charge on the donor law is at most p+√p by Cauchy. After the earlier comparison density, bounded by two, and the C₀,C₁ price, the new D₂ failure is <2⁻¹⁵⁸.

Thus D₂ is onto on the permitted actual prefix directions with all previous readings and T₂ fixed. Moreover arbitrary changes in [32,64) preserving H₁ can be lifted preserving C₀,C₁ and D₂. First cancel C₀,C₁ in [64,512), then D₂ in their kernel. Apply the assumed prefix lift to preserve all other required earlier readings and T₂. The proof has not yet imposed B₂.

## The two B₂ products

Their setup intervals are [0,2400) and [2400,4800) with a common multiplier of 2400 T₂ digit cells. Work on the kernel preserving T₂, the earlier history and the first 512 cells. The second output can be corrected on [4096,4800), beyond the first output. Before imposing T₂ these cells are free by root.md and the end of all L1 setup addresses at 4096. They are in one T₂ band, so its 30 products cost at most 30 dimensions per CRT sign. The contraction rank for any nonzero functional of that B₂ output is ≥64·(704−30).

For the first output use only [512,2400), i.e. 118 whole big cells. All corrections for root readings may be made beyond ordinary cell 10240. First impose the T₁ reduced products on the 118 cells. They are linear over F_q[X]/(X²⁰⁴⁸+1), with at most 101 nonzero rows. Thus the kernel has at least 17 dimensions on **each** of its two degree-1024 factors. On either small degree-64 sign, the scalar dimension of its projection is at least 17·1024. To see this, take one large factor at a time. In a single-component subspace the second half of each big cell equals a fixed multiple ±ι of its first half, with ι²=−1. Project freely to 17 pivot cells over this factor. In each such cell the first 1024 coefficients are arbitrary, so the eight ordinary cells there give 512 independent scalar coordinates on the chosen small sign. The two large components have **disjoint** projected images by their opposite half relations, giving the claimed sum. The two large factors have degree 1024 by the order of q modulo 4096. With both small signs retained the total dimension is at least 17·2048.

Impose the upper setup product against z₁, formal D₁, four formal B₁ products and all relevant T₂ products. Only three bands of T₂ meet the window. These additional conditions cost at most

    2047+511+4·511+90·128 = 16122

scalar dimensions. Thus the contraction rank on the raw B₂ multiplier cells is at least 1286 for a single-sign functional and 18694 for both. This follows from the perfect pairing after projection to the active signs. The prefix compression readings do not meet this interval. All choices in this paragraph depend only on data available before T₂ values.

The assumed full T₂ projection allows the entire independent balanced radix-16 grid at factor η^(300·128)<2. Test the two desired surjections on their individual windows without conditioning on one another. The failure cost is at most

    2 (2·2^2048·2^(−4·1286) + 2^4096·2^(−4·18694)
       + 2^4096·2^(−4·64·674)) < 2⁻³⁰⁰⁰.

The second window correction can always follow the first. Consequently the B₂ pair is free while preserving all prefix data including D₂. The same corrections preserve arbitrary allowed [32,64) changes after the D₂ step.

## The first two L2 compression reductions

Once the four B₂,D₂ outputs are jointly free, their binary strings may be compared to independent uniform bits at cost η^512. The two reduced products use [0,64), in degree 128. On [32,64) we need only preserve the earlier formal H₁ product. Its multipliers are already fixed. Use the following argument valid for **any** such multipliers.

Put R=F_q[X]/(X¹²⁸+1). On the first sixteen cells [32,48) solve the homogeneous formal H₁ equation using polynomial entries of degree at most r=12. There are 16·13 unknowns and at most 128+12 scalar equations, so the solution space has dimension ≥68. Projection onto either CRT factor followed by taking its linear span over that factor has dimension ≥6. Otherwise at most five pivot cell positions over the factor determine each solution and those positions hold at most 5·13 scalar dimensions. Projection of degree-12 polynomials is injective.

The short solutions and their shifts by 0,…,115 all preserve H₁, since the shifted coefficients still fit in 128 positions without reduction. For a short solution consider its pair of outputs in R² under the two new reductions. Except with probability below 2⁻⁶³⁷ on the bit grid, these pairs span both output dimensions over **each** CRT factor. Indeed on a factor take six independent short solutions and row-reduce their projections at six pivot cells. This operation tests the span only. It need not preserve shortness. Given nonpivot binary cells, the six resulting output pairs are independent translations of two projected binary cells each. Each projected cell has maximum atom 2⁻¹²⁸ because two small binary arrays coinciding modulo X⁶⁴±ι coincide identically. The first nonzero pair specifies a line. Each subsequent pair lies on it at cost ≤2⁻¹²⁸, while each earlier zero pair costs ≤2⁻²⁵⁶. Sum over the position of the first nonzero, the all-zero case and both signs.

Now choose at most four of the actual short solutions whose outputs span both factors, two per factor. Allowing unrestricted multiplying polynomials would give the whole R² by CRT. Restricting them to degree ≤115 loses at most 4·12=48 scalar dimensions. The resulting span is achieved by the genuine unwrapped shifts preserving H₁. Its annihilator has at most q^48 choices. Any nonzero member must use both signs, because the allowed shifts already span each degree-64 field separately on the selected pairs.

Test this annihilator using the remaining sixteen cells [48,64), independent of the first half on the bit grid. A functional using both signs gives contraction rank 16·128 before imposing H₁, since the two new binary lists are independent and each sign occurs in at least one of the two components. Imposing H₁ costs at most 255 dimensions. The resulting failure is bounded by

    2^(48·32−(16·128−255)) = 2⁻²⁵⁷.

The total after the density charge is <2⁻²⁵⁶. This proves the two required first-reduction ranks on the true setup directions. The actual tree need not preserve H₁ separately if its suffix uses fewer readings. Imposing the stronger condition here suffices.

Run `python3 -B next_rank.py`. The arithmetic uses the endpoint estimate and full earlier grid comparisons cited above. The sum of the new failures is below 2⁻¹⁵⁷. This note does not assert the two required earlier projection claims or any subsequent rank involving T₃.
