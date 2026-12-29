# The twelve opening estimate without any prefix lift beyond T

Fix the request and returned root proposal and assume only that T is onto on big slots [640,2560). The [twelve opening estimate](../terminal/open12.md) holds at its original price. Combined with [fixedpair](fixedpair.md) and [affinepair](affinepair.md), this removes the prefix lift through the native upper and opening products from the **entire first line** of [pairedshape](../terminal/pairedshape.md). Its remaining conditions include p₃≥1/40, the actual T₃ comparison with C₃≤0 and both matrix tests, with their measurability requirements. This result does not bound the probability that these tests fail or treat inputs outside the T hypothesis.

Use the actual [fold](../StockFold.lean) and [proposal process](../Challenge.lean). Run [cut12.py](cut12.py) with the arithmetic checks of fixedpair, affinepair, [rank12](../terminal/rank12.md) and open12. The proof replaces the uses of [keep9](../terminal/keep9.md) and [tenz](../terminal/tenz.md) in rank12. The complete earlier donor with its listed observations can fail by [lowcarry](lowcarry.md). We use only 377 corners to test the identities and never require the other 135 corners to stay fixed.

## A partial donor retaining row 9

Use the observations of keep9. Preserve the first 16 big slots, T, formal D₀,B₀, the first upper A₀, F and the first 255-word formal Y compression at the root. Thus X₁ is known. Preserve precisely the 64 degree-128 products T₂[162:226] giving X₃ row 9, with multipliers known from F. Preserve formal D₁ and both early formal B₁ slices. The following additional readings can be made jointly uniform, outside joint mass below 2⁻²⁰⁰ before any L2 proposal.

* All 45 T₁ products 65 through 109.
* A₁ words [128,1920).
* Both **reduced** late B₁ slices.

Here and below joint prices are on the original reached measure. For the uniform substitutions the proposal is prospective and the L1 passing indicator can be dropped on a nonnegative upper bound. No uniformity is claimed after stopping. The 16 slots suffice for all the L1 compressions given the readings, as in keep9.

For the high B₀ correction of [nofar](nofar.md) retain all 38 high products in row 9. Since their multipliers depend only on F, all 384 big positions are available. At largest Hankel rank r the same rank bound is

    8·384r−2558−38r                  if r<64,
    8·384r−2558−38·128              otherwise.

This uses only T independent of the first 256 slots in the failure count, including the possibly dependent D₀,A₀ as fixed direction maps. The two bits per pivot less the count (4q^(2r))⁸ leave ≥424 bits, giving cost below 2⁻⁴⁰⁰. This permits correction of any final B₀ discrepancy while keeping the chosen high products and the first 256 slots. In low directions use a fixed T section beyond slot 639, impose the pulled-back D₀,A₀ equations and then apply that correction. The total scalar charge in addition to the big reduced equations is

    d=2558+3·511+255+26·128=7674,

including D₁, the two early slices, the first Y compression and the 26 low products.

Test T₁ rows in the order 65,109,67,…,108 on their [suffix](suffix.md) windows with [151,153) and [184,195) removed as in [plainhigh](plainhigh.md). For counting failures use the earlier B₀ substitution at fixed first 256 slots and T, at loss below 2⁻¹²⁹⁰. On the selected positions the non-target coefficients need neither D₀ nor A₀ and stay fixed when varying the indicated internal T groups. The additional row-9 coefficients are fixed by F and the formal Y compression uses the substituted B₀. Thus each pure sign still has ≥26·1024−d pivots before the dual count, giving over 5000 bits net per test.

For row 66 add [16,32) to its window after the same removals. The 211 remaining positions use internal groups and at most 109 earlier reduced equations. Apply the simultaneous A₁ test of suffix. Its Hankel dual h has the sequence −hᵢ−h₂₀₄₈₊ᵢ zero at the first 128 and last 127 indices of [0,2047). No nonzero dual can have rank r≤127. Indeed with endpoints a,b trimmed as in suffix the remaining recurrence has order r−a−b. The initial zero run still covers that order after trimming. Thus the middle recurrence vanishes by the same coprimality with X²⁰⁴⁸+1, and both possible endpoint remnants vanish by the two zero runs. For r≥128 charge all d directly. The surplus

    2((211−109)r−d)−64r > 2500

covers the rank count apart from the factor four, before grid and proposal factors.

On the resulting earlier comparison, use [80,216) to test the two late reductions together as in suffix. Keep also the entire formal product with the L1 response in this direction test. All coefficients of these constraints are known before the 45 readings. The late slices on those positions involve disjoint fresh digits of those readings. The surplus for any nonzero reduced dual is at least

    4(8·26·128−d−4095)−32·512 > 42000.

The earlier price follows even allowing 4096 proposals, the rank sums and the field grid factors. As usual impose each good test before the corresponding substitution and then drop it on the positive integral. Recover the actual B₁ compression bits from the retained reductions. By the layout in suffix all X₂ cells outside the 45 products are therefore held except for the following possible paired columns k modulo 512.

* The missing ends of A₁ affect 224≤k<352 with k mod 16 equal to 0 or 15.
* The missing upper parts of B₁ affect 384≤k<416.

No comparison is made for the values of those cells.

## Incidences on the retained corners

Consider the remaining case of rank12, a fixed character on rows 0 through 5 and possibly row 9, seeing some row r<6. Use the fresh L2 domination and grid of tenz, with total factor 2.02. Freeze everything on that comparison except donor cells in X₂ row 24. Only use corners j with

    floor((512t+j)/3) mod 512

outside the two missing sets for every t=0,…,5. Write J for these 377 corners. All their translations are fixed, including the row-9 term. At a low j, meaning 512r+j divisible by 3, the fresh donor for this response column affects only j,j+1,j+2 when j≤509. At j its contribution to the field value has atom at most l=8⁻⁴ by the parity calculation of [finish3](../terminal/finish3.md) and prime rank four. Different lows use independent donor cells. As in tenz use the extended response digits on failed proposals. All estimates below fix other donor cells first, separately for each incidence.

Use x,y,z on bits 4,5,6 with values 16,32,64. For w in {8,64,128,256} take cubes on bit values 16,32,w lying wholly in J. Use just origins s with these bits clear and s mod h<h−2, h=min(16,w). Process them in increasing order of s mod h. Every varying triple stays within its h-block, so new lows in a cube leave all earlier cubes unchanged, including other cubes at the same residue. In a cube there are two or three lows. They occupy distinct xy corners and touch both sides of w.

For w=64 there are 33 cubes. For each derivative in x,y,z the associated two-by-two matrix of differences on the other two bits has two opposite entries containing distinct lows, as checked by enumeration. Each difference is between the two values across the derivative bit. At fixed other letters the determinant has a nonzero mixed coefficient on these two independent low values. Its vanishing costs at most 2l. Thus the three identically singular alternatives together have cost ≤3(2l)³³. This determinant calculation is equivalent to the coefficient test by the invertible change from the two-bit values to coefficients.

For a common irreducible factor of A,D,E as in [tenmerge](../terminal/tenmerge.md) let S be its nonempty variable set, disjoint from x,y. At each assignment of the other bits, take the four xy values modulo their common constant, giving a vector in a three-dimensional K space. This vector is the product of the factor on S and a vector independent of S by individual degrees. If S contains a bit of value w≥8, the two vectors on its two sides must therefore be collinear in every such cube. The four coordinate directions in this quotient have any three independent.

With two lows the collinearity price is at most 2l by a nonzero mixed minor. With three lows write the two vectors as U and V, with one and two fresh coordinates respectively. The projection of U modulo the two varying directions of V vanishes with probability at most l. Otherwise V if collinear is uniquely specified by U and its own fixed projection, costing at most l². Thus if m of the n cubes have two lows the combined bound is (2l)^m(l+l²)^(n−m). Sum over the four choices of w, without any union over factors.

For S contained in bits 0 through 2 let m be its bit mask. Take the least assignment a on S where the factor is nonzero. Such an assignment exists by multilinearity. Use lows j in J with j mod 16<14 and b=j&m different from a. Require a second corner j xor k in J for some k in {16,32,48}. For b>a require both corresponding corners with bits in S replaced by a to be in J too. Choose just one such low per xy square and vary only these lows, ordered by j mod 16. The difference to the second corner has conditional atom at most l. For b<a it must be zero. For b>a it must be the corresponding earlier difference times a single ratio depending only on b. That earlier difference is fixed before the current draw since it has smaller residue. The first nonzero reference for each b can be used to determine the ratio at no probability gain. Every other step costs at most l, including when the reference is zero. This adaptive multiplication is valid since whether the reference vanishes is known before that step. Equivalently divide the survival indicator by l at each priced step to obtain a supermartingale. The checker finds at least 30 priced steps for every m,a after allowing one free determination per other assignment. Sum over m,a.

On each single Boolean face of bits 3 through 8 there are at least 45 lows in J at j≤509. Constancy on any given face thus costs at most l⁴⁴, also sufficient for global constancy. Apply the triple estimate in rank12 using the same Weil inequality, first restricting bits 3,7,8 and then removing the six faces of bits 4,5,6 by the correction of tenz. The three nonzero determinants cover the quadratic alternative when the cubic coefficient vanishes identically. The common factor test above suffices even without removing Boolean factors. Including the six face tests and density, the bad-algebra cost is below 2⁻²¹⁹. The constant and individual face costs are each below 2⁻³⁵⁰. These fit all the rank12 allowances.

## Other characters and use of the bound

For characters on row 9 alone one can forget X₂ altogether. If an active row among 16 through 21 occurs, take its bands 4,5,6 on the original marginal at fixed F, dropping all later restrictions. Each is fresh directly by independence of setup beyond the first 256 slots and the unit test of [grouped](grouped.md). If only row 22 is active use grouped as in rank12. Use the same dummy convention when none is active. For the other characters apply plainhigh and the first exterior and binary comparisons of fixedpair, including the constant-integrand comparison for row 11. The same rank12 prices therefore apply, replacing the 2⁻¹⁴¹ reservation for keep9 by the smaller price above. All weighted exclusions and opening calculations are then unchanged. In particular no O₃ event is conditioned upon when replacing the donor.
