# Releasing the two low pairs of row 29 together with their entire low group

Use row29.md, complete.md, outer.md and the seven-group geometry checked by [together.py](together.py). The even tiles in each group are

    0     0 56 62
    1     2 8 10 54
    2     12 18 20 26 34
    3     16 22 24 28 30
    4     4 6 32 38 40
    5     36 42 44 48 50
    6     14 46 52 58 60

Include each listed tile plus its successor. This keeps every tile intact. Use the common weak root lift of row29.md and a fixed prospective L1 proposal, with the same averaging over the L1 point. In group k=0 or 1 let B={2k,2k+1}. Compare the two T₂ readings of row 29 on B with independent uniforms, retaining **all** the other T₂ outputs in this group on bands below four. The combined error of these two comparisons is <2⁻¹⁷⁵. They are separate comparisons. In particular one may first discard high-band indicators after the high-band replacement, then release these two products, then remove the comparison indicators and apply a separate low-group estimate for the other rows. Use the selection bound only once for the whole comparison. Nothing in this lemma asserts uniformity while retaining the high bands.

See [the integer checks](group29.py). In the notation of row29.md, the other low rows are respectively

    k=0    {3,9,16,28},      10 outputs,
    k=1    {4,10,15,17,28},  12 outputs.

The entire list of late raw products involved in them is t=100,…,108 in either case. Use T₁[109] alone for the final hash.

## Readings and elimination

Let Ω consist of the root readings (including the two root compression layers as actual formal products), just the first **two** big setup slots, F, both early B₁ and formal D₁ as in row29.md, and T₁[100:109] (ending with 108). Use the actual affine tree, in particular reading the first compression before the second. All multipliers of the other low outputs are now determined, so write these outputs as a fixed linear map P(U) on this leaf.

Take H to be the last 512 words of T₁[109], whose packed digits occupy big slots 10 and 11 of row 29, and take W to be its first 1536 words. Reserve the four corresponding big setup slots, R₀, at offsets 10 and 11 of the two bands B. As before use a candidate C=(a,b,w) for A₁, both late formal B₁ slices, and W. Their sizes are 2047,1022,1536. At fixed candidate, observe the two first formal compression products of L1 with the corresponding **candidate** bit multipliers. Denote this linear observation by J_C. Its outputs and the fixed first two big setup slots determine the next compression layer, since 128·32=2·2048. The rest of row 29 is now fixed, including T₁[108] and consistency, so form Φ_C(U), the complementary products on B alone. Its coefficients depend on Ω,C and the observed J_C.

Test on the actual candidate that

1. T₁[109] and A₁ are jointly onto on the Ω directions holding R₀, P, J_C and Φ_C;
2. both late formal B₁ slices are jointly onto on the same directions further holding all T₁ products and A₁.

Insert both good indicators and expand over candidates with their equality indicators, exactly as in row29.md. At fixed C condition first on Ω, T₁, A₁, R₀, P, J_C, Φ_C. This is an affine tree for the fixed candidate. The second test permits replacing the equality indicator for b by q⁻¹⁰²². Discard this test. Then condition just on Ω,R₀,P,J_C,Φ_C. The first test permits replacing a,w equality by q^(−2047−1536) and H by an independent uniform vector. The first test requires only coefficients already fixed at this stage. Discard it. For each candidate the remaining test has P unchanged and the pair for row 29 equal to the R₀ hash of the independent H plus the known Φ_C. The other observations can all depend on the same original U. This argument does not require J_C or Φ_C to be onto. Their values are not additional independent candidates.

For any fixed U and candidate, the discrepancy for a bounded [0,1] test is at most the variation distance of the R₀ hash of those 512 words from the uniform 256-word pair. On the original U marginal the expected chi-square is at most q^(256−512) by the same unit and collision proof as row29.md. Thus the cost on averaging is <2⁻⁴⁰⁰⁰. The candidate weights sum to one, and the retained P has its original marginal after discarding the good indicators.

## Rank pricing

Use exactly the earlier substitutions of row29.md for failure estimates. In particular D₁, A₁, the two late B₁ values and all T₁[65:110] can be taken independent uniforms while retaining the earlier marginal specified there. This is sufficient for the direction tests below. Holding the earlier 32 slots in that *probability estimate* supplies the values of the root and candidate compression outputs needed in the direction coefficients. In the actual affine tree freeze just the first two slots plus the formal compression observations. Each of the four first formal compression products across the two levels costs at most 255 scalar equations, all at width 128. The second layers use only the first two fixed slots given these readings. On the big directions of [2,256) all other scalar costs combined are bounded, including those four products, by

    d = 2044+4·255+128(number of P outputs+2) = 4600 or 4856.

Here 2044 accounts for D₀,D₁ and the two early B₁ maps. The two additional outputs are Φ_C. The earlier exterior correction of row29.md preserves all four low bands.

### Product 109

Test T₁[109] first on slots [2,126), excluding offsets 10,…,13 in B. This leaves at least 116 slots. The exclusions hold R₀ and avoid consistency at 12,13. Impose 74 reduced big equations for F and the nine products in Ω. All variable width-256 raw groups meeting these slots are internal, and all other coefficients on these directions are fixed when varying them at the earlier comparison. Indeed only bands 0 and 1 occur. Their response multipliers refer to columns ≥128, so the varying raw row in its first half cannot affect them. The suffix of row 109 outside that first half can depend on the actual root high quotient only at slots [129,141), which are absent among these response column indices. Row 15 does not occur in these bands. D₁ avoids the opening of 109. Other raw products have their substituted values. The other complementary coefficients, including W and the compression pieces, are fixed by the earlier substitutions. The usual one- or two-sign dual test thus has rank at least (116−74)1024s−d for s=1,2. Two bits per pivot pays for q^(1024s) possible duals with >30000 bits left.

### A₁ after product 109

Add its reduced equation, giving 75 big equations. Use six rows simultaneously for the A₁ dual:

    k=0    t=66,67,68,69,96,97
    k=1    t=66,67,68,69,70,77.

Construct C₀ of big directions as in geometry in group29.py. Start with [2,254), removing [129,141), [218,220), each donor's two D₁ slots 2t,2t+1, and offsets 10,…,13 in B. For each donor remove every slot whose raw width-256 group meets a slot of that donor used by any of the other low response rows. The latter slots for row r are floor((64r+j)/3) for 0≤j<64. This gives 182 positions in either case. Use precisely the independent raw groups meeting these positions in each donor. The checker verifies they are internal. Row 15 in k=1 is safe because the donors precede all its opening rows, and both slots 26,27 in each of its bands 2,3 are omitted (154,155 and 218,219), avoiding the potentially varying root quotient in the opening of row 109. All response columns in the other low rows avoid [129,141) as well. These exclusions plus the earlier comparisons fix all direction constraints while varying these raw groups. They also fix the contributions of the remaining rows to the A₁ dual on these directions. No candidate union is needed.

Fix a nonzero scalar dual ν of the entire A₁ quotient. For each donor let m be its expanded proposal polynomial. In the notation of suffix.md the dual on the donor's product is **zero**, since this T₁ value was never required on the leaf. The Hankel sequence h is determined by

    θ·red(mT)=ν·upper(mT)    for all T,
    h·L=θ·red(L)−ν·upper(L)  for a formal product L.

The first equation has unique θ because m is a unit. Thus h is nonzero, depends injectively and linearly on ν, and its Hankel matrix annihilates m. This is the transposition of the actual two terms in A₁. For a donor the tested raw digits enter through multiplication by m, which is invertible.

If any donor Hankel rank is r≥2, use just that donor, fixing the others. By the width-128 whole-slot estimate of complete.md for r<64 and by the ring-section estimate otherwise, the rank on its raw digits is at least

    R(r) = 107r − floor(dr/128)   for r<64,
    R(r) = 107r − d               otherwise.

As in complete.md at most 18r of the selected pivots need top digits. The checker uses the exact top count and gives a total <2⁻²³⁵ over six donors and all such projective duals.

If all six ranks are one, the projective choice of h for the first donor is evaluation at a point of the projective line. Since h annihilates m in the pairing, this is a root of m as a homogeneous degree-2047 form. Including infinity there are at most 2047 choices, hence at most that many projective ν by injectivity. Each donor has rank ≥R(1)≥70 on the tested equations. The six raw input groups are independent on the full grid. Apply the even-power Fourier and Hölder argument of outer.md with six groups. It does not require their images to coincide. In detail Fourier inversion on the common output space and Hölder reduce to the six averages of the sixth powers of the moduli of the characteristic functions. Each is the chance that three independent copies sum to the same vector as another three. Project away the top-digit columns, then pay for independent low pivots in the quotient. Conditional on all lows, pay for the top pivots in their own span. The four-letter atoms give the bound

    c₆ = [x⁹](1+x+x²+x³)⁶ / 4⁶ = 145/1024

per pivot, also valid for the eight-letter lows by convolution. Upper shifts of the top atoms are then fixed. The total is ≤2·2047·c₆⁷⁰ <2⁻¹⁸⁵ including the grid density. This finishes the first test.

### Late B₁

Impose all 110 big products plus the full formal product with the response in place of the A₁ constraint, so the extra scalar count is at most d+4095. Use one of the following windows, always removing R₀:

* For slice starting at 55, use [80,216).
* For slice starting at 82, use [2,144).

These contain at least 132 positions after the removal. In the chosen slice all multipliers there come from products 65,…,99. The other slice uses a disjoint range of raw products. The tested fresh values appear in neither P nor Φ_C. In particular row 28 uses products starting at 100 and the opening part of row 15 precedes the T₁ values. Use the earlier independent substitutions to fix the other coefficients. For a nonzero dual pair choose the slice with larger Hankel rank r. As in row29.md the rank on these digits is at least

    8(n−110)r − floor((d+4095)r/128)    for r<64,
    8(n−110)r − d−4095                  otherwise.

Here n is the surviving window size. The first bound uses the two 128-word rotations as in that proof. The second only discards the scalar constraints. With 16q^(4r) possible pairs, four bits per pivot give cost <2⁻²²⁸ per window including density. The earlier substitutions, two tests and the final hash therefore fit the joint allowance in group29.py.
