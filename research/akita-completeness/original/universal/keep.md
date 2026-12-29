# Retaining all 36 early low products through the full T₁ grid

Use the [complete comparison](complete.md) in the original experiment. Assume the strong first test of [root.md](../rank/root.md), namely that T₀ and the root high product are jointly onto on [1408,2560). No rank, support or nonzero assumption is needed on the first 65 rows of X₁. There is no test on the L1 point. Use e=0 if the second test of root.md holds, so D₀ can be corrected in [640,1408), and e=511 otherwise.

In addition to the non-grid X₂ entries retain all 36 low T₂ products

    E = {Y(r,b) : r ∈ {12,13,16,…,22}, 0≤b<4}.

On reaching X₂, the joint law of the 45 raw T₁ products 65,…,109 and the retained data is within total variation 2⁻¹⁶⁵ for e=0, or 2⁻¹⁵⁴ for e=511, of the original retained marginal times 45 independent uniform field products. This is a joint subprobability statement. It also gives domination on a submeasure losing at most that mass. The retained data include the proposal tables and points, the first four setup slots, all root readings including the actual quotient and both compression layers, X₁, the selected L1 mask, response and opening, all of F=T₁[0:65], E, the actual A₁, all D₁ and B₁ readings and the compression outputs. Thus every X₂ position outside the specified raw segment can be kept. The entire first 32 big setup slots are not part of the conclusion. The 45 products extend to the independent digit grid at cost less than 1.01. In particular this includes rows 24 through 28 simultaneously. No L2 selection indicator is retained. See [keep.py](keep.py).

## The affine tree

Use [response.md](response.md) for the B₀ substitution with exterior support [640,1408). On the true good leaves this permits arbitrary changes of the first 640 slots respecting D₀, with corrections outside these slots. At e=0 first correct D₀ externally as well. In failure estimates the strong test permits transferring the root upper setup product to the actual quotient, which is uniform on its 2047 nontrivial positions independently of T₀ and the setup through 1407. Thus the whole root suffix can be held fixed during the T₀ count after the B₀ substitution, as in [donor.md](../rank/donor.md).

On the actual leaf observe the first four setup slots, T₀ and the other root readings including the full first Y compression product. The first H product uses 256·32 words, hence only four big slots, and the second layer only two. This fixes X₁, and with the proposal tables the actual L1 choice. Now observe F, E, both early B₁ formal products and formal D₁. Call these data Ω, including the points and tables. Every multiplier in E is known at this time, since the opening rows 12,13 use fixed X₁ rows and rows 16 through 22 use only F. All 36 maps can be imposed with at most 36·128 equations, regardless of redundancies.

Let T denote the remaining 45 products. Use a candidate b of 1022 field words for the two late B₁ formal readings. Compute the first L1 Y compression bits from the actual two early readings and this candidate. Observe their whole formal product J_b, a linear reading at fixed Ω,b. As above D₁ and the first four slots determine the H compression, and the second layer is determined given J_b. On the actual b test

1. T and A₁ are jointly onto on the Ω directions holding J_b.
2. Both late formal B₁ readings are jointly onto on those directions further holding T and A₁.

The tests require the actual linear maps and not any new setup. For a test in [0,1] insert both rank indicators and sum over candidates with their equality indicators. At fixed candidate condition first on Ω,J_b,T,A₁. The second test replaces the equality on b by q⁻¹⁰²². Drop the second indicator. Now condition on Ω,J_b alone. The first test permits independent field replacement of T and A₁. Drop its indicator. As in [group29.md](group29.md), this never requires J_b or E to be onto. In the resulting comparison law draw Ω and the setup on its original leaf, take b uniformly, compute J_b on that same setup, and take independent uniforms for T and A₁. This is a product law in T. The retained variables can have arbitrary correlations with one another.

The comparison dominates the original law restricted to the common good indicators. Its total mass equals the original reached mass. If the total price of the tests and preceding exclusions is δ, the two laws therefore differ in total variation by at most δ. Projecting to the retained data changes their marginal by at most δ, so comparison with the **actual** retained marginal times independent T costs at most 2δ. Equivalently take the pointwise minimum with that last law and lift the thinning back to the reached paths. This gives the submeasure assertion for arbitrary nonnegative tests. No union over b or conditional uniformity given a passing test is used.

## Pricing the two tests

Use complete.md for the failure estimates only. Its comparison retains the first 32 slots, all F and the two early B₁ readings. It supplies in particular independent late B₁ readings and T after paying the earlier exception below 2⁻¹⁸². For the first test one needs only the substituted b, not T or A₁, and may then drop irrelevant readings. The first 32 slots, F and early B₁ values are computed from the initial setup prefix, marginally independent of T₀ on the root substitution. The transferred actual root quotient is also independent. The D₁ direction multiplier uses X₁, and its varying positions are avoided just as in complete.md. Thus the coefficients of both first Y compression maps, the latter evaluated at the actual candidate, are held independently of the varied T₀ digits. For the second test the direction maps may depend on X₁ and the selected proposal, but use no digits of T being tested. This is precisely the order in which the two earlier comparisons are needed.

On the actual directions [4,256), besides F and the previously imposed reduced big products, charge

    d = e + 3·511 + 36·128 + 2·255 = e + 6651.

These are D₀ when needed, both early B₁ maps, D₁, E and both first Y compression maps. For product 109 take [4,126), and for the other non-anchor additions use the windows of suffix.py, adding 65 before 109 as usual. The 36 extra maps are unaffected by the variation because their coefficients use fixed opening rows and F only. The ordinary one-sign and two-sign tests save over 6000 bits before constants.

For anchor 66 and A₁ take [4,254) except 132,133 and 218,219. The actual first quotient is independent, so slots 129 through 140 require no other exclusions. This gives 246 slots with p≤109 preceding ring equations. For rank r of the Hankel dual use

    R = 137r − floor(dr/128)                               for r<64,
    R = 137r − floor((1533+e)r/256) − 36·128 − 510         for 64≤r<128,
    R = 137r − d                                           otherwise.

The first line is the whole-slot shortening of complete.md at width 128 with sixteen chunks. The degree-256 formal maps can be written as full formal sums on width-128 chunks with fixed shifted multipliers. The second line uses width 256 before imposing the smaller equations directly. The last uses the two-sign estimate. The same pivot positions in every slot meet at most 23r tops. Thus max(2R,⌊(8R−46r)/3⌋) pays against 32(2r−1) bits for the projective count. Include the factor four, grid density two and 4096 prospective masks. This prices the anchor even for the actual first success.

For the final two B₁ maps use [80,216), preserving all 110 reduced products and the full formal product with Z₁, adding 4095 scalar equations. Use the larger individual rank r of the two duals. Replace 137 by 8·26 in the preceding formulas, adding 4095 to d and to 1533+e. The first line here uses the paired width-128 rotations of [row29.md](row29.md), the second ordinary width-256 chunk shortening, and the last the direct estimate. The independent T digits on the earlier comparison pay four bits per pivot against 16q^(4r). No T digit changes the multipliers of E. The total of these final tests is below 2⁻³⁴⁰.

The checker sums the three costs together with a conservative 2⁻⁹⁸⁰ allowance for the root and non-anchor additions. The resulting δ is below 2⁻¹⁶⁶ for e=0 and 2⁻¹⁵⁵ otherwise, before conversion to the actual marginal above.

## Without independent root quotient

Under just the original [weak lift](suffix.md), use e=511. The same retained-law claim holds at total variation below 2⁻¹⁴⁵. Only the price of test 1 changes. Do not use an independent actual root quotient anywhere. The non-anchor windows above already avoid [129,141) and the D₁ addresses of row 109. All E multipliers are still fixed independently of the varied T₀ digits on the earlier B₀ comparison. For test 2 its kernel may use the actual quotient since it varies only fresh T₁ letters.

For the anchor use [4,256) excluding [129,141) and 218,219. The latter avoid the opening of row 109. The D₁ positions 132 through 135 are already excluded. Vary the entire T₀ word groups meeting the chosen slots of row 66. A group can now cross into row 67, but only at columns 0,1, outside the chosen directions. Its contribution to the Z₁ product there is therefore absent as well. Both affected openings are avoided. No other preceding map inspects these varied digits. This gives 238 positions with at most 22 top hits per repeated pivot. Use 129 in place of 137 in the anchor bounds, and 44 in place of 46 in the pivot count. The smallest surplus is 150 bits.

Use the [single-proposal comparison](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) for this rank failure only, at factor below 1.01. To see the order, first use complete.md to replace b on its good paths, keeping X₁ and the selected proposal. Discard the earlier success indicators after that replacement, keeping the true L1 selection. The substituted b is independent and this rank test now uses the L1 proposal table only through the returned proposal. At each X₁ apply the single-proposal price to the failure, and then drop the passing indicator. This step does not reweight the main retained marginal or candidate sum. On the unselected proposal the rank bound is uniform. The total price δ is below 2⁻¹⁴⁶ as checked in keep.py. Doubling as above proves the stated claim.

The unchanged directions also allow Ω to contain all setup slots [256,640), since the rank tests act below 256 with corrections at or beyond 640. In particular one can retain the 138 high products at rows 0,…,22 on bands 4,…,9. Their multipliers are determined by X₁, the L1 choices and openings and F. This keeps all 90 products of [grouped.md](grouped.md) through the donor substitution, without asserting their conditional uniformity given the other observations.
