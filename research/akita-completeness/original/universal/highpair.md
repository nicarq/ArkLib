# Removing the high response plane from the 145-image test

For any fixed request of [Challenge](../Challenge.lean), one sufficient remaining hypothesis for the third field is

    Pr_fresh[three successes and B₁₄₅ > 39/40] ≤ .967·2⁻¹³⁶.

Use the fresh law of [outputlaw](outputlaw.md). This version of the hypothesis needs only the low and middle response planes, positions, 155 residual image values and quantities from the pre-draw X₂. In particular no high response plane value, translated norm test, opening value, rank hypothesis or joint comparison with T₂ is needed. The success event itself still uses the true Stock range test. No assertion is made that the X₂ quantities or other residual terms are small for all inputs.

## The original sparse masks

Fix everything up to but excluding the L2 mask draw. By [Stock.masks and laterMask](../StockSampler.lean), each of the 30 rows has its support uniform on the first 2⁹⁸ colex 31-subsets of [0,128), with independent uniform signs on the support. Rows are independent. Indeed the decoder selects the maximum j with binom(j,k) at most the remaining rank, following the complete block of all k-subsets of [0,j). It recurses on the remaining k−1 entries with rank less than binom(j,k−1), by Pascal. Thus even though the recursive ambient size is unchanged the next index is strictly smaller.

For any d specified positions the probability of including all of them is at most (.246)ᵈ. Replacing one specified position by a smaller unspecified position cannot lower the count. On sets containing both, keep both. On sets missing the smaller, swap, an injection into the initial segment. It therefore suffices to check [0,d). Partition the rank interval into complete blocks by that same recursion. At a block of k-subsets of [0,j) with previous larger positions fixed, the count is binom(j−d,k−d) for d≤k and zero otherwise, since position j is absent. [highpair.py](highpair.py) checks this for every d≤31, and larger d are impossible.

For any real vector u, the sign average at a fixed support is the product of cosh(uᵢ) there. Expanding in cosh(uᵢ)−1 and applying inclusion bounds termwise bounds this expectation by

    ∏ᵢ (1+.246(cosh(uᵢ)−1)) ≤ exp(.27 ‖u‖²/2).

In the scalar difference of the right and left factors, the first three nonconstant terms are x²(a+b x²+c x⁴), with a,c positive and b²<4ac. For higher orders the ratio of the two respective coefficients is multiplied at each step n→n+1 by .27(2n+1)>1 for n≥3. The checker verifies the starting inequalities. The same proxy v=.27 holds for the whole vector ξ of 30 concatenated masks.

## One pair at a time

For p<512 take the two physical X₂ cells p and p+512 in each row, padding the last row with zeros as in Stock. Write xᵣₛ for these integer polynomials, r<30, s<2. By [Stock.response](../StockSource.lean) the two response cells are the sum over r of the negacyclic products of xᵣₛ with mask r, since degree and carrier are both 128. Let R map ξ to these 256 entries multiplied by √wᵢ with wᵢ=1 if 4 divides i and 2 otherwise. Put

    T = 224 Σᵣₛ ‖xᵣₛ‖²,
    L ≥ 2 max_{ζ¹²⁸=−1} Σᵣₛ |xᵣₛ(ζ)|².

Then tr(RRᵀ)=T since each convolution row is a signed permutation and Σwᵢ=224 in one cell. The unitary negacyclic Fourier transform diagonalizes each multiplication with eigenvalues xᵣₛ(ζ). At each frequency bound the squared norm of the two-by-thirty matrix by its squared Frobenius norm. Weighting costs at most two, so RRᵀ has eigenvalues at most L.

If T=0 take H=0. Otherwise take a standard normal vector g of length 256 independent of ξ and s=3/4. Integrate exp(√(s/(vL)) ⟨g,Rξ⟩) first in g to get the moment of exp(s‖Rξ‖²/(2vL)). Integrating first in ξ with the bound above gives at most

    det(I−sRRᵀ/L)^(−1/2) ≤ exp((ln 4)T/(2L)),

using the chord upper bound on −ln(1−sx) for 0≤x≤1. Thus, except at probability at most 2⁻¹⁶⁰,

    ‖Rξ‖² ≤ Q = floor(27·2·694·(T+160L)/(75·1000)).

Here ln 2<.694 and the squared norm is integral. The argument is conditional only on X₂ and its past. The bound applies before testing any response. A union over all pairs costs 512·2⁻¹⁶⁰.

For an admitted coordinate x, the high digit is h(x)=floor((x+136)/256), by [Stock.digit](../StockSource.lean) and the interval [−2184,1911]. For each j=1,…,7 let aⱼ=(256j−136)² and bⱼ=(2j+1)/(aⱼ₊₁−aⱼ). The checker verifies throughout that interval that h(x)²≤j²+bⱼ(x²−aⱼ). The packed squared norm of a cell is the sum of digit squares weighted by wᵢ, by expanding paired sums and differences in Stock.pack. Therefore a ceiling on the two packed high planes is

    Hₚ = min(28672, minⱼ floor(448j²+bⱼ(Q−448aⱼ))).

Rounding the correction toward zero instead is also sufficient. The cap is 448·8².

## Test and accounting

Use [tier174](tier174.md) with the first 13 groups only, hence 126 fixed primaries and fee 154 Σ_{g<13} 1/t_g. Retain the 19 valid secondary positions of [sorttile](sorttile.md) and no others. Use the same opening rules as tier174. In the column (3p+2) mod 512 substitute Hₚ for the entire high pair, keeping the other two response contributions in their own true positions by [columns](../columns.md). Apply the same tile recursion and normalization to obtain B₁₄₅. The optional diagnostic maximizes over all permitted late selections by restoring the most expensive of four on each of rows 24–28. This maximum can read more than 155 image values.

For the covered event use the exact openings, late images and true high plane energies. The first 13 group penalties are a subset of the same pointwise inequalities, with Hölder normalized on just these 13 groups. Their sum exceeds the new fee at cost ≤3.003·2⁻¹⁵⁴ under the same cutoffs. Even adding this to the covered union in tier174 keeps the mass below 2⁻¹⁴³. All replacements use the monotone bound before applying tile majorization. The high-pair exclusion is charged on the fresh law, without conditioning on any image comparison. The total fresh extra price of tier174 plus this exclusion is below .004·2⁻¹³⁶. Consequently the same [third_of_draw](../DrawLaw.lean) implication holds, even allowing the minimum with T₁₇₄. Only the B₁₄₅-only version dispenses with reading any actual high-plane values.

## Integer replay

[highpair.cpp](highpair.cpp) uses the [certified table](../RootTable.lean), Stock.cosTable_error, rounded to units 2⁻¹⁴. The error is less than one such unit. Each coefficient in the L2 input has absolute value at most 16, checked on replay, so adding 2048 to each absolute scaled real or imaginary projection suffices. Summing their squares, multiplying by two and rounding up after division by 2²⁸ supplies L. Conjugate roots give the same true bound. The mathematical test also allows any larger certified L. Run from this directory with the prerequisites of tier174.

    c++ -std=c++20 -O3 -ftrapv highpair.cpp -o /tmp/highpair
    c++ -std=c++20 -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B highpair.py ../Roots.lean /tmp/highpair /tmp/open8 /path/to/runs ...

The 142 records all pass even at the worst placement with maximum below .831730. The largest mean high-pair ceiling is below 2379. These saved-data checks do not prove the fresh-law hypothesis.
