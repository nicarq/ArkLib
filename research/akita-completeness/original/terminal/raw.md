# Fresh L1 openings on the pre-L2 comparison

Use the fixed family of [variant.md](../rank/variant.md), in particular the zero ordinary query, and its simultaneous comparison for all T₁ values, D₁, B₁ and the actual aQuotient₁. The claim below applies on the auxiliary product law after those rank arguments. Retain their original additive failures and density costs. The single fresh L1 proposal replaces first passing at factor at most 1.000000002 by [the carry estimate](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). For the bound below discard all the earlier point, rank and selection indicators **after** using their consequences. This allows the actual twelve L1 opening coordinates in K to be integrated independently of root readings and proposal tables. Write q=2³²−99, Q=q⁴, η=2³²/q.

For a fixed j in [0,512), put

    C = { floor((512k+j)/48) : 0≤k<24 }.

Keep the complete S₁ cells in these columns, hence the corresponding Z₁ output cells at any fixed L1 masks. Retain the prefix used for the S₂ binary compressions, the L1 point, all earlier masks and all S₁ rows 0,…,64. Keep the independent comparison readings at L1, in particular the actual aQuotient₁ rather than a separately observed high setup product. The remaining S₁ cells need not be preserved.

Extend T₀ to the centered 32-bit grid as in [donor.md](../rank/donor.md). Also extend the nontrivial words of the actual aQuotient₀ and upper B₀ to the centered grid, at additional density η^(2047+8·255). This is legitimate because on that comparison the formal B₀ is independently uniform on the eight sets of 511 coefficients. Its reductions and upper coefficients other than the final forced zeros are jointly uniform by an invertible change of coordinates. The actual aQuotient₀ has independent uniform first 2047 words, by the same translation as in donor.md. The root compressed data depend on the reductions and the setup prefix, not separately on these upper coefficients.

On this grid, for every function of the retained variables and O₁ with values in [0,1], its expectation is at most

    1.01 times the independent-opening comparison expectation + 2⁻¹⁷⁸.

Here O₁ denotes the field output of Stock.openingEarly before digit decomposition. In the comparison use its original values at rows 0,…,64, and independent uniform field words at rows 65,…,109 with one exception. If the highest j-axis of the L1 point (Stock point coordinate 18) is zero, use the zero vector instead for row 65. This is its actual value because that axis selects only the fixed zero half. All independent words are fresh given the retained variables. In particular the consistency correction in the S₂ suffix must be recomputed from these same openings and masks. One can use the estimate separately for each of 512 j and union the resulting errors. It does not assert joint independence relative to the union of the retained column sets.

## Independent low digits

In [StockSource.lean](../StockSource.lean) each opening coefficient i∈[0,128) at one S₁ row u is the K sum of its inputs at offsets 2048c+16i+h with 0≤h<16, weighted by the respective multilinear weights on c,h. Here a K element represents all four field components. At a single contributing position a uniform digit −4,…,3 along the prime subfield gives squared characteristic function f on K with values in [0,1]. Its mean over K is 1/8 by orthogonality, since two independent copies agree with that probability.

For rows 65 through 109 choose a half of the columns filled by T₀ digits. In row 65 choose the high half, and in row 109 the low half. Use the low half for other rows unless the high half is selected by a Boolean highest axis. Discard points with two Boolean axes at total cost at most 4 binom(12,2)/Q². If the available half has been lost, row 65 is handled above and row 109 uses the fallback below. Otherwise the choice is based only on the Boolean pattern, including the option of no Boolean axes.

A raw position in the chosen half starting at c₀ has digit plane

    d = [8(256u+c−16768)+floor(i/16)] mod 11.

Keep it as a potential donor only when c₀<c<c₀+127, d<8 and C misses c−1,c,c+1. The entire underlying group of eleven digits of a single scalar is then internal to this half and avoids every retained cell. For fixed i no two selected positions in the row use the same scalar word. Indeed h is fixed by its offset modulo 256 and a change of column advances by eight planes, greater than the spread 0,…,7.

For all selected words expose digits 8 and 9. If both vanish expose the whole word. Otherwise expose its top and all unused digits. The top set is fixed by the sign of the lower weighted sum, determined by the first nonzero digit from the top among the lows. Thus the remaining selected digits are conditionally independent uniform even when more than one coefficient i reads the same underlying word at different planes. Freeze every other input as well. On averaging the exposure, the factor in the squared characteristic function for each selected position at fixed i is

    f₀ = 1/64 + (63/64)f,      mean ≤ 2^(−22/8).

All frozen inputs contribute only translations. The assertion is for the expectation of the conditional squared characteristic function and uses distinct words for this one i. The joint density argument below uses independence of the unexposed digits given the exposure.

## Endpoint estimate and density

Use the multiplicative moment recursion of [opening.md](opening.md). In the character product absorb all fixed nonzero common factors into the frequency. Omit positions erased by a Boolean axis and remove that axis. Each remaining free coordinate uses the ratio of a uniform non-Boolean point and its complement. Enlarge the ratio average to independent uniforms on K* at factor at most ((Q−1)/(Q−2))¹². The factors f₀, and the analogous factors below, are nonnegative characteristic functions, as required there.

Split the chosen half on column bit 6, or bit 5 if bit 6 is Boolean. This gives two independent sums at fixed exposure and point. For each sum integrate the chi-square divergence from uniform K. Parseval bounds the result by (Q−1)((Q−1)/(Q−2))¹² times the first moment in the recurrence. For no Boolean axis within the half the latter is ≤2⁻³³⁰. For any single Boolean axis within it the bound is 2⁻²³⁸. A Boolean highest axis that preserves the half needs no further loss.

The checker counts all patterns. The retained columns depend only on floor(j/16) because 512 and 48 are multiples of 16. Varying the eleven possible shifts of the plane index and the two half choices suffices. A missing h bit halves the 16 identical available leaves at each c. A lost c bit replaces the list of columns by the selected half in its original order. The checker carries integer lower exponents in eighths of a bit. At moment order k and a node with both children active the first candidate is the rounded-down mean of the child exponents at order 2k. For k≥2 the second uses order k−1, adding 127−ceil(log₂ binom(k,2)) bits for the variance coefficient. Take their minimum and subtract one bit for the sum. An empty side simply drops. These are the inequalities of opening.md rounded outwards.

Let D be the sum of these conditional divergences for all rows, coefficients and both sides. The checker uses at most 2·45·128 terms, and at most 24/Q probability for the single Boolean event. Discard D>1/512. At each retained exposure the convolution of the two sides for each coefficient has likelihood at most 1+√(D₁ D₂) relative to uniform, by Cauchy applied to their two centered densities. All coefficients are conditionally independent. The joint likelihood is therefore at most exp(D/2)≤1024/1023<1.001.

## Fallback for row 109

When the highest column axis equals one, row 109 uses only its root suffix. We need this branch only with probability at most 1/Q. In [StockFold.lean](../StockFold.lean) the actual root quotient starts at offset 128·2048+11·256 of the row. The upper B₀ quotient starts 11·2048 words later and spans another 11·2048 words. Both lie within columns 128,…,159. The first uses planes of width 2048 and the second uses width 256. Use their independent centered-grid words after fixing the reductions and prefix as above. Neither changes other root suffix entries.

For B₀ use the preceding d<8 rule, dropping each position with c∈C and dropping h=15 whenever i≡15 mod 16. The latter omission avoids the last forced-zero coefficient of every width-256 quotient, and also of the width-2048 quotient. The selected B₀ positions at fixed i again have one per scalar word. Expose the unused digits, including any at retained columns, as above.

For aQuotient₀ use all positions on planes 0 through 8 with the same omissions. Expose low digits in descending order from plane 9 until the first nonzero, or through all ten lows, then expose the top and all remaining unused digits. Unexposed selected digits remain independent uniform. At fixed i a word may supply several positions. As in opening.md their conditional squared characteristic product, averaged over exposure, is bounded by the product with each factor replaced by 1/8+(7/8)f of mean ≤1/4. In fact both expressions are multiaffine in the f values. On Boolean values with a nonempty set A of zeros the left side is the chance all those positions are exposed, namely 8^(−(9−min A)), at most 8^(−|A|). The exposures include any retained cells. No distributional assertion conditional on those retained values is used in the averaging step.

Run the same recurrence over the remaining nine free axes of the 32-column window including the four h axes. It gives first moment ≤2⁻²³⁷ for all i,j. Write H for the sum of the 128 conditional divergences on this branch and zero elsewhere. Its expectation is at most

    (128/Q)(Q−1)((Q−1)/(Q−2))¹² 2⁻²³⁷.

Drop H>1. For H≤1 the conditional joint divergence of these coefficients from uniform is at most exp(H)−1≤2H by conditional independence. For an event or [0,1] test of uniform expectation p, Cauchy gives p+√(2Hp)≤1.005p+100H. These exposed quotient words are independent of the varying T₀ digits used in other rows. In particular the other rows can be integrated first as above.

In raw.py the sum of the multiple-Boolean charge, 512 E D, E H and 1.001·100 E H is below 2⁻¹⁷⁸, and 1.001·1.005<1.01. After the uniform substitution, drop all exposure restrictions, preserving the indicated original marginals. This proves the claim. The factors and earlier failures needed to pass from the actual setup to the product grid remain external.
