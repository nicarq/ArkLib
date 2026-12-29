# Two more early rank increments for identical native packets

Use [StockSource.lean](../StockSource.lean), [StockSampler.lean](../StockSampler.lean) and [StockFold.lean](../StockFold.lean). Suppose each of the 1024 native blocks has the same 512 copies of an arbitrary one nonzero packet of 2048 original words. The ordinary query is arbitrary. In particular the opening need not be zero. Write F[t] for the fixed T₁ reading on X₁ row t<65. On reaching X₂ the following intrinsic increments on both degree-64 signs hold together outside mass below **2⁻¹⁵⁶**.

* X₂[1] is nonzero.
* X₂[8] is outside the span of X₂[0:4].
* X₂[15] is outside the span of X₂[0:10].
* X₂[20] is outside the span of X₂[0:17].

Here [0:n] means indices 0,…,n−1. The first two assertions are from [initial.md](initial.md). These increments are weaker than deleting four independent rows against every other row. Indeed X₂[20] may share phase data with later or earlier raw rows. The two new claims require no lift or deterministic rank test. See [packetphase.py](packetphase.py).

## Two distinct phases

The native digit stream has period five big slots. The response Z₀ repeats with the same period. Its six-plane expansion in X₁ has period thirty throughout rows 0,…,59. Thus F[5] and F[37] have multipliers shifted relative to one another by 32·256 ≡ 2 mod 30. Their restrictions to the prefix contain every residue many times. The fifteen possible phases need not all be linearly independent.

If these two multipliers are dependent on one degree-1024 sign, then either the stream is zero or shifting two slots multiplies it by a fifteenth root of unity on that sign. In the nonzero case this root must be one. Otherwise a power has order p=3 or 5. Choose a nonzero paired coefficient a+ιb in a nonzero slot and let c+ιd be the corresponding coefficient after the associated shift, with ι²=−1. Then the homogeneous p-th cyclotomic sum vanishes in the base field. The same sum of the two Gaussian integers a+ib,c+id has norm at most p²·32^(p−1)<q since all four coefficients have magnitude ≤4. Its norm must be zero, impossible since the Gaussian rational field has no primitive third or fifth root. Thus the two-slot shift fixes the whole stream by short injectivity. Each response coefficient now has six digits of the form x,y,x,y,x,y and is divisible by 1+64+4096=4161 on admission. This conclusion includes a zero stream.

## Probability of this divisibility

Take one prospective root tuple. Let m(Y) be its summed mask polynomial of degree below 64. For any nonzero one of the five fixed native digit polynomials M, the corresponding integer Z₀ polynomial is m(X³²)M(X) reduced modulo X²⁰⁴⁸+1. Choose a nonzero residue class of M modulo the stride 32. This gives a nonzero integer polynomial N(Y) of degree below 64 with coefficients in [−64,63]. On the exceptional event mN=0 modulo Y⁶⁴+1 over both 73 and 19 since 4161=3·19·73.

Over 73 the four distinct factors are Y¹⁶−ω with ω in {10,22,51,63}. They are irreducible by the order 16 of 73 modulo 128. At least one is active, meaning N does not vanish there. If two are active, m vanishes at both. Fix the last 32 coefficients of m. For each i=0,…,15 the two distinct roots in the variable Y¹⁶ determine mᵢ,mᵢ₊₁₆ modulo 73.

Otherwise N is nonzero also modulo 19. Indeed if not, divide by 19, giving coefficients of magnitude at most three. In each residue class i modulo 16 the polynomial in Y¹⁶ of degree at most three vanishes at all but one of the four ω. For a nonzero class its coefficients modulo 73 must be proportional to those of (z⁴+1)/(z−ω) for the remaining ω. Neighboring coefficients would then have fourth powers summing to zero modulo 73, impossible for magnitudes one through three. Over 19 the two irreducible factors are Y³²±6Y¹⁶−1 by the order 32 of 19 modulo 128. At least one divides m. Consequently fixing the last 32 coefficients determines each pair mᵢ,mᵢ₊₁₆ modulo 19, and the active 73 factor also determines mᵢ+ωmᵢ₊₁₆ modulo 73. All factor choices are made from the fixed N, with no union over mask-dependent choices.

## Fourier bound with the actual truncated root sampler

The 87 high bits pick the rank in StockSampler.rootMask. Conditional on all magnitudes, all nonzero signs are independent across coefficients and blocks. In each position the probabilities of magnitudes one and two are at least .484 and .124 respectively. For the first bound count only complete cycles of the first support in the rank interval. For the second use those same cycles and, for an unoccupied position, subtract all omitted second supports from the binom(32,9) covering that position in the complete unranking. This proves the lower bounds even when the last incomplete cycle is biased.

Given the magnitudes let Gᵢ(t) be the absolute conditional characteristic function of mᵢ at real frequency t in cycles. Each nonzero summand contributes an absolute cosine. Independence between the 1024 block draws gives

    (E Gᵢ(t)^32)^(1/32)
       ≤ f(t) = (1−.484−.124+.484 cos(2πt)^32+.124 cos(4πt)^32)^32.

After conditioning on magnitudes one can also fix the signs of the last 32 coordinates. In the two-active-factor case Fourier inversion bounds the probability by a product of 32 averages of Gᵢ(j/73). Average over magnitudes and apply Hölder at exponent 32 to the 32 factors and the triangle inequality in that norm. This gives (meanⱼ f(j/73))^32. In the mixed case expand the products of the 16 three-frequency inversion bounds and apply Hölder to the same 32 coordinates at each tuple of frequencies. The result is

    (meanₖ z(k) z(ωk))^16,    z(k)=meanⱼ f(j/19+k/73),

where j ranges modulo 19 and k modulo 73. These bounds need no independence of the sampled magnitudes between coordinates. Both are below 2⁻¹⁶⁹ by rational arithmetic. The checker reduces the absolute cosine to the first quadrant, uses π>3.14159 and the upper Taylor polynomial of degree sixteen, rounding upwards. Sum over 4096 proposals without dividing by the chance of admission.

## Root-preserving changes and X₂

For each j in [0,256) pair a change at j with its opposite at j+275. The latter lies beyond the T₁ prefix. Every such pair preserves T₀ and the root high product by period five. The root B₀ and D₀ formal maps see the same multiplier at both positions, by repetition of each T₀ block and each root opening, each digit list having period eleven big slots or eleven width-256 chunks respectively. Both addresses are in [0,1408). Thus these pairs are directions preserving the actual precompression root readings, with the whole setup prefix free. Preserve both formal first and both formal second compression products as well, costing at most 636 scalar dimensions. The multipliers are fixed at the corresponding observations.

Outside the aggregate exception F[0] is onto before the compression restrictions, and F[37] is onto through F[5] by the two-phase independence on both signs. Each therefore has conditional scalar rank at least 2048−636=1412 after those restrictions, in separate comparisons. The L1 masks, their admission and the L1 point can all be fixed here since X₁ is fixed.

Restrict the third asserted increment to X₂ columns [448,576). These are exactly F[0] in row 15. The ten earlier rows are fixed. On each small sign their span has dimension at most ten. As in initial.md it contains at most 2^(512·10) possible packed digit rows on these positions, and those determine the 2048 words. For the fourth increment restrict to columns [64,192). These are F[37] in row 20 and F[5] in row 16. Row 15 uses only its opening portion here. Thus at fixed F[5] every preceding row up to 16 is known on these columns, giving at most 2^(512·17) possibilities. Apply the uniform affine count q^−1412 for each possibility and sum over signs. This proves the claims with the stated common budget.

## Local sufficient tests beyond identical packets

In general the third argument only needs rank at least 170 scalar dimensions on one of F[0],…,F[3] through the actual root observations. Use its corresponding 128-column block in row 15. For the fourth, any of t=37,38,39 works with F[t−32] held at the same columns, provided the conditional rank is at least 280. The respective surpluses exceed 300 and 250 bits. These tests concern actual affine directions. No probability of satisfying them for all inputs is asserted.

For arbitrary repeated native blocks the paired correction at j+275 still preserves B₀,D₀. It need not preserve T₀ or the high product when the 512 packets within a block differ. One may instead work on the kernel of the eleven residue sums on [0,1408) together with the actual native and upper Z₀ maps, and subtract 636 scalar dimensions for the two compression layers. For a single active native block one can simply exclude the setup positions of all its nonzero native columns and its two B₀,D₀ digit intervals, preserving every precompression map. One free big sign of the desired F value on these remaining positions suffices, since 1024−636=388. In both cases a rank test through the explicitly stated maps is essential to this last sufficient argument.
