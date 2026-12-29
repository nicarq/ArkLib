# All ten T₂ products of one raw row, even with a pinned setup prefix

Fix any coefficient table and ordinary query, and fix the returned root proposal if desired. In the honest stock experiment choose b∈{24,…,28}. Use I and G from band.md for the full nine T₁ products supplying S₂ row b. Suppose the native rows in G have total deficiency ≤2 from full row rank, summed over the two CRT signs of degree 1024. No setup-position, prefix, query, or lift test is required.

The vector of all ten T₂ products at b, of length 1280 in prime-field words, has total variation distance **below 2⁻²¹⁷** from the uniform field vector. This is its marginal prior to imposing L1 or L2 passage, using the formula for the row whether or not reached. It gives an upper bound for any nonnegative [0,1] test of just these products intersected with reaching, since both masks are absent from this formula. In particular the selected search law incurs no multiplier for such tests. It is a separate statement per row, with no assertion of independence between rows or of conditional uniformity given a previously exposed setup part.

Use original/StockSource.lean for the setup index and the multiplications and original/StockFold.lean for layout. Run ten.py beside band.py and extraction.py. This proof works directly with one setup tape.

## Fixed linear maps for one frequency

Write q=2³²−99, R=F_q[X]/(X²⁰⁴⁸+1), S=F_q[X]/(X¹²⁸+1), U∈R²⁵⁶⁰ for the tape, and P for its first 256 big slots. Set T=M_G U. This is all the native reading needed. The relevant T₁ products are

    Y_t=Σ_{c=0}^{255} U_c s_{t,c}(T),    t∈I,

where each s is a big cell of the radix-eight T₀ digits. The set I consists of nine consecutive interior rows, starting at 4+8(b−16). Their touched native rows G number at most 211. In S₂ the actual source row X of 1024 physical cells is formed from the Y_t by the indicated eight-digit decompositions, restriction to the row and packing. The row starts at cell 1024b, within the T₁ block at [15808,29888). It contains the final 64 cells of the first product, all cells of the next seven, and the first 64 of the last. Before packing its 131072 entries are distinct digit positions.

Write the ten products as Z. Fix a nonzero prime-field linear functional λ on their 1280 coefficients. There is a fixed linear map V=V_λ of U to the dual of the 131072 physical entries such that

    λZ = ⟨V(U),X⟩.

Indeed product i uses the 1024 small slots in band i, different bands being disjoint. No property of the input row is used to define V. Let K=ker M_G, and K₊,K₋ be its two big-sign parts. The two factors of R are degree-1024 fields by the order computation. Their vectors in one big slot have pairs of halves related by multiplication by ±ι where ι²=−1. Use τ=5175 and classify λ **before exposing T** according to the two scalar ranks of V on K₊,K₋.

## Rank on raw digits

The following bound will be used with either L=0 or L=9·1024+τ−1. In the second case assume both ranks above are ≤L. In each sign drop at most L scalar directions of its K part by imposing V=0 there, using no such restriction in the first case. These choices depend only on the fixed λ and linear geometry. Test the nine Y in increasing order, keeping all T fixed for the ultimate affine conclusion. Their fixed multipliers make them ring-linear. On a sign, before the scalar restriction, impose all earlier Y equations. On the projected P there are at least

    m=256−211−8=37

free big positions over the sign field. Indeed even directions supported on P have this dimension by the number of ring equations alone. It is legitimate to impose these earlier equations before intersecting with the scalar restriction.

Fix a nonzero scalar dual of the next Y on this sign. Before the scalar restriction, the equations on the new multiplier row from testing this dual on those directions have rank at least 1024m over F_q. Multiplication paired with any nonzero field functional is a perfect bilinear form. Choose m freely projected big positions and a linear section of their projection onto the directions. On this section the columns of the m corresponding projected multiplier slots alone already have full rank 1024m. Intersect the section with the scalar restriction. At least

    R₀=1024m−L

independent scalar columns among the same m slots remain, viewed in the 1024 projected coordinates per slot. Thus annihilation of the restricted directions prescribes R₀ projected coordinates of the new multiplier row once the others are given.

Each prescribed coordinate fixes **both** corresponding raw digits. In fact the two candidate differences a,b at a paired position satisfy a±ιb=0, hence a²+b²=0 modulo q. Since |a|,|b|≤7, both are zero. There are therefore 2R₀ prescribed raw digits in the m selected big slots. At most 256m of them can be top digits because each big slot contains eight consecutive width-256 planes in the eleven-plane stream.

For the rank probability calculation extend T to independent field words at cost q^2048 at most, by the local deficiency hypothesis. Extend the words to the centered grid at density <2. Expose the preceding rows of digits only. These determine the preceding directions and every pivot choice. In a word shared with the current row this exposes just an initial segment of its ten low digits, since the top is last. The remaining low digits are independently uniform, with a translated uniform four-letter top once all lows are known. Fix nonpivot lows. For a word with h>0 low pivots and a nonpivot top, allowing the at most five nonpivot tops costs (5/4)8⁻ʰ≤2^(−8h/3); if the top is a pivot the cost is 8⁻ʰ/4. This counting is simultaneous across words because all pivot projections determine the raw pairs uniquely once all nonpivots are known. The resulting price is at least

    floor((16R₀−2·256m)/3) bits

before the grid density and local deficiency. No conditional law of T after the actual rank test is used.

With L=0 one can just test one dual per sign, since the directions are still modules over the sign field. The net price after deficiency exceeds 130000 bits. With L>0 allow q^1024 duals on each sign because the restricted directions need not be modules. Then R₀=23498 and the net price after that union and deficiency is at least 20704 bits. Allow another factor 2·18 for the density, two signs and nine steps. On the good leaves the products are jointly uniform given T alone in the first test, and even given T and V(U) in the second. Indeed the direct sum of the two restricted sets of directions lies in the true direction kernel, and varying either pure sign affects only that sign of Y. Surjectivity successively after holding earlier Y implies joint surjectivity. Restricting V separately on each sign is merely a sufficient rank argument and need not be a new observation.

## Large rank on some big sign

Suppose rank V on one of K₊,K₋ is at least 9·1024+τ. Use the first test. Given T on a good leaf, expose all Y, leaving the uniform affine kernel K' obtained by adding those nine equations. On the high-rank sign these remove at most 9·1024 scalar dimensions. Hence V(K') has dimension at least τ. It is determined by T, without any Y values.

Write χ for a fixed nontrivial character of the prime field. Averaging χ(λZ) on this last kernel gives zero unless X is annihilated by V(K'). This imposes at least τ scalar equations on the raw digits because packing is invertible over the prime field. Given T on a good leaf the field law of Y is uniform. In this **nonnegative event bound** it extends to independent radix-16 digits at cost (2³²/q)^(9·2048)<2. The probability is at most 2·2^(−4τ). Thus the absolute value of the unconditional coefficient is at most

    36·2⁻¹³⁰⁰⁰⁰ + 2·2⁻²⁰⁷⁰⁰.

This uses no independence of the T₂ band and the T₁ products as random variables.

## Small rank on both big signs

Use the second test. At fixed T and V(U) on good leaves the Y are jointly uniform. In the characteristic expectation replace Y by a new independent uniform field vector everywhere, changing it by at most twice the exceptional probability. Now undo all conditioning on T and V(U). This step must keep the exact field law rather than multiplying a signed integrand by a grid density.

For a fixed replaced X, averaging the original uniform U gives zero unless the linear functional U↦⟨V(U),X⟩ is identically zero. At least one component of λ on a band is a nonzero scalar functional on S. If even one physical cell of X is nonzero then it is a unit of S. Indeed the two sign factors of S have degree 64, and coefficients of absolute value ≤16 cannot give a vanishing sign pair except when both coefficients are zero. Varying the corresponding small setup slot on that band therefore sweeps the full ring and rules out the zero functional. The all-zero row probability under the replacement is at most 2·2⁻⁵²⁴²⁸⁸ by the grid comparison and invertibility of packing. Thus this case costs at most

    72·2⁻²⁰⁷⁰⁴ + 2·2⁻⁵²⁴²⁸⁸.

## Summation

Both bounds are <2⁻²⁰⁶⁹⁷. For the normalized character coefficients of the actual law the chi-square divergence from uniform is the sum of squared moduli over the nonzero frequencies. Its square root bounds total variation, which is therefore below q^640·2⁻²⁰⁶⁹⁷≤2⁻²¹⁷. The affine tests may differ across frequencies. There is no union of their exceptional probabilities outside the squared character estimate.
