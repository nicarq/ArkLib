# Fourier bounds for the two low Z₁ planes at a source pair

Work in the comparison expectation of weighted.md. Use one fixed j in 0,…,511. These exceptions are under the **fresh** L1 proposal law. They may be combined with other tests by intersection. No conditioning on a selected challenge is asserted. Use damping.py alongside earlier.py and certificate.py, with the support inclusion proof of shape.md.

## Statement

The 24 Z₁ cells at j+512ℓ in S₂ use distinct response columns c=floor((j+512ℓ)/48) and eight cells of each of the three planes. Hold the 110 L1 masks, the root proposal, the first 32 big setup entries and the auxiliary root suffix readings fixed. Within each cell separate the 128 raw entries into sixteen residues modulo sixteen, giving eight consecutive output sites per residue of one degree-128 negacyclic multiplication. The sixteen residue vectors are independent. The 24 cells also use disjoint varying T₀ words. This statement is on the comparison grid, prior to conditioning on any event involving these words.

Outside mask probability below 2^-189, every low-plane residue vector has pointwise density at most 1+2^-200 relative to eight independent uniform radix-16 digits. For the middle plane take one of the grades below. All bounds for that grade hold simultaneously outside mask probability <2^-g for this j, including the preceding exception. The entry g=0 can be used on the event satisfying its thresholds. It gives only a trivial bound on the complement. A less favorable grade need only be used if earlier thresholds failed, so it can receive the earlier tail price.

For each middle-plane vector use groups of four consecutive sites starting at the two multiples of four, or subdivide those groups into two consecutive pairs or singletons. Through grade 45 all three choices work. Through 120 use pairs or singletons, and through 180 use singletons. In one such group let k have entries in [−128,127], viewed as frequencies modulo 256 on the **integer response before rounding**. Write i for the count of nonzero entries. Its characteristic modulus obeys

    |χ(k)| ≤ exp(−αᵢ Σ kᵣ²),          Σ |kᵣ| ≤ 14,   i>0,
    Σ_{Σ |kᵣ|>14} |χ(k)| ≤ exp(−25.8),
    αᵢ = .00153 (D−(i−1)B).

These bounds allow arbitrary fixed translations. In a Fourier expansion using a positive test, the absolute coefficient divided by the zero coefficient is ≤1, so the second bound applies to the whole remaining ratio sum with no further count of frequencies.

    g      D      B       α₁       α₂       α₃       α₄
    0    1075    60    1.64475  1.55295  1.46115  1.36935
    8    1055    83    1.61415  1.48716  1.36017  1.23318
   20    1033   109    1.58049  1.41372  1.24695  1.08018
   45     999   151    1.52847  1.29744  1.06641   .83538
  100     945   221    1.44585  1.10772
  180     886   300    1.35558

Additional verified grades are printed by the script. A stronger bound with the same thresholds is available on any smaller support within an eligible group.

## Words and applicable weights

By StockSource and StockFold, for c below 128 the raw cells in S₁ come from b=66,…,109. Otherwise use b=65,…,108. The remaining cells are fixed. Even when c is near the boundary the 44 included cells are complete. Every group of eleven radix-eight planes occupies fewer than three consecutive big cells, whereas distinct c in this test are separated by at least ten and the cyclic gap is at least ten. A single word uses positions congruent modulo 256. This proves the disjointness statements. In a residue, input site e=0,…,127 at b has plane

    (p+floor(e/16)) mod 11,    p=8(256b+c−16768) mod 11.

Each p occurs exactly four times. For fixed k let y at each input site be the transpose mask convolution on the frequency vector, so y is an integer signed sum of the k entries. The negacyclic signs are retained throughout.

Let f(y) be the absolute characteristic function of a uniform eight-valued digit at y modulo 256. If the top plane 10 is used in the cell, reveal low digits from position 9 down to the first nonzero, or all if necessary, then reveal the top. The other low digits remain independent uniforms, by the dependence of the top alphabet on the low sign as in first.md. By triangle inequality the modulus is at most the expected product of f over unexposed digits. If the cell does not contain the top from that word, its low digits can all be used directly. Planes d≤8 are called live. Uniformly one can use a factor (1+7f)/8 per live digit. Indeed both sides are multiaffine in f, and for zero tests on a nonempty set of positions all must be exposed. This requires every low digit above the smallest tested position to vanish, costing at most 8 to the negative size of the set. The bound also holds on a subset of a word.

For a sharper estimate use weight 1 on d≤7, weight .9 on d=8, zero elsewhere. If p=1,2 the top is absent and use weight 1 everywhere. Then

    |χ(k)| ≤ exp(−.00153 Σ_{b,e} weight(b,e) min(|y|₂₅₆²,196)),

where |y|₂₅₆ denotes distance to 256ℤ. To prove it replace each f by max(.72,f) in the expected product. Insert plane 8 first, then descend. The first factor is bounded by (1+7f)/8 with this replacement, costing .9 times the claimed exponent. When inserting d=7−r, the expectation so far is at least .75·.7^r, since the initial factor is at least .125+.875·.72 and every subsequent factor is at least .72. This also applies with missing planes by inserting factors one. The contribution from the event of this digit being exposed has probability ≤8^(−r−2) and previous product at most one. Thus the factor is at most .021+.979f. The Fourier inequalities for the two factors are checked by the certified sine and cosine intervals in damping.py. For a word not touching the top the sharper direct product also satisfies the bound.

## Diagonals and overlaps

First suppose all |kᵣ|≤21, so on a group of at most four there is no wrap. Consider the weighted sum of the unreduced y² as a quadratic form on each four-site group. Denote its diagonals by Dᵢ and off-diagonals by Bᵢⱼ. For a diagonal the deficit 1364−Dᵢ is a sum of support indicators times 1 or .1 at 960 and 384 sites respectively. These counts follow from the plane list. The colex inclusion inequality of shape.md bounds its positive exponential moment at t by

    (1+.246(exp(t)−1))^960 (1+.246(exp(.1t)−1))^384.

For an off-diagonal use either sign. Within a mask its terms are signed products on a graph with edges between sites separated by a fixed displacement in 1,2,3. On each complete cycle the negacyclic signs multiply to −1, since the displacement after dividing by its gcd with 128 is odd. Every cycle has even length. Conditional on supports, broken cycles have independent edge signs, and complete cycles have joint moment equal to the product of coshes minus the product of sinhes of the nonnegative arguments. Thus the moment at h>0 is bounded by the support expectation of cosh(h) to the number of active edges among 4672 possible positive-weight locations. Color each cycle alternately. Apply Cauchy to separate the two matching classes. Within either class expand the nonnegative support product and apply the inclusion bound on the disjoint endpoints. The result is at most

    (1+.246²(cosh(h)²−1))^2336.

The script checks failure <2^(−g−7) per diagonal and <2^(−g−9) per signed off-diagonal. There are 64 diagonals and 192 signed off-diagonals. A residue change does not change these matrices. Thus their total is less than .875·2^-g. On success, expansion of the quadratic and 2|ab|≤a²+b² give the lower bound (D−(i−1)B) Σ kᵣ². For the portion with ℓ¹ norm above 14 scale k down by the factor 14/Σ|kᵣ| before applying the lower bound. All terms of the scaled convolution have magnitude ≤14. Thus the truncated sum gives at least (D−(i−1)B)·196/r for a group of size r. The script uses at most 43^r such frequencies.

## Large coordinates and the low plane

On the live sites, binary convolution with any nonzero binary vector of eight sites, padded to 128, has rank at least min(121,number live) per mask. Indeed its output equations on any consecutive 121 positions are independent by the leading coefficient of the shifted short polynomial, using a cyclic rotation to avoid wrapping. The live positions form one circular interval. The total rank over the 44 masks is at least 4552 on 4608 live sites. The 44 input supports are independent and each has 2^98 equiprobable possibilities. Hence the chance that the binary result has at most 600 ones is bounded by

    2^(44·30−4552) Σ_{r=0}^{600} binom(4608,r).

Union over the 255 vectors and the sixteen low and middle columns costs below 2^-190. For a nontrivial low-plane frequency modulo 16 divide out the common power of two and reduce modulo two. At each odd result the original frequency is nonzero modulo 16. Thus its digit factor is below .7, including the exposure estimate. Fourier inversion gives the claimed eight-coordinate density. In the middle-plane case where all k are within 21 of multiples of 128 but some are near ±128, use the binary test on the multiples. At each odd result the distance modulo 256 is at least 128−4·21=44.

In the last case some component of k has distance at least 22 from 128ℤ. Choose it as pivot. In the ordered group of at most four its nearer edge is at distance at most one. For each mask use those live convolution sites where its corresponding pivot sign is present and the neighbor on the nearer side is absent. Call their total count L. Conditional on supports, reveal signs in order from the farther side, so every other term at such a site is fixed before that sign is drawn. The circular order can be cut at a gap of at least three zeros, available since the support has size 31. The two possible values differ by a distance at least 44 modulo 256. Thus at least one has distance at least 22 from zero. If X counts these successes then E[(1/4)^X | supports] ≤(5/8)^L.

To bound the last moment, extend each nonnegative support sum to the whole weight-31 shell and retain denominator 2^98. The transfer in pivot(i) records previous bit and total weight, charging a factor 5/8 for a 0→1 transition whose new position is live. Sum over the initial bit with the end bit equal to it. A rotation or reflection of the live interval has the same weighted total by shell symmetry and its interval form. The product over four copies of each phase, multiplied by 4^100, bounds the probability X≤100. Even summed over 8 columns, 14 groups and 256⁴ frequencies it is below 2^-190. At every success the live factor is below exp(−.76). This proves the bound exp(−76) per high frequency in either case. Adding the previous 43^r contribution gives the stated total residual.
