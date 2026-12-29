# Two disjoint sets detecting the nonzero mask factors

Fix a prospective L1 tuple before any admission or selection in [Stock](../Challenge.lean). For its rows t=66,…,108 let Mₜ have the 128 coefficients of [laterMask](../StockSampler.lean) and mₜ(X)=Mₜ(X¹⁶), the expanded mask. Except with probability below 2⁻¹⁹⁰ there are two disjoint sets of at most seven rows each, such that the gcd within **each** set of the mₜ has no nonzero finite root, even over the algebraic closure. Call these sets guards. One can instead permit any two forbidden rows chosen after the draw with price below 2⁻¹⁷⁷, or any four with eight rows per guard and price below 2⁻¹⁶¹. Run [guards.py](guards.py).

This does not give two disjoint sets each realizing the minimum and maximum occupied sites of the entire tuple. Indeed binom(126,31)<2⁹⁸<binom(127,31), so 127 never occurs. In the 43 rows exactly one row attains 126 with probability exceeding 1/64. The [projection proof](guardhash.md) handles the two ends separately.

## One root

The support rank takes its first 2⁹⁸ colex values uniformly and the 31 signs are independent. All sites lie in [0,127). For upper bounds allow every 31-set in this interval and multiply probabilities by ρ=binom(127,31)/2⁹⁸. The normalizer when counting signed sets directly is 2¹²⁹. Fix a nonzero field element z in a finite extension of the prime field, and let h be its multiplicative order modulo sign. The signed powers constitute the full group of n=2h roots of unity. Sign changes of z do not affect the probability.

On all supports apply additive character orthogonality to Mₜ(z). At each additive character, averaging the signs gives a product of cosines. By absolute values, the elementary symmetric mean bound and Cauchy its support average is bounded by

    ((1+φ)/2)¹⁵,

where φ is the real characteristic of the uniform signed choice among the 127 powers, at twice that character. Indeed the exponent from Cauchy is 31/2 and the base lies in [0,1]. Averaging φʲ over the characters gives the probability of return to zero in j independent signed steps. For h≥127 every atom has weight ≤1/254, so every positive step count has return probability ≤1/254. The resulting bound including ρ is p=ρ(2⁻¹⁵+1/254)<.004626.

For h<127 each atom costs at most b=ceil(127/h)/254. The single step cannot return and two steps cost at most b. For 15≤h<127 the following small certificate proves that a nonzero sum of two n-th roots has at most two ordered representations. For the n-th roots t≠−1 take uₜ=(1+t)ⁿ. The sums of k-th powers of this list are

    m₀=n−1,      mₖ=n Σ_{j=0}^k binom(nk,nj)   (k>0).

The checker verifies nonsingularity modulo q of (mᵢ₊ⱼ) with 0≤i,j<h. This matrix is a sum of outer products, so there are at least h distinct values. Since t and its inverse give the same value and only 1 is self-inverse in this list, these are exactly its orbits. For a given nonzero sum the ratio of the two terms must belong to one such orbit and each ratio determines the ordered pair. Thus the third return probability is at most 2b². The number of ordered fourth returns is n²+n+2(n²−2n)=3n²−3n by counting pairs of equal sums, separating zero and the n diagonal pairs. For all j≥4 bound φʲ by φ⁴. This gives walk(h).

For 8≤h≤14, a relation on at most six terms from the n-th roots holds in the finite field only if it holds over the complex roots with the same exponents. Indeed reduce its polynomial in the ring of the n-th cyclotomic polynomial. The determinant of multiplication is divisible by q if the value vanishes at a primitive finite-field root. By the complex product formula its absolute value is at most 6^φ(n)<q, so it is zero. Here φ(n) denotes Euler's totient. The same two-term uniqueness follows from intersecting two unit circles at nonzero separation. In six(h) the monic cyclotomic coefficients excluding the leading one are listed in ascending order. Direct counting of pair and triple sums gives the fourth and sixth return counts. Bound step five by the fourth moment and all higher steps by the sixth. These calculations use only the prime field characteristic and elementary counting.

For h≤7 the same determinant argument works on all 31 terms since 31⁶<q. For h=1,2,4 the cyclotomic relation would require every folded signed coefficient to vanish, impossible by odd weight. For h=3,5,7 choose the sign of z giving order h. The signed sums in its h residue classes must be equal by the prime cyclotomic polynomial. For h=6 the minimal complex polynomial is X⁴−X²+1. The sums on the three even classes must agree after negating the middle one, and likewise on the odd classes. This fixed sign reversal does not change the counts. The checker convolves over each class of size N, using binom(N,k)binom(k,(k+a)/2) choices at weight k and signed sum a with the requisite parity. It then sums the common value, and for h=6 combines the two separate triples at total weight 31.

## Covering by batches

Only orders modulo sign 3,8,9,15 have a recorded bound pₕ above p. For a specified batch of k rows, the probability of a common nonzero root of the Mₜ is at most

    126 p^(k−1) + Σ_{h=3,8,9,15} 2h pₕᵏ.

Indeed in the first term fix the first polynomial, of degree at most 126, and test each possible root against the other rows. The four remaining orders can be enumerated before the first draw. A nonzero root shared by the expanded masks gives one for the original masks by taking its sixteenth power.

Partition the 43 rows, minus a fixed forbidden subset, as evenly as possible into 7,6,5 disjoint batches for the three variants. If fewer than two batches succeed, there is a batch whose deletion leaves only failures. Sum the product of the remaining batch bounds over that choice and over the forbidden sets. The checker gives respectively more than 190,177,161 bits. The proof uses the original prospective tuple. The first-passing price is separate.
