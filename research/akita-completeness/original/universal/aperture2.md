# Small joint projections for arbitrary repeated blocks

Consider the original fp32 direct experiment in Challenge.lean with any one nonzero legal native block repeated all 1024 times. Its 512 internal packets, degree-2048 coefficients and ordinary query are arbitrary. Fix any returned passing root proposal. This proposal does not use setup. Use the definitions of Stock.{decompose,foldParts,aQuotient,compressed}, universal/repeated.md and universal/suffix.md. Here D=2048, q=2³²−99 and R=F_q[X]/(Xᴰ+1). There are no support, matching-slot, root quotient or mask tests.

With one common discarded mass below 2⁻²⁴³, the following **separate** marginal comparisons hold for the original affine setup. All conditioned information in this statement is prior to the L2 selection.

* For any aligned 16 consecutive positions k of the L2 response, retain the entire X₁ and earlier readings described below, together with all entries at these k of X₂ through the consistency term other than the T₁ products numbered 65 through 109. Every one of those latter products which contributes supplies **one uniform 256-word chunk (two independent halves)**, jointly across the five or six contributing products. The comparison includes boundary products 65 and 109 whenever present. On a nonnegative test the chunks admit the grid of independent balanced radix-16 digits with density below 1.001. This includes every actual raw response input on the selected k lying in [0,224), [416,432), [688,752), [760,768), [800,832) or [836,1024). In the other intervals the later quotient and compression contributions in X₂ row 29 are omitted.
* For the eight k of either parity in any aligned 16-position block of the first half together with their partners k+512, retain the same data on this new set. The eleven or twelve contributing products numbered 65 through 109 each supply one 128-word chunk. Given the **coordinatewise sum** of these chunks they are uniform subject only to that sum. In particular after omitting any one of them the others are jointly uniform and independent of the sum. This statement is over F_q before digit decomposition. The omitted chunk may be reconstructed as the prescribed sum minus the other chunks, without a second grid approximation. All columns of X₂ after the consistency term remain omitted. One cannot usually hold the omitted chunk fixed and also use the other chunks as independent inputs.

These are original joint exception prices, not bounds after conditioning on future rank or response tests. The two comparisons supply different projections of the same tape. Combining them as independent copies would be incorrect. The single-side comparisons can be used with separate local functions of the prescribed places by Hölder, subject to its block multiplier. They do not establish the 128-family grid of cyclic.md.

## Earlier readings and directions

The common native product t is uniform in R by the two-sign unit observation in repeated.md. Record it, the first 32 big setup slots, the eleven sums of the first 1408 setup slots by residue modulo eleven, and the high formal setup product with the root response. These fix the actual X₁ through the quotient, B₀,D₀ and both compression levels. The other term of the quotient uses t. The root point, selected root proposal and subsequent point and mask tables can be fixed. L1 passage depends only on these fixed data. Consequently all X₂ response and opening cells of X₁ and the consistency term are already determined.

The T₁ inputs at k have indices

    15808+128i+l=1024r+k,   0≤i<110, 0≤l<128, 0≤r<30.

At a fixed k, l is common. In Stock.foldParts, td uses width 256. Increasing k along one aligned block sweeps all eight planes of a 256-word group, with parity selecting the lower or upper 128 words. At a pair k,k+512, l is the same on both sides. Retain only the affected field words of each F[i]=T₁[i] for i<65. Their coefficients as functions of setup are determined by the input, ordinary query and root proposal alone. These readings fix all additional X₂ cells promised in the statement. The target indices i≥65 form a progression of step eight on one side and four across a pair. The parameters are enumerated in aperture2.py.

On the setup prefix vary the big slots in [32,128) and [195,256). Denote the two sets of eleven sums by residue modulo eleven by V and W. Before any other restrictions these 22 big entries vary freely. Correct their contributions to the first 1408 residue sums at slots in [256,1408) without changing V,W. If some native multiplier beyond that interval is nonzero, restore t there. Otherwise impose at most D scalar conditions for t. Also impose at most D−1 conditions for the high formal setup product and the n affected field words of each contributing F row, n=256 on a single side and 128 on a pair. In the case without exterior correction all F[33:60] vanish, since 33·256=1408·6. The attainable directions of (V,W) have codimension at most

    g=D−1 + D·1{no exterior correction} + n·(# contributing possibly nonzero F rows).

For the additional row-29 D₁ observations below add at most 256 scalar equations. This subspace is fixed independently of t. The largest g for a pair is 5503, and for a pair with twelve targets it is at most 5247.

For single-side blocks starting at 416 also fix the 255 D₁ upper coefficients. For those starting at 688,704,720,736,752,800,816,832 fix the 256 reduced D₁ coefficients. By the compression layout in Stock.compressed these and the setup prefix fix the additional D₁ intervals asserted, with the remaining interval beginning at 840 entirely padding. The two compression channels are separate. On these particular single-side calls use only the first set of prefix slots, except at 688 where only [220,256) is used. Each covers all residues. On the first set the D₁ product sees openings of X₁ indices 16 through 63, whose multipliers are fixed independently of t. On [220,256) it sees no changes at all. This explains why the single-side extension is valid without a new t-dependent conditioning in the count.

Write d₀,…,d₁₀ for the eleven big slots of the balanced radix-eight digit packet of t. The interior rows i=66,…,108 have the cyclic multipliers d_{256i−16768+j mod 11} on the chosen local slot j. Row 65 has this multiplier only on the second set, with a prescribed multiplier from the fixed root opening on the first. Row 109 has the cyclic multiplier on the first and zero on the second, since the X₁ suffix ends before big slot 195 in that row. The two boundary phases agree modulo eleven. Corrections outside the prefix do not enter any T₁. On the restriction to V,W these descriptions hold exactly. In particular no setup-dependent suffix multiplier of 109 is used.

## Dual rank and orbit count

Use the nondegenerate constant-coefficient pairing on R to represent a dual on the selected n words of each target by a polynomial λᵢ supported on their common interval with reversed exponents modulo D and the negacyclic signs. A relation on the retained fiber requires the pullbacks on V,W to be in their fixed annihilator of dimension ≤g. Apart from the fixed opening contribution of 65, these pullbacks are two cyclic convolutions of d with the λ sequences. The V sequence omits 65, the W sequence omits 109, and both include all the interior targets. Reversal and the factor 256 just permute the cycle.

At each of the eleven Fourier frequencies over F_{q⁵}, the pair of multipliers is either both zero or injective on the corresponding d frequency. Indeed the λ combinations after removing a common monomial have degree <n≤256. On either big sign X has degree 1024 also over F_{q⁵}, so every nonzero such combination is a unit. Fourier transformation in the eleven-coordinate index commutes with scalar extension. Thus with r active frequencies the rank on d is rD, and on the active components alone the map is injective. The active set is a union of the orbits of lengths 1,5,5 because q has order five modulo eleven.

With m targets on one side, at least one of the available sequences includes all m, and their indices form a consecutive progression with nonzero step modulo eleven. Prescribing 11−r zero frequencies leaves at most q^(n(m−11+r)) tuples if m>11−r, by Vandermonde on each scalar coefficient. Otherwise the only tuple is zero. In particular r≥6. The same applies to eleven targets across a pair. For twelve targets, if any frequency vanishes the two boundary multipliers agree, since subtracting the two sequences gives their difference on the same phase. Then there are at most q^(nr) choices again. For r=11 count all q^(12n) tuples.

For the paired comparison allow the r=1 relations. The active frequency must then be the constant one, so the dual tuple has identical λ on every target, including both boundaries where present. If all other relations are absent, the attainable directions contain the kernel of coordinatewise summation. Conditional on the sum, each nonempty slice of the uniform affine law is therefore exactly uniform on the full sum fiber. A genuine example is a repeated block equal to one fixed nonzero native slot on [0,256) and zero elsewhere, with valid small digits, e.g. the polynomial 1 in each slot. Then t fixes the total of the eleven setup sums on the prefix. Any complete progression of eleven interior phases has fixed sum given t. Such a progression occurs at k=0 and k+512.

## Short projection through one orbit

Here is the counting improvement needed for r=5,6. Consider integer vectors in [−4,3]¹¹ as polynomials b of degree ≤10. Choose a primitive eleventh root ξ in F_{q⁵}. If b(ξ) belongs to a prescribed affine space of dimension e over F_q, there are at most

    8^(1+7e/3)

possible vectors. If b(1) is also a prescribed affine function of b(ξ), omit the initial 1 in the exponent.

To see this, take differences from one feasible vector. Let ζ be a primitive complex eleventh root reducing to ξ at a chosen prime above q. The five roots ζᵘ for u in the orbit of 1 under q correspond to the five embeddings into the chosen orbit. Look at the matrix of those five evaluations on all differences. Its characteristic-zero rank is at most e for e≤2, and at most e+1 for e≥3. The latter claim is automatic when e≥4. Otherwise set s=e+1 for e≤2 and s=e+2 for e=3. If there is a nonzero s-square minor, consider the determinant in the cyclotomic integers. Its reduction at the chosen prime has column rank ≤e because all five rows reduce to Frobenius conjugates of the one evaluation. Thus the norm of the determinant is divisible by q^{5(s−e)}. Explicitly one can use column operations over the residue field, lifted with determinant prime to the selected prime, to make at least s−e columns vanish there. The residue degree is five by the order of q. This uses the ordinary ideal norm in the cyclotomic ring, or the factorization of the cyclotomic polynomial modulo q.

For any complex embedding the s chosen roots are in one orbit, disjoint from its conjugate. Each original short vector has evaluation vector on these s rows of Euclidean norm at most L=77/√8. Indeed subtract the midpoint in each coefficient, use the length-eleven Fourier Parseval identity and retain at most half the nonconstant energy. The determinant is that of differences of s+1 such points. Its absolute square is at most

    L^(2s)(s+1)^(s+1)/s^s.

Append a constant column coordinate L/√s to each point, use Hadamard on the resulting s+1 square matrix and expand after taking differences. The displayed bound is below q^(s−e) in all four cases, contradicting the norm divisibility over ten embeddings. This proves the rank claim.

Apply conjugation to get the same characteristic-zero rank on the other orbit, so its modular rank after reduction is at most that number as well. The first orbit has modular rank at most e. The constant frequency adds at most one dimension, or zero if prescribed affinely. Invert the eleven-cycle Fourier transform. The affine dimension over F_q of the original vectors is at most 1+e+min(5,e+1_{e≥3})≤1+7e/3, or one less as stated. A choice of determining coordinates now gives the alphabet count.

For a fixed dual the active components of d must belong to an affine subspace of dimension ≤g by the injective pullback above. When r=5 this is a single orbit component at each of D scalar coordinates. Project that affine space successively by scalar coordinates, with successive dimensions eⱼ summing to at most g. The preceding estimate counts at most 2^(3D+7g) packets. When r=6 there is also a constant frequency. At a step with orbit dimension e and total dimension e+t, t is zero or one. The number of choices is then at most 2^(7e+3t) by the same estimate, hence at most 2^(7g) packets overall. No independence of the digit letters or highest planes was used. At r=10,11 use the plain affine count 2^(3((11−r)D+g)) on all d coordinates.

## Probabilities

The packet is an injective representation of the original uniform t. Divide each of these counts by qᴰ>2⁶⁵⁵³⁵ before summing over dual tuples for the specified active set. The minimum bits remaining over the layouts are

    r                    5        6       10       11
    single 16            –    19718     2306      258
    paired 8           390     2438     1922      642

There are 128 layout calls and at most eight orbit sets each. The advertised price follows. All tests involve only the fixed earlier input, root tuple and t, so summing over possible successful root proposals is unnecessary. The field-to-grid density on a single side is at most (2³²/q)^(6·256)<1.001. On the reached law the actual witness and earlier passage are retained. A prospective L2 comparison must still pay the ordinary selection cost. No new trial is added.
