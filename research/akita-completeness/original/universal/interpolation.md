# Opening products with arbitrary missing native groups

This strengthens openingband.md. Use that setup and notation throughout. Choose h rows there. Omit any set of individual scalar native words from X, moving them to A. The choice is made from the input only. Compute the new r=|X|−rank(A,X)+rank(A), and take the same H,P,Q' for each band on the remaining words. No tail lift or independence of the other native packets is needed.

Here is a simple sufficient condition, checked by interpolation.py. From each chosen row one may omit any two complete internal native packets (11 big slots each), or parts thereof. The rank deficiency r after these omissions may be as large as

    h     r
   28    140
   29    661
   30   1182.

Then all ten whole products of X₂ row 14, separately, have uniform upper comparisons on one common submeasure with exceptional mass <2⁻¹⁴⁵. In particular one can put an arbitrary repeated pair in each of the thirty interior rows, choosing the other native packet readings independently through these pairs. Both copies of each pair are omitted. For example one can still cover all 640 setup slots used by T₂ with unit native coordinates since only thirty of the first 710 packets need to be duplicates. The remaining rank condition is not automatic.

## General criterion

Write n=4096h. Use the two bases of openingband.md. In each band call all words outside X and in H,P,Q' deleted. Use the following two counts, including partial boundary groups as deleted. They only concern the chosen openings.

* For each of 112h residual frequencies a, let d_a be the number of its missing leaves with d<8 from openingband.md, counting all 4096 positions before any Boolean restrictions. Set

      L = 2048h + 112h·17 + .098 Σ d_a.
* For each of the 128h ordinary E frequencies i and each pattern with zero or one Boolean axis, let b_i be the number of surviving positions with d<9. Here positions with zero Boolean weight are omitted. With no Boolean axis take (v,N,β)=(490,4096,285), with one use (410,2048,160). Take M to be the maximum over these patterns of

      128h + Σ_i min(128, max(0, β+1−v b_i/N)).

A sufficient condition for each whole product is

    4n − L − M − 32 dim R' − 16384(31−h) ≥ 4500.

Use only the qualifying bands if desired. This is a deterministic test of arbitrary native matrices including rank-deficient ones. One may choose the row set and omissions separately for each band. The term 16384(31−h) can be replaced by the logarithm of the number of possible contributions of all unselected openings to the setup dual modulo the fixed data, bounded uniformly for every fixed point and nonzero character. It is zero if this contribution is fixed. The alternative without M, 2n−L≥2204, remains valid by the direct argument of openingband.md with cutoff 2^17.

## Interpolating two character estimates

Use any nonzero whole-product character, including those on just one small sign, and exactly the candidate expansion and bases in openingband.md. For each ξ let D(ξ) be the product of the g factors there on the remaining words outside H,P,Q', evaluated on the 112h residual frequencies. The modulus G(ξ,w) of the product of the remaining single-word coefficients at modulations w is at most 2 D(ξ), uniformly over all w. On good points Σ_ξ D(ξ)≤2^L by that note with the new cutoff.

We shall also show on good points

    Σ_ξ G(ξ,w) ≤ 2^(29+M)

for every fixed w, with one common point exception. Unlike D, this bound uses that the shift in each word is the same as ξ ranges over all frequencies.

At fixed earlier observations a recall the classes C and the representatives w+R' for contributing classes. For each ξ apply Cauchy on classes and modulations as in openingband.md, with the P factors alone on the first side. The squared second side is bounded by

    2 D(ξ) Σ_C B_C(a,ξ)² Σ_{v∈w+R'} G(ξ,v),

where the Q' factors are now bounded by one and we used G²≤2DG. A second Cauchy inequality over ξ and a uses Σ_ξ D(ξ). To bound the other side list all possible unselected opening contributions L₀. The opening of X₁[64] is fixed by the root data and point. Each remaining unselected opening among rows 65,…,95 has at most q^512 options. For each fixed option the contributing classes and cosets are fixed independently of a and ξ, as they are restrictions to a fixed setup kernel. Drop the equality indicator for the option in the nonnegative second sum. Thus E_a B_C(a,ξ)²=|C| by candidate orthogonality. The number of v for each class is q^(dim R'). We may apply the fixed-shift bound to each. The total candidate count is q^(n/8).

In sum the squared target coefficient is bounded by

    q^(−n/8) · 2^(1+L+29+M) · q^(dim R'+512(31−h)).

Under the criterion this gives modulus below 2⁻²²³⁴, allowing one bit on the square scale for the difference between q and 2³². Parseval gives variation below 2⁻¹⁸² per whole product.

## Fixed shifts

For a uniform eight-way letter use |D₈(y)|≤1−(4/7)sin²(πy). Indeed at distance ≤1/8 from an integer use the cosine and exponential bounds in openingband.md. Otherwise 1/(8 sin(π/8))<3/7. Use the first nine independent letters up through digit eight when digit nine is nonzero. As before expose from the top until the first nonzero. The missing probability for letter j≤8 is 8^(j−9). The telescoping adjustment of openingband.md with C=4/7 now leaves coefficients at least

    (4/7)(1−8^(j−9)/(3/7)^(8−j)) ≥ 1/2.

Thus on each word take g_{1/2} on all its nine letter phases including the fixed modulation. The missing 99 representatives cost at most 1+52000/q by the lower bound 2⁻⁹ on this product. Over at most 1,470,000 words the combined factor is below exp(18)<2²⁹.

The sum over ξ separates into 128h individual E-frequency sums. Each is bounded above by the same sum with all the fixed shifts set to zero. Indeed expand every g into its nonnegative Fourier coefficients and use orthogonality over the frequency. Shifts introduce only phases of modulus one in the resulting sum, so taking absolute values suffices. Each unshifted sum is 1+Z_i for its surviving positions.

The openingband recurrence without capping at one gives M(1,1)<2^(−v) for the full tree of size N with g_{1/2}, and <2 for the all-empty tree. For any pattern of b_i leaves it gives at most 2^(1−v b_i/N). Indeed each node's bound is at most the geometric interpolation of its complete and empty bounds with exponent the fraction of its leaves present. This follows from the equality at a leaf, the geometric means across children in the recurrence, and Hölder across the two summands.

Let p_i be the clipped summand in M. Indices with p_i=128 contribute (1+Z_i)2^(−p_i)≤1 deterministically. On the others E Z_i 2^(−p_i)≤density·(Q−1)2^(−β), with density=((Q−1)/(Q−2))¹². Markov gives average (1+Z_i)2^(−p_i)≤2 except at this same probability, using the weighted Z terms only. Geometric mean proves the required fixed-shift bound. Add the two estimates over the no-Boolean and single-Boolean patterns with their actual masses. The checker includes both point tests and the earlier multiple-Boolean charge. Total point mass is less than .30·2⁻¹⁴⁶, enough also for O of the vectorprice argument using the smaller half projections.

## Packet count

At most 4608h words are absent from X including boundaries and the two internal packets per row. Thus Σ d_a≤7(n+2r+4608h). On an ordinary E frequency i the number of d<9 leaves before omissions is at least 3344 or 1648, respectively. Each omitted internal packet costs at most 144 positions, since among its 88 chunks exactly nine with d<9 occur in each residue modulo eight, and there are sixteen low offsets. The two boundary groups cost at most 64 in total. These counts allow all omissions to lie on the surviving Boolean face. After these losses of at most 352 per frequency, the checker verifies p_i≤.115 times the number of further positions deleted at H,P,Q'. Those sets remove at most 9(n+2r) positions altogether. Hence use

    L ≤ 2048h + 112h·17 + .686(n+2r+4608h),
    M ≤ 128h + 1.035(n+2r).

Substitution gives the stated table. Run python3 -B interpolation.py after openingband.py.
