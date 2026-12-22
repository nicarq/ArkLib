# Odd entries and residues modulo four

In the calculation of [carried/low.md](../carried/low.md) let n count the 64 opposite input pairs by their residue types. For a fixed list of signed Fourier prices let F(n) be the sum of their absolute values times the corresponding colex bounds. This is convex by the same sum of exponentials argument. The two linear constraints fix the sum of the counts and the total number N of odd sites. Each pair contributes 0, 1 or 2 to N.

Write M(N) for the maximum of F over all nonnegative real counts with these constraints. On [0,64] this maximum is convex. Indeed, on the open interval an extreme count uses exactly two types, one with zero odd sites and the other with one or two. Each such pair of types gives a count vector affine in N defined throughout the interval. The maximum of their convex functions is convex. At either endpoint the maximum still includes all one-type profiles by choosing the second type at weight zero. The argument on [64,128] uses types with two odd sites against types with zero or one. Thus every interval of width eight between multiples of eight admits the chord of M. At the knots all extreme counts are integral, including a mixture of zero and two odd sites.

[count.py](count.py) enumerates these profiles with the same directed trigonometric costs as [carried/opposite.py](../carried/opposite.py). It retains the old scalar and paired prices, also evaluating nearby signed Fourier choices with the chord above and the scalar hinges of the exact N. The minimum of valid offers is taken at each knot of the energy hinge. This construction uses no independence of opposite sites. All exact prices are covered by the same nonnegative-coefficient parity polynomial comparison as in [carried/pricing.md](../carried/pricing.md).

## Bit packet span

The parity count estimate can exploit the different lanes that contribute to a Walsh label. This improves class 0, which consists of one through seven active slices off the edge. Start with one active slice. Each selected slot then consists of a single width-256 bit chunk, followed and preceded cyclically by zeros in row 109. Other input rows and their arbitrary offsets are retained until the pointwise absolute-character estimate of [carried/low.md](../carried/low.md). The only bit distribution used is the one-chunk marginal from [coupled/side/digits.md](../coupled/side/digits.md). All setup dependence is permitted.

For the ordered r-fold samples in the expansion of T^r, with T = (64−N)/64, cancel repeated parity taps. Write a polynomial f_j over the binary field for the taps of each logical lane j, with exponents the read times from 0 to 7. The zero label contributes one. Otherwise let v be the highest degree, u the least exponent appearing, and d the degree of the monic common divisor G of all 16 polynomials.

Each lane of 16 bit values can be represented by a polynomial b_j of degree at most 15 in reverse time order. The contribution to the vector of shift phases on positions s−15 through s+7 is precisely

    ∑ f_j b_j

with s the packet origin minus the chunk origin modulo 128. Wrap signs have disappeared in parity. The vector is supported at shifts s+u−15 through s+v. The possible phase vectors form exactly G times all polynomials of degree ≤15+v−d. Indeed, after dividing the lane polynomials by G they have a Bézout identity for 1. When v=d some reduced lane is a nonzero constant. Otherwise use [BitPacketSpan.bounded](../pool/modules/BitPacketSpan.lean) with n=v−d, k=15 and any reduced lane of maximal degree as p. This lemma divides the target by p and uses the accepted OrdinarySpan.bounded for the remainder. It follows that the phase rank on independent fair bits is exactly 16+v−d.

In the colex layer with n free positions, intersect this support interval with [0,n). If the intersection has size q, its rank is at least q−(d−u) by deleting the other coordinates. Also either original 16-position triangular window at u or v retains the rank of its own intersection, by the same first or last nonzero tap argument as in [carried/low.md](../carried/low.md). Use the maximum e of these three lower bounds. There are e independent fair bits among the free phases. When n>46 the phase support has at most 23 positions and the absolute Krawtchouk count is bounded by the earlier decreasing folded majorant at the number of ones among those e bits. For smaller n the whole layer count suffices. Pay the same marginal density and exceptional mass as in the earlier calculation. Take the maximum over all 16 possible s and the least of this cost and the old one. With two to seven active slices retain the old multiple-chunk calculation separately.

### Ordered counts

The executable [span.py](span.py) keeps the pair (G,v) instead of just the two ends. In one group of four logical lanes there are three independent sets of toggles for counting ordered reads, as follows.

* Eight singleton toggles each have multiplicity one and polynomial a with its eight bits in ordinary order.
* Eight cross-pair toggles each have multiplicity two. They give a on the first lane and the rotation of a by four on the partner.
* Four self-pair toggles each have multiplicity two and give a plus the shift of a by four on their common lane.

For n toggles each of multiplicity m, let w_r(j) count the ordered samples of length r giving any particular pattern of j active toggles. Then w_0(0)=1 and

    w_{r+1}(j)=m [ j w_r(j−1) + (n−j) w_r(j+1) ].

The final read either adds one of the current j toggles or removes one of the other n−j. Combining disjoint sets uses the binomial interleaving count at every order, gcd of the two divisors and maximum of the two degrees. Combine four copies of the group. This is combinatorics of ordered readouts in the moment expansion, with no statistical independence assumption on physical outputs.

The inventory sums to 128^r and after grouping by (u,v) agrees exactly with the archived spancount.bands distribution for every r from 0 through 12. [auditspan.py](auditspan.py) checks all 2,113,665 ordered samples through degree three against the direct packing addresses in [law/prefix.hpp](../../law/prefix.hpp), then independently checks the binary ranks and projection bounds on 4,000 reproducible examples. The examples are consistency checks. The proof uses the identity and finite recurrence above.

The first-class twelfth moment ceiling falls from .019907111 to .002211604. Keep the other two classes.

## Counting residues modulo four

Apply this last improvement only on the class-0 F0 side and only where that side uses the conditional count estimate. Keep every other offer.

At a fixed prefix, let x be the selected physical F0 input, N its number of odd entries and J its number of entries congruent to two modulo four. Put

    C(x) = ∑ cos(π x_i/2) = 128 − N − 2J.

### Before the prospective proposal

For every fixed passing L0 choice in this class, on the full raw extension through L1,

    E C(x) ≤ 128 · 167051/10^6.

Indeed, take any one physical readout. In logical positions its parity has a nonzero label with one tap or two taps, including the self-paired case at two different times. Use the designated active chunk next to an inactive one from [carried/low.md](../carried/low.md). On a length-16 window of candidate shifts the lowest or highest nonzero tap in one lane gives 16 independent binary projections on the comparison grid. The inactive neighbor supplies the zero region needed at the boundary. Reversing signs for negacyclic wrap and reducing the L1 response modulo 16 preserve this parity calculation.

For fixed setup and supports, if one selected shift in the window has odd projected coefficient, toggling its L1 sign adds two modulo four to the physical residue. This permutation of the fair sign assignments changes the cosine to its negative, with arbitrary other offsets. Thus its mean is bounded by the chance that none of the selected window positions has odd coefficient. This is the cancellation checked by [QuarterSign.mean_sign](../pool/modules/QuarterSign.lean). On the fair bit grid j selected window shifts all have even coefficients with probability 2^−j. In layer (n,k), if x of the 16 shifts lie in the free interval, ignore forced positions and use the count

    ∑_j binom(x,j) binom(n−x,k−j) 2^−j.

Sum over layers with denominator 2^98, use the same one-chunk density and bad mass as above, and take the maximum over all 128 starts. The value rounds up to .167051. [QuarterSign.count](../pool/modules/QuarterSign.lean) checks the signed count identity. This step integrates signs on an unselected full extension. A separate good history can be discarded only after the combined upper offer is nonnegative.

### Two coordinates of the full input histogram

Use the same 80 opposite pair types as in [carried/opposite.py](../carried/opposite.py). Their (odd, two modulo four) count vectors are the six pairs (a,b) of nonnegative integers with a+b≤2. The sum over the 64 opposite pairs gives (N,J). For fixed signed Fourier prices the upper cost F remains convex in their nonnegative histogram weights. For N between 24 and 104 and d a multiple of eight starting at eight, we compute a price on d≤J<d+8. Else keep the preceding offers.

In the closed sector for J and a closed N interval of width four between consecutive multiples of four, every extreme histogram has at most three positive types. With three, both count constraints must be tight. With two, at least one is tight and they must have distinct count on that coordinate. With one, both totals are multiples of 64. When just the J constraint is tight on two types, the mixing weight is integral and a multiple of four since the denominator is one or two. Thus N is a multiple of four in every extreme case and consequently an endpoint. The determinants for three types are 0, 1, 2 or 4 in absolute value. Degenerate triples are not extreme, and on all others the endpoint counts are integral. [certify.py](certify.py) enumerates the sectors and checks these arithmetic facts, with [hist.cpp](hist.cpp) evaluating every relevant choice of residue types in the sector. For an intermediate N, convexity bounds F by the chord of the two endpoint maxima. Indeed a decomposition into extreme histograms has prescribed total weight on each endpoint because the N coordinate is affine.

The scalar hinge estimates can use J as well. For a nonzero frequency h other than 8 use the same uniform colex factors F_r of [carried/low.md](../carried/low.md). At positions of the three classes divisible by four, odd, and two modulo four, the absolute cosines are bounded by 1, max(|cos(πh/8)|, |cos(3πh/8)|) and |cos(2πh/8)| respectively. The sum over both orientations of the products is an even-subset expansion with nonnegative coefficients. Hence replacing the cosines by these absolute bounds is valid, as is replacing J by the lower endpoint d and thus replacing some factors by their larger class bound. For h=8 keep the exact sign counts. Apply the scalar Fourier triangle bound with both colex lists and take the least of this and the old scalar upper bound on each knot. Combine with the new profile maxima using the signed-price comparison of [carried/low.md](../carried/low.md). Every old knot remains available. At N=64 and 24≤J<32, for example, the normalized hinge at 49 drops from about .650 to about .479.

The [coefficient list](pilot.json) is an input to the exact checker. Every price uses integer or rational arithmetic and the earlier directed cosine table. [The cross-check](verify_angles.log) covers representative sector prices.

### Charging the signed count

Subtract a nonnegative rate r times 128−N−2J before constructing the parity polynomial. For an eight-value band use the minimum of this expression, at J = min(d+7,128−N). Where no new price is used, the physical ceiling J≤128−N suffices. Maximize over all J ranges at each N and both high endpoints with their adjustment, then fit and exactly validate the same parity polynomial as before. Add r C(x) back before averaging. The polynomial plus this signed term still dominates the image-zero floor at all count pairs, using the lower high endpoint with image zero. Therefore the entire offer with this floor subtracted is nonnegative. Only after that subtraction discard unrelated restrictions and integrate the signed moments and r C(x) on the full raw extension. The ordinary-side group price remains nonnegative and uses its own prior.
