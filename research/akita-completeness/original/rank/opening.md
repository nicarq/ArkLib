# Pricing the final opening test for the 32-column rank result

For the root family of family.md, use the twelve coordinates of the L1 point read by openingEarly. Call the point regular if none of these is 0 or 1 and at least three of the first four generate the degree-four field over F. On regular points the joint mass of any rank failure for the 16 groups of 32 columns in windows.md is below **2^-148**. This includes the cost of the opening conditions of geom.md. No other pre-T₁ rank test is assumed on this family. The bound is on joint mass, with no division by the probability of regularity. The mass outside regularity is at most 30/q^4 by a union bound, since the proper subfield has q² elements. That last term requires different treatment for a 128-bit target.

Use the arithmetic checker opening.py. The geometry and earlier tests are in geom.py, windows.py and family.py. The proof uses the root T₀ auxiliary comparison of donor.md. As in family.md, all t=66,…,108 have complete raw grid inputs. Let P_t be the length-256 polynomial made from the last pair of components of their openings, with homogeneous degree 255. The following estimates also apply to the specifically indicated fixed rows where explicitly stated.

## A rank-r atom estimate for one opening

On the centered signed 32-bit grid a scalar decomposes into consecutive complete groups of 8^9 choices of its low nine digits, except for the two ends of the interval whose combined length is at most 8^9. Within a complete group the upper digits are fixed. Expose the group, exposing the entire word at an incomplete end. Thus except on an erasure of probability ≤1/32 per independent word, all nine lower digits are independent uniforms on a translate of {0,…,7}. This exposure is made for counting openings only.

Fix t in 66–108 and a coefficient i in [0,128). Use the columns 4≤j<252, so every affected word is internal to this row. The contributing raw plane is

    (8(256t+j−16768) + floor(i/16)) mod 11.

At least 202 choices of j give a plane below nine. For each such j split the sixteen h choices into two cubes on three generating point axes. Since the point is regular, the products of weights in each cube span the full degree-four field over F by the argument of family.md. Select in each cube two weights independent after projection to components 2 and 3. Thus for each i one has 404 disjoint pairs of raw digits furnishing bases of its two output coefficients before erasures. Use exactly this many pairs. Across i the raw digits are disjoint. The underlying scalar words can overlap.

For a fixed i any word supplies at most two of the 808 selected digits, by the spacing of eight planes and the eleven-plane groups, and matching h modulo 256. Let X count erased selected digits. By Cauchy–Schwarz, dividing occurrences of a doubled word between two lists, E[12^(X/2)] ≤ ((31+12)/32)^404. If fewer than 160 pairs remain intact then X>244. The union of bad choices over 43·128 locations is below 2^-250. On every other pattern, after fixing the other grid digits, each P_t is the sum of 160 independent random vectors of the form Bv with B invertible over F and v comprising 256 independent eight-valued digits, plus a translation. Choose these bases by a fixed order from the erasure labels. The same construction is independent across the 43 rows under this conditioning.

For every fixed rank-r linear map on P_t the maximum atom is ≤2^(-6r). Indeed by finite Fourier inversion, triangle inequality and Hölder with 160 factors, it suffices to bound the average of the 160th power of the modulus for a single such vector. Keep any r independent digit columns in the image of its invertible basis. The corresponding r frequency coordinates are jointly uniform, and the other characteristic factors have modulus ≤1. For a single digit the required average at even power n is

    [X^(7n/2)](1+X+⋯+X^7)^n / 8^n

because n/2 positive and negative draws have sums shorter than q. It is <2^-6 at n=160. This argument allows arbitrary offsets. At every finite nonzero projective value θ in the algebraic closure, the chance that P_t(θ)=0 is ≤2^-7. Compose evaluation with an F-linear functional nonzero on θ^i for all i<128, possible by the union of 128 proper hyperplanes. On each of the 160 bases, at least one digit coefficient per i is nonzero for this functional. Keep 512 independent digits and apply the same scalar Hölder calculation at n=512. This works uniformly for every finite θ≠0.

## Availability of nonzero opening rows

A nonzero P_t implies a nonzero odd big slot in the corresponding opening row, since recombining its eight digit planes recovers P_t. Any nonzero packed ordinary cell there is a unit. In all relevant slots of row 14 we may use t=90. Its failure costs ≤2^(-6·256). In band 3 this slot is beyond the support of D₁.

For rows 12 and 13 first verify the following fixed-point weight fact. In each of four sets of five column indices, the weights w(j,0) span dimension at least three except on total mass below 2^-188 on regular points. The first set is 64,66,68,72,80. The other three have first element v=0,2,4, then v+12 (use v+6 if v=4), v+24, v+48, v+96. Divide by the weight at the first element. Each successive ratio introduces a new highest toggled axis and uses its p/(1−p) or its inverse, with the other toggled axes lower. Thus the four ratios are jointly independent uniform nonzero extension values given the column axes avoid 0,1. These axes are independent of the low four point coordinates. A two-dimensional F-space containing 1 has q²−1 nonzero elements and there are q²+q+1 such spaces. A union bound gives the claim. Therefore in each set some weight has a nonzero projection to components 2,3.

For row 12, t=20,21,22,24,28 have singleton root responses at the first set of column indices, with h=0 for every occupied coefficient. All these t are available at once on the permitted odd positions of any indicated band for row 12. Hence at least one gives a nonzero P_t. For row 13 use t=52 and 53, both available in each tested window. Each row uses distinct unit-column masks at all positions in one of the three remaining sets of column indices. Choose a position with nonzero projected weight. Conditional on all other masks, the contribution of that mask is injective because its entries appear separately at i=0,2,…,126, multiplied by the same nonzero pair. The two rows use disjoint masks. The cost of both P_t vanishing is ≤2^-256. This is on the original independent root draws before any selection conditioning, as every root draw passes.

## Joint rank of D₁ and the opening products on the permitted odd slots

For one call of geom.md take U to be the set of t in [66,109) with 2t+1 in Ω. Write n=|U|, always ≥26. The following alternatives exhaust the calls. All union prices are computed in opening.py.

**No other output, or only row 14 on bands 0 and 1.** D₁ alone is onto on the indicated U if the P_t have no common projective root, by the coprime homogeneous proof in family.md. With one seed and the preceding atom bounds, the failure costs at most

    2^(-6·256) + 2·2^(-6n) + 255·2^(-7(n−1)).

The first term allows the seed to vanish, the second handles zero and infinity, and the last handles the remaining roots. If row 14 is needed in bands 0 and 1, the slots for t=90 in those bands give independent increments there. Correct the effect on D₁ with U, all in bands 2 and 3.

**Row 12 or 13.** Here n≥38. Consider a linear relation with dual α on the 511 formal D₁ outputs, and μ_a on each other product. For fixed α, at most one μ_a can work by testing on a nonzero slot guaranteed above, using the unit cell there. For band 2 this fixes one additional raw-row opening, which can be dropped from U. In band 3 choose t≥20 for row 12 or t=52 or 53 for row 13, so the slot lies beyond D₁. In bands 0 and 1 the D₁ coefficients used are fixed before the random rows. Thus, conditional on at most one row of U, all μ_a are determined by α and other fixed data. The case α=0 cannot yield a nonzero relation.

Apply the relation at every ordinary position of each of the eight degree-256 planes in each remaining odd big slot. Recombine the plane equations with powers of 16. If H(α) is the associated 256-square Hankel matrix, this prescribes H(α)P_t. Indeed the other multipliers in these slots concern only the fixed rows. For rank r>0, the chance is at most 2^(-6r(n−1)). The number of projective α of rank r is ≤4·2^(32(2r−1)) by tile.md. Sum the geometric series starting with r=1.

**Row 14 on bands 2 and 3.** Here at least 24 of U have t<96, and 12 have t≥96. At t=90 in the band-3 opening source the actual setup address lies beyond D₁. Thus μ₃ must vanish. If μ₂ vanishes as well use the preceding bound for α alone on n rows. Otherwise all twelve later rows prescribe H(α)P_t=0. On the earlier rows, both the D₁ input and the row-14 input see exactly the same eight digit planes. The latter is packed separately on each 128-word half. Thus recombination gives

    (H(α) + G(μ₂)) P_t = 0,

where G is the direct sum of two 128-square matrices taking raw digits x to the list μ₂(X^i·pack(x)), i=0,…,127. This is an exact scalar relation, using the repeated setup address.

If μ₂ uses h CRT factors, h=1 or 2, then G has rank 128h. Moreover the rank of H+G is at least max(|128h−r|,64h−12). To see the second lower bound, within each 128-square diagonal block take rows i=0,…,123 and columns j with j mod 64 <60. Subtract the (i+4,j) entry from the (i,j+4) entry. The Hankel part cancels, including across the off-diagonal blocks. In G, Stock.pack sends the input column j+4 to X times that for j on these positions. The difference is thus computed with multiplier X−X^4, a unit in both factors. Deleting four rows and eight columns costs at most twelve ranks per block. The displacement of the whole matrix therefore has rank at least 2(64h−12), and is the difference of two submatrices of H+G. This yields the stated bound.

Use the rank-r atom bounds on 24 and 12 independent rows respectively. Even after union over projective (α,μ₂) at cost at most 8·2^(32(64h+2r−1)), the saved exponent before the constant eight exceeds 6000 for each h and every 0≤r≤256. Here the count at r=0 simply normalizes μ₂. Summing all calls, restoring the T₀ density, and including geom.md gives the claim.
