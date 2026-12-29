# Row 14 through a pinned setup

Use the original setup, any fixed input, ordinary query and returned root proposal from StockSource.lean and StockFold.lean. All zero-based intervals below are half open. Before setup choose h≥1 distinct X₁ rows among 66,…,95. In each take every aligned group of eleven width-256 radix-eight planes wholly within that row. Such a group represents 256 scalar T₀ words. Let X be the entire list of these words. Let A be the remaining T₀ words needed in X₁[65:96], with each word recorded just once. Write r for the scalar rank deficiency of X at fixed A, i.e.

    r = |X| - rank(A,X) + rank(A).

These are linear maps of the original setup. Suppose

    1.372 r ≤ 1302.912 h − 1180.

Then each consecutive half of 64 field words of each of the ten T₂ products of X₂ row 14 has a uniform upper comparison, separately, on a common submeasure outside mass below 2⁻¹⁴⁵. This means domination on nonnegative tests by the uniform field law before the usual grid injection. It allows the original stopping indicators by dropping them, since none of the L1 and L2 masks is used in row 14. The halves need not be mutually independent. This meets the half hypothesis of universal/vectorprice.md for ten additional secondary positions, using its existing HALF prices and cutoff costs. No nonzero request or exterior freedom test is imposed. This replaces a separate hypothesis on the availability of these half products under a check on the input. It does not prove that check for every input or pay the remaining joint score. [Interpolation](interpolation.md) and [three allowed omissions](threeomit.md) give alternatives for the full products.

For h=1 the condition permits r≤89. In particular just one interior opening row with its full donor groups independent through the other readings works. For h=30 one can lose 27,629 scalar ranks. T₀[0:710] onto suffices regardless of the other native rows or the location of the 710 packet pivots. For example, those 710 native readings can be the first 710 big setup entries themselves, obtained by the single 128-power coefficients as in universal/damaged.md. All ten setup bands are then determined by those native readings.

## Character calculation

Condition on the independent L1 point. Each chosen opening is 128 values in E of size Q=q⁴, or 512 prime field words, q=2³²−99. Its 32 packed cells are obtained from 4096 logical radix-16 digits by an invertible linear packing over the prime field. Let O be the list of h openings before digit extraction, n=4096h. Write s(o) for the n logical digits for any candidate o. Its coordinates have at most 16 values each, and s is injective. The other X₂[14] cells are fixed at A and the point, including the fixed opening at 64 and the mixed one at 65.

Fix one band. Let S be its setup dual space supported on the 32h cells of the chosen openings. For a nonzero character λ of either half the multiplier pullback on the chosen cells is an isomorphism L from n logical entries to S. Indeed its polynomial supported on one half is a unit in the degree-128 ring, since each CRT factor has degree 64 and a monomial is a unit. Apply the perfect pairing on each cell and invert the packing. In particular S does not depend on λ. The remaining pullback L₀(A) is fixed at A. The target coefficient is the sum over o of the expectations of

    1_{O=o} χ(⟨L(s(o))+L₀(A),U⟩),

where U is the setup and χ is the prime field character. Invert the indicator over opening frequencies ξ with prefactor q^(−n/8). Use linear coordinates A,X and independent complementary coordinates for U, allowing dependencies within A,X.

## Two bases and translations

Write Φ for the map from word coefficients to functionals on the setup kernel through A, given by the X reading. Write R=ker Φ of dimension r, and W=Φ⁻¹(S restricted to that kernel). Thus R⊂W, dim W≤n+r. Choose a set H of X positions to fix as follows. On the other positions J the restrictions W',R' admit disjoint column bases P,Q' respectively, and

    |H|+|P|+|Q'| ≤ dim W + dim R ≤ n+2r.

Indeed choose J minimizing |X∖J|+rank W[J]+rank R[J]. For any I⊂J one then has |J∖I|+rank W[I]+rank R[I]≥rank W[J]+rank R[J]. Apply matroid union on J to the two column matroids, using the same shortest exchange proof as universal/matroid.md with the span test for each of the two matrices separately. The value at J is no larger than at all positions. In particular all these choices depend only on the input, row set and band, not on ξ, λ, the point or the setup values.

Now hold A and X[H], writing a for these linear observations. The law of X[J] is uniform on a translate of the common kernel of R'. This follows by extending vectors by zeros on H. The setup on the remaining kernel through all native words is uniform. For fixed a a candidate contributes only when L(s(o))+L₀(A) annihilates that last kernel. Its restriction through a is then represented by a coset of R' in the J coefficients. Differences between candidates give elements of W' modulo R', by first representing them through A and then dropping H. Group candidates into classes by equality of L(s(o)) on the kernel through a. The partition is fixed before a, since this kernel is fixed. In each contributing class use a common representative w on J of the full target functional through a.

For an individual word x let f_i(t) be the normalized uniform expectation of χ of its ξ-weighted opening contribution plus tx. Then Σ_t |f_i(t)|²=1. Expanding the affine constraints on X[J] by orthogonality gives a sum over v∈w+R' of products of the f_i(v_i), times phases of modulus one. There is no density prefactor, since the normalization of the constraint sum cancels the affine density. All terms of O from a are common translations. The modulus of the candidate sum in a class C is multiplied by

    B_C(a)= |Σ_{o∈C} χ(−⟨ξ,o⟩ + ⟨L(s(o))−L(s(o_C)),U⟩)|,

with any fixed o_C in that class. This expression depends only on a. Its mean square over a is |C|, since distinct differences are distinct setup functionals and the unrestricted setup is uniform.

Bound all words outside P,Q' by factors uniform in their modulation, as below. Apply Cauchy–Schwarz on the remaining sum over contributing classes and v. The squared product on P sums to ≤1 since v ranges without repetition in one translate of W' and the P projection is injective. For each class the squared product on Q' sums to one since projection there is bijective on w+R'. The other factor is thus at most (Σ_C B_C(a)²)^(1/2). Averaging over a and including all classes gives q^(n/16). Including the original inversion prefactor saves q^(n/16) in the denominator. This use of orthogonality is before any passage restriction.

## Adjacent digit estimate

For one uniform word write α_j for the phase coefficient of its j-th radix-eight letter divided by q, before the modulation. Adding the linear phase tx changes these coefficients by 8^j t/q modulo one. Thus the quantities θ_j=8α_j−α_{j+1} are unchanged modulo one. Set

    g_c(y)=1−c sin²(πy),    C=7/54,
    c_j=C(1−8^(j−8)/(1−C)^(7−j)) for j=0,…,7,

and c_8=c_9=c_10=0. Then for every t

    |f_i(t)| ≤ (1+500/q) ∏_{j=0}^7 g_{c_j}(θ_j).

To see this, first use the centered 32-bit grid extending the q representatives. For a contiguous free prefix of independent lower letters with modulated frequencies y_j, the modulus is the product of |D₈(y_j)| where D₈ is the normalized eight-term Dirichlet kernel. This is at most the product of g_C(8y_j−y_{j+1}) over internal edges of the prefix. Indeed at distance u≤1/8 from an integer, the three cosine factors at u,2u,4u give |D₈|≤exp(−21π²u²/2). Over any run of such letters the sum of squared distances of the edge expressions is at most 81 times the sum of u². Also g_C(z)≥exp(−Cπ²‖z‖²), because −log(1−C sin²x)≤Cx² on [0,π/2], by differentiation using sin x≤x and cos x≤1−C sin²x. Each remaining letter has |D₈|≤1/(8 sin(π/8))<(1−C)², paying for both neighboring edges. Unused edges can always be dropped.

On the full grid the low ten letters are independent. Expose them from position nine down through the first nonzero and expose the translated four-way top, as in terminal/raw.md. The sign fixing the top is known. The free prefix remains independent, with probability 8^(j−8) that edge j≤7 is unavailable. Write G_j=g_C(θ_j). The expected prefix product equals

    ∏ G_j + Σ_j 8^(j−8)(1−G_j) ∏_{k<j} G_k.

Increasing the G_j from right to left to g_{c_j} pays each term, since every later factor is at least 1−C. Finally the 99 missing representatives cost at most 99/q additively besides density 2³²/q, and (1−C)^8>1/4. The product of the per-word factors over fewer than 1,470,000 words is below two.

## Frequencies and the point

In a chosen opening write its E frequencies by trace pairing as ξ_{16j+u}, 0≤j<8 and 0≤u<16. At column b and low position l, Stock.openingEarly weights the digit for this index by the multilinear weight w_{b,l} of the twelve coordinates. For j<7 and d=(8(256t+b−16768)+j) mod 11 in [0,8), this digit and the next are adjacent letters of the same scalar word. Here t denotes the X₁ row. Use just these edges, whose argument in the bound above is

    Tr(w_{b,l}(8ξ_{16j+u}−ξ_{16(j+1)+u}))/q.

Drop any edge without a complete group in X or whose word was used in H,P,Q'. There are at most 512h+n+2r such missing words, counting two possible boundary groups per row. In each word at most seven such edges are used, since the eight adjacent edges start once in every residue modulo eight and residue seven is omitted. The 112 residual E frequencies per row together with its final 16 E frequencies give invertible coordinates. Thus the Fourier sum after applying the word bounds is

    ≤ 2 q^(−n/16) 2^(2048h) ∏_a (1+Z_a),

where a indexes the 112h residuals and Z_a is the sum over nonzero E frequencies of the product of its available g factors. Check the nonnegative argument on the right before averaging the point.

Discard points with two Boolean axes at cost ≤4 binom(12,2)/Q². With none or one, omit the fixed Boolean axis and absorb the common nonzero weight factor into each frequency. The remaining ratios are uniform in E* except −1, costing density ≤((Q−1)/(Q−2))¹². For a binary tree of the remaining weights let M(k,p) bound the k-th moment of the normalized nonzero-frequency mean of the product of g^p. At a leaf of parameter c use

    (Σ_{j=0}^p binom(p,j)(1−c)^(p−j)c^j binom(2j,j)/4^j)^k.

Indeed g=(1−c)+c cos² and the trace is uniform over all E; removing frequency zero decreases this mean. For two subtrees A,B use

    M(k,p) = √(M_A(2k,p) M_B(2k,p))
             + binom(k,2) 2⁻¹²⁷ √(M_A(k−1,2p) M_B(k−1,2p)),

omitting the second term for k=1. To verify this refinement of terminal/opening.md, at fixed earlier ratios write Z=avg_x f(x)g(rx), with f,g the two subtree products at power p, and r the new independent ratio. Let A₂,B₂ be the averages of f²,g². Both Z and its mean are ≤√(A₂B₂). Its variance is at most Q min(A₂,B₂)/(Q−1)² by the Gauss-sum calculation there and Parseval on the other function, since both products are characteristic functions. Taylor expansion then gives the stated second term using min(A₂,B₂)≤√(A₂B₂). Average with Cauchy even when the subtrees share earlier ratios.

Before missing words, openingband.py checks M(1,1)≤2^(−265.5) and ≤2^(−139.5) respectively. Deleting one leaf from this calculation, meaning changing c to zero, costs at most 2^.098 in M(1,1). Indeed at height j the multiplier in M(k,p) is at most 2^(.098 kp/2^j), by induction on the recurrence using (1−C/2)^p as a lower bound for the leaf mean. For the check use the uncapped recurrence or cap at one, which preserves this ratio inequality.

Write d_a for the number of deleted leaves of residual a. For each band use Markov on the average over a of (1+Z_a)2^(−.098d_a), with cutoff 2^15. Since the part without Z is at most one, a cutoff T for the full average uses denominator T−1 on the weighted Z expectation. This also applies to the revised values of T in [interpolation](interpolation.md) and [the three-packet case](threeomit.md). The arithmetic with the two point cases, union over ten bands and Boolean charge costs <.9·2⁻¹⁴⁶. No choice depends on the half or its character. By geometric mean on all other points the product is at most

    2^(112h·15 + .686(512h+n+2r)).

Consequently each nonzero half-character costs at most 4·2⁻¹¹⁸⁰ by the stated condition, including the q versus 2³² discrepancy. Parseval and Cauchy give variation at most 2·2^(1024−1180) per half. Sum over twenty and trim each excess on the same original law as in universal/residue29.md. This proves the claimed common price. Run python3 -B openingband.py here.

## Full products and sparse alternatives

If 1.372 r ≤ 1302.912 h − 2204, each of the ten whole products, separately, has this comparison on the very same good point set. A full character can involve only one of the two small field factors. Keep the larger S and the same bases. The map L then need not be a linear isomorphism, but it remains injective on the actual short candidate arrays. Indeed two distinct arrays differ on a packed cell whose coefficients have magnitude ≤32. Projection to either small sign cannot vanish there, by the sum-of-squares test of universal/grouped.md. The difference is a unit. Candidate orthogonality only used this injectivity. The resulting character bound is 4·2⁻²²⁰⁴, giving the same individual variation bound after the larger Parseval factor 2²⁰⁴⁸. Use that estimate instead of both half estimates for this product.

For arbitrary ranks, let a₊,a₋ be the native ranks on T₀[0:710] over the two big signs. At least max(0,10−min(a₊,a₋)) bands always have each half free when the multiplier is nonzero. Choose a cheaper sign and drop every band whose deletion decreases its rank. At most its rank many bands are dropped, by the disjoint support of the associated row combinations. Holding all native readings in this list including partial endpoints, the surviving band permits arbitrary variations on this big setup sign with changes on the same sign off the band. For a nonzero half-character, vanishing on these variations would put its pullback in the opposite pure big sign. In each big setup slot this pairs the first eight small cells with the next eight by a fixed factor ±ι. Inverting the small character multiplication, common to all sixteen cells, would therefore pair the packed multiplier cells by ±ι. This is impossible on a nonzero short multiplier by the same integer sum-of-squares argument. If the multiplier vanishes, keep zero for upper energy tests. No joint statement across surviving bands is needed.

## Charging secondary positions

For the two scores of universal/vectorprice.md use 1.372 r ≤ 1224.512 h − 1180 and the slightly larger point cutoff 53000 < 2^15.7 to save point mass. Then any subset of these ten images can instead use the HALF table and the half charge 710. Include the L1 point failure in O of DrawLaw.third_of_scores. The other half comparisons cost 20·2·2⁻¹⁵⁶ in total variation plus 20·256·η⁶⁴·2⁻¹⁶⁶ for the eight-plane histogram and subset tests, with η=2³²/q. Charge these in E. The checker adds the original vectorprice costs and verifies O<.004·2⁻¹³⁶ and E<.005·2⁻¹³⁶. These are unrestricted predicates of the fresh draw and before-opening state in DrawLaw. No new primary list or change of P is needed. The remaining ordinary score tail is unpaid.
