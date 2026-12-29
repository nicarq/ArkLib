# Row 29 at small native rank, without a lift

Fix any nonzero native input of sign ranks a,b with **a+b≤8**, any ordinary query and a returned root tuple. Use the original setup of [StockSource](../StockSource.lean) and [StockFold](../StockFold.lean). Outside setup mass below **2⁻¹⁷⁶**, the six T₂ readings of X₂ row 29 in bands 4 through 9 jointly project freely, holding the full X₂ and the four low products of that row. This retains the earlier tables and arrival at L3. It is a single comparison without a nonce selection factor. The exceptions here are for fixed returned root data, independent of subsequent masks. The theorem makes no assertion for the four low products. Run [high29rank.py](high29rank.py), which also runs [bitline.py](bitline.py).

Use q=2³²−99. Put T=T₀, Y=(A₀, eight formal B₀ products, formal D₀), P₀=U[0,32), P=U[0,256) in big setup slots. Given T, the setup is uniform on an affine fiber. There Y is affine of rank d≤2047+9·511=6646. Given T,Y,P₀ the row s=X₁[109] and its product map Z=T₁[109] are fixed, meaning Z itself remains to be read. As in [strip29](strip29.md), positions J=[128,195) of s determine Y even before P₀ is held. Off J the row is known at T on [32,2560), with zero padding. Its positions B=[153,184) are the negative bits of the eight reduced B₀ readings, each position using every one of the 2048 words once. Each word occurs at 31 distinct bit levels, possibly different levels for different words. A short slot projects injectively on either degree-1024 sign as in [marginal](marginal.md).

## A pure-sign lower bound before reading Y

Use any one fixed active native packet g. Its eleven big slots in its B₀ slice start at 11(g mod 128). On a single big sign of rank k vary just these slots through T, with the other sign zero. Outside cost 2⁻³⁰⁰ the formal B₀ slice has rank at least

    L(k) = 480 for k≤5,   350 for k=6,7.

Indeed m=11−k whole sign slots can be projected freely, by elimination on this sign. On each such slot there are four free 256-word chunks paired with the next four by a fixed nonzero scalar ±ι, with ι²=−1. For a nonzero dual on the formal output, let r be the rank of its 256-square Hankel matrix. The equations in the digits of T[g] for this dual to annihilate the directions have rank ≥4mr on nontop digits alone. By transposition take the map sending a direction to the list of chunks acted upon by the Hankel matrix. On the m selected slots keep one chunk of each pair carrying nontop multiplier digits. This is possible since any eight consecutive planes include at most one top. On these selected coordinates the rank is 4mr by the free projection. All direction equations are fixed before T.

The single active packet is individually uniform. Put ρ=2³²/q. Allowing five choices for each top and using eight for each nontop, pivot elimination bounds the cost by ρ²⁰⁴⁸(5/4)²⁰⁴⁸ 2^(−12mr). By the homogeneous-form count in [tile](../rank/tile.md), there are at most 2q^(2r) duals of rank r. Thus the expected number of nonzero annihilators is bounded by

    ρ²⁰⁴⁸(5/4)²⁰⁴⁸ Σ_{r=1}^{256} 2·2^((64−12m)r).

Rank less than L(k) gives at least q^(512−L(k))−1 such annihilators. This gives the stated price even for k=7.

Consequently d≥max(L(a),L(b)). Call the input exterior if it has any active packet with g mod 128≥3. In that case choose such a packet and the lower bounds hold also through P₀ since its run avoids P₀. Otherwise on every high band the B₀ maps are zero, as all active runs end by slot 33. We budget four uses of the pure-sign estimate.

## Resolving the native constraints on the suffix

On each big sign let V be the native row span on [32,2560), let p be the dimension of its subspace supported on J, and let e be the dimension of the projection of that subspace to B. Write π for quotient by V. Use this sign if

    p<4  or  d>192p−512+7.

At least one sign is used by the bounds on d and a+b. The following estimates concern the prior marginal given T, before P₀.

* If e≤3, exclude even the possibility of matching s on B and off J simultaneously by an element of V. On B such values belong to a prescribed affine space of dimension e, so at most 2^(2048e) short binary arrays qualify. By [initial](initial.md), outside a common 2⁻¹¹³⁶ exception, one reduced B₀ slice is uniform through T. Each array costs at most (2/q)²⁵⁶ since it specifies 31 bits of each negative field word. The extra price is below 2⁻¹⁰⁰⁰.
* If e≥4, a match on all slots by V uses ≤e determining binary slots and p−e further determining short slots on J, by extending projected pivots. It thus permits ≤2^(6144p−4096e) arrays. Each determines Y. The price for any P₀ is ≤2^(6144p−4096e)q^(−d)<2⁻²⁵⁰ on a used sign.

Thus πs≠0 on each used sign. For p=0 make two more exclusions.

* If a raw active packet occurs in s[32,128), the probability that V can match s off J is below 2⁻⁴⁰⁰⁰. Indeed one fixed such packet contributes at least eight consecutive big slots. On those eight slots V permits at most 2^(6144·7) short arrays. Their 64 planes include at most six tops. Using the individual packet atom in [marginal](marginal.md), each costs at most ρ²⁰⁴⁸·2^(−(3·64−6)256).
* If d≥6557, the reduced B₀ collection has rank at least 2048−89 at fixed T, since these coordinates together with at most 6646−2048 other scalars determine Y. Extending the eight negative reduced slices to 32 bits each therefore costs ≤q⁸⁹ρ²⁰⁴⁸ against the uniform binary grid. On this grid B consists of 31 independent binary words of length 2048, up to negation. By [bitline](bitline.md) remove the mass on projective classes on B of size >2¹⁶⁷⁰, costing less than 2⁻¹¹⁰⁰.

## Incidences for Z

At fixed T take the directions preserving T and P₀. Let W be the dual span of Y there, of size ≤qᵈ. As in [peer29](peer29.md), use field trace pairings on big signs. A functional λ on the used signs of Z annihilates the directions through Y exactly when

    v=(λ₊π₊s, λ₋π₋s) ∈ W,

with unused components zero. Consider nonzero λ, thus v≠0. For a prescribed support of λ and fixed v, choose one active sign. Record e binary and p−e further determining short slots as above, costing at most 6144p−4096e bits. Given these and the fixed values off J, the projection π is injective on the resulting affine space of candidates. Its inverse applied to t times the given nonzero component of v, with t the reciprocal sign scalar of λ, either determines t uniquely or gives an affine line. On a line one varying slot is injective in t. If e≥4 its shortness costs at most 6144 further bits. If e≤3 a binary slot must vary, since otherwise t=0 on that line supplies the excluded simultaneous match on B and off J. The cost then is ≤2048 bits.

For p=0 and d≥6557 this last cost improves to 1670 bits. If a raw active packet occurs off J, no line is possible by the first additional exclusion. Otherwise s off J is zero on the working interval. The line passes through zero by p=0, so the possible values on B form part of one projective class, nonzero by the simultaneous match exclusion. Apply the second additional exclusion.

In all cases s on one sign determines Y and every active scalar of λ. The cost in bits for a fixed v is at most

    C(p) = 6144p + (1670 if p=0 and d≥6557 else 2048).

Count possible pairs Y,λ for some P₀. For two active signs use qᵈ choices of v and the smaller C. For a single active sign v must vanish on all opposite pure-sign directions through T,P₀. If exterior, the pure-sign estimate bounds its choices by q^(d−L(k)), with k the opposite native rank. Use qᵈ otherwise. Let M be the maximum among the applicable costs, taking C−32L(k) for a single active sign in the exterior case, C for a single sign otherwise and min C for two. Since ρ⁶⁶⁴⁶<2 the count is ≤3qᵈ 2^(M+1).

Put Δ=max(1,ceil((M+180)/32)), u the number of used signs, h=1024u−Δ+1. Rank below h on the used signs of Z gives at least q^Δ−1 annihilators. Divide the pair count by this and by qᵈ, using q^Δ−1≥2^(32Δ−1) in the checked range. Outside additional mass ≤3·2⁻¹⁷⁸ the product Z now has rank at least h given T,Y,P₀. No distribution of Y at prescribed P₀ is needed.

## The high bands

In a high band vary only H=[64j+4,64j+12) for j=4,…,9, subject to T,Y. This leaves P unchanged, so X₂ remains fixed by [strip29](strip29.md). The pulled-back constraint space on H has scalar dimension bounded by

    D = 1024(a+b−p₊−p₋) + min(d, 6646 if exterior else 2558).

Indeed each subspace supported on J disappears on H, and the additional Y cost through T obeys the stated bounds.

The intersection of this space with either pure small dual sign has dimension ≤D/2. To see this replace the A₀ upper product by the whole formal setup product with response multiplier. Its reduction is already determined by T by commutativity and Stock.response, so this replacement leaves the constraint kernel unchanged. On either pure small setup sign, every 128-word cell has the form (X⁶⁴±ι)w with deg w<64. The same factor thus comes out of every setup chunk of widths 256 and 2048 without crossing its boundary. It cancels on all formal products by polynomial injectivity, and on the native reductions since it is a unit modulo X²⁰⁴⁸+1. Consequently the constraints have equal rank on the two pure small setup spaces. Each rank is at least half their full combined rank. Restriction to the opposite setup sign therefore kills at most half the full constraint dimension.

The multiplier strip on H consists precisely of all 128 packed cells of Z. For a fixed nonzero output dual on both small signs, invert the multiplication pairing and unpack. At most D scalar pivots of the logical digits suffice, hence ≤2^(4D) possibilities. On just one small sign use the half-rank intersection and the logical pair inversion of [suffixrows](suffixrows.md), giving ≤2^(8D/2) possibilities as well. These lists depend only on T and the fixed data. Each array determines Z and costs at most q^(−h) on the preceding good leaves, before holding the rest of P. Thus failure in any of the six bands costs at most

    6(q¹²⁸+2q⁶⁴) 2^(4D) q^(−h).

The checker verifies 32h−4096−4D≥240. It suffices to try d at the right endpoints of the constant regimes for sign use and C, since D is nondecreasing within each. Adding all exceptions gives the claimed bound. On the final affine leaves the six changes supported on disjoint H can be used together. Earlier exclusions may be dropped when integrating the uniform upper comparison.
