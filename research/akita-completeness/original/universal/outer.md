# The opening quotient on a repeated input

Use [repeated.md](repeated.md) through its identical-packet hypotheses with E₀=0 and the parity unit. The calculations concern [the actual coefficient process](../Challenge.lean). The only role of the parity condition is the preceding lift. Let q=2³²−99. The ideal setup and the L1 evaluation point are independent before selection. The following is a way to restore the formal D₁ reading independently of the changes in [lift.md](lift.md) and [upper.md](upper.md). We retain its entire reduction. The projected upper coefficients use the first 255 positions of a padded 256-word record.

* Except for mass <2⁻¹⁵¹, one can restore all upper coefficients as well, allowing at most one 128-word chunk to be omitted, or both when both endpoints occur.
* The earlier test requiring a nonempty omission has mass <2⁻³³. The test for both chunks has mass <2⁻⁶¹. These are additional weighted cases, **not** probabilities to be added directly to a 128-bit target.

The last two tests can be taken to depend only on the fixed root request and passing tuple, the common T₀ reading t, and the fresh L1 point. In particular the bit and mask estimates of [upper.md](upper.md) are valid for every nonzero t after fixing these data. All numbers are checked by [outer.py](outer.py).

## Extra directions with a shared reading

For each j=75,…,84 and j=85,86,89,90,91,92 take Rⱼ−Rⱼ₊₁₁ from lift.md, with the same exterior corrections. They preserve the first witness, the sixty low and five zero T₁ products, both sums by residue modulo eleven separately on the two halves, and the formal product with Z₁. Indeed the first halves of the last 45 rows are cyclic or zero, row 65 is entirely cyclic in its second half and the suffix portion of row 109 vanishes at positions ≥195. In the sixty low rows cancellation takes place separately at distance 120 before any high coefficients are taken. The last two B₁ readings will be handled after D₁.

In the eight small slots of each large change take increments 16ˡuⱼ, l=0,…,7, with uⱼ of degree ≤255. This recombines the eight digits of each opening entry modulo q. Let Oₖ denote the polynomial of 256 words in half k mod 2 of the opening of X₁ row floor(k/2), and put Oₖ=0 when k≥220. The change in D₁ is the formal polynomial Σ uⱼ fⱼ with

    fⱼ = Oⱼ − Oⱼ₊₁₂₀ − Oⱼ₊₁₁ + Oⱼ₊₁₃₁.

The ten initial changes preserve both low B₁ readings. In the six extra changes, the second low slice still cancels at distance 120. The first low slice stops at large slot 216. Its uncompensated reading, up to sign, is Σ uⱼ bⱼ over the six extra j, with bⱼ the recombined 256-word chunk j+11−96 of T₁[12]. There are six **distinct** chunks. The source row of that product consists only of fixed Z₀ digits. It either vanishes identically, in which case the low reading is unaffected, or has a unit slot, in which case T₁[12] is uniform conditional on t. This uses the native correction beyond 1408. No fⱼ uses row 109. Thus given t and the point they are fixed, independently of these six uniform bⱼ. This is a marginal calculation before conditioning on the first witness.

## Preserving the low slice costs less than 2⁻¹⁵¹

Use homogeneous forms of degree 255 for fⱼ,bⱼ and degree 510 for their products. Exclude all ten initial fⱼ being zero as priced below. Write g₀ for their homogeneous gcd of degree at most 255. If requiring Σuⱼ bⱼ=0 shrinks the attainable D₁ image, there are a dual λ on D₁ and a nonzero dual μ on that low slice with

    Hλ fⱼ=0 on initial indices,
    Hλ fⱼ=Hμ bⱼ on extra indices, with the latter tuple nonzero.

Here Hλ is the 256 by 256 symmetric Hankel pairing (v,w) ↦ λ(vw). The first equations say that λ vanishes on all degree-510 multiples of g₀ by the [homogeneous span calculation](upper.md). In particular every Hλ fⱼ annihilates multiples of g₀ in degree 255.

For fixed μ of rank s the six right sides are uniform on six copies of its s-dimensional image. Their intersection with the possible left sides has dimension ≤s. To see this, choose a linear combination f of the extra fⱼ such that gcd(f,g₀) equals the joint gcd of those fⱼ with g₀. One may pass to the algebraic closure and avoid the finitely many cancellations at the roots. Taking this combination on the six left sides is injective on their joint image. If Hλ f=0 then λ annihilates all degree-510 multiples of that joint gcd by the same span argument, hence kills every extra contribution. The combination of the six right sides has rank at most s. Dimensions descend to the base field.

For s=1 the image line is evaluation at a projective point, including the possible endpoint at infinity. This follows directly from the rank-one Hankel recurrence. A nonzero intersection requires that point to be a root of g₀, allowing at most 255 projective choices. At ranks s=2,…,255 the [homogeneous Hankel count](../rank/tile.md) gives at most 4q^(2s−1) choices. At full rank use q⁵¹¹. The total is bounded by

    255 q⁻⁵ + Σ_{s=2}^{255} 4 q^(−3s−1) + q^(511−5·256).

This has more than 152 bits of decay. It uses no independence of D₁ after selecting the low slice or an L1 response. Return to the actual directions on the complement.

## Fifteen independent sets of equations

Drop j=86 from the fⱼ for an upper bound on the degree of their gcd. Among the remaining fifteen, the high terms Oⱼ₊₁₂₀ and Oⱼ₊₁₃₁ use the eleven interior X₁ phases at rows 97,…,107, or their repeat at 108, or zero. Number their 22 half-rows cyclically by k mod 22. The first eleven differences have disjoint endpoints covering all 22. The last four anchor four different pairs to zero. These fifteen edges form a forest, as checked by outer.py. Thus for independent formal high entries the fifteen difference constraints have full row rank at each of the 256 coefficient indices. The low terms are fixed by the input, query and passing root proposal.

To justify this rank on **raw digit variables**, use the four-dimensional endpoint field K of [Stock.openingEarly](../StockSource.lean). The displayed multiplication table there is the basis 1, ζ+ζ⁻¹, ζ²+ζ⁻², ζ³+ζ⁻³ for a primitive sixteenth root, of degree four by q mod 16. Let βₕ, 0≤h<16, be the four-axis multilinear weights at coordinates 0 through 3. For a coefficient i=16g+w with 0≤g<8 and 0≤w<16, the values feeding the eleven phases before their column weighting are

    Σₕ βₕ dₐ[256g+16w+h],     a=0,…,10.

The 256 column weights induce circular convolution of length eleven up to reversal and permutation. At an eleventh root ω its eigenvalue is the product over k=0,…,7 of

    1−p₁₁₊ₖ + p₁₁₊ₖ ω^(2^k).

It never vanishes. The trivial root gives one, and a nontrivial root has order eleven, absent from K since 11 does not divide q⁴−1. Thus this transform is invertible for **every** choice of these eight endpoints.

Each set of four indices h whose βₕ span K gives an invertible base-field change of variables on all four coordinates of all eleven outputs at i. In the eleven large digits dₐ, position 256g+16w+h is digit (8a+g) mod 11 of the field word at position

    256 floor((8a+g)/11)+16w+h

of t. This is a permutation of the digit positions when a,g vary. Each pair (w,h) therefore involves its own eight original field words. Digits in the same word are allowed to be dependent.

## How often the endpoint weights span

Outside probability 6/q⁶+1/q⁸ at least three of the four independent K endpoints lie outside the base field and at least one has degree four. Indeed exclude two coordinates in F_q and all four coordinates in the quadratic subfield. In this case the sixteen multilinear weights span K. Their span equals the span of all squarefree monomials of the four coordinates by multilinear expansion in both directions. Multiplication by a degree-four coordinate enlarges every nonzero proper subspace when adjoining both the old space and its multiple. If there are two such coordinates, start with a third nonbase coordinate. With just one such coordinate, two nonbase quadratic coordinates first span the quadratic subfield and its product with the degree-four coordinate completes K.

Except for a larger mass ≤4/q² the weights can be partitioned into **four disjoint bases**. Test the two disjoint pairs of axes. At a pair with endpoints α,β, the four weights span exactly when 1,α,β,αβ are independent. Given α outside F_q, failure forces β to equal a ratio of linear forms in α over F_q. There are at most q³ such ratios, counting projective denominators and including the constant case (invertible coefficient matrices give q³−q and constant ratios give q). For an individual pair, including Boolean axes and a base-field first coordinate, failure has probability <2/q. If any Boolean axis occurs it could make some of the four groups vanish, so also account for this explicitly. For example for each pair the nonspanning probability is ≤1/q+1/q³ and for all four coordinates the Boolean probability is ≤8/q⁴. Thus the probability of either both pairs failing or a Boolean coordinate is ≤4/q². A good pair with the other axes non-Boolean gives the four bases by fixing those two other bits independently.

## Pricing divisibility

Extend t to the centered 32-bit grid at cost ρ²⁰⁴⁸, ρ=2³²/q. Each word has ten independent uniform low radix-eight digits. Conditional on these, its top digit is an independent translate of a uniform four-letter variable. More precisely the translates can depend on the lows, while the four-letter variables may be taken independent across words and of all lows.

For a fixed projective divisor of degree d≤255, divisibility of all fifteen polynomials imposes rank 15d on the formal variables from one basis of h's. Indeed arbitrary 256-word polynomials are available and division leaves d independent linear constraints even at infinity. Let b be the rank of the columns belonging to the top digits, at most 512 since one basis uses 4·128 words. Project out this span before testing the low digits, giving at least 15d−b pivots. Conditional on the lows, the top digits cost another b pivots. The price is at most 2^512·8^(−15d). The same proof costs 2^512·8^(−2560) for all ten initial polynomials to vanish. With at most 2qᵈ projective degree-d divisors, summing from d=128 to 255 suffices for the large-gcd exception, including the case of an identically zero tuple via the initial test.

For smaller d use the four disjoint bases and the following concentration bound. If n is even and independent groups of raw words each give a surjective linear map on digit variables to k constraints, the probability of any prescribed sum is at most

    cₙᵏ,     cₙ = [x^(3n/2)](1+x+x²+x³)ⁿ / 4ⁿ.

Apply Fourier inversion over F_qᵏ and Hölder with n equal exponents. The average nth absolute power of each characteristic function is the probability that the sum of n/2 independent copies equals the sum of another n/2 copies. For that equation first project off the group's top-digit columns. Each independent low pivot has maximum n-fold atom at most cₙ, since a uniform eight-letter digit is the sum of a four-letter digit and an independent multiple of four. Condition on those low digits next. The independent four-letter top pivots have the same bound, whatever the translations. The central coefficient is maximal by symmetry and unimodality of interval convolutions. There is no wrap at these n. This proof works for any number of underlying columns per group, with no assumption of independence between digits of the same word.

For an endpoint root apply this with n=4 and k=15, or k=30 for both. For a monic factor of degree d<128 with nonzero constant, use

    n = 4 max(1, floor(16/d)),     k=15d.

For d≤16 split w into disjoint consecutive sets of d within each basis. Each supplies arbitrary values on d consecutive coefficients (use g=0 for the first component within each projected half). These alone span the residue space since X is a unit modulo the chosen factor. Other variables in the same group do not reduce the rank. For d>16 retain all w in each of the four groups. Sum qᵈ cₙ^(15d) over d=1,…,127. This is below 2⁻³⁵, and the total including both endpoint possibilities, the density and the four-basis failure is below 2⁻³³. The two-endpoint charge is below 2⁻⁶¹. All exceptional and weighted prices use [outer.py](outer.py).

On a nonexceptional leaf the formal span of the adjusted D₁ products contains every multiple of the selected gcd. For a smaller gcd use this same contained subspace. The reduced product modulo X²⁵⁶+1 is onto because the selected degree is ≤127 and both factors have degree 128. Apply the [upper-coefficient projection](upper.md) with size 256. This keeps the actual D₁ reduction, including its contribution to both compression layers, even on the branches which must omit some upper digit cells. No conclusion on later folds follows from this alone.
