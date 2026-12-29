# The low digit without any conditional donors

Take the L₂ response and the decomposition in [earlier.md](../l3/earlier.md). For a column j<1024 suppose that five cells of X₂ there, in different rows, have a **marginal** comparison by independent uniform packed radix-16 digits. Require this only after dropping reach, on a good submeasure of the original earlier law, at density ≤1.01. The other 25 cells can be arbitrary functions of these five or of shared randomness. The comparison may use different rows for each j. It is enough to fix their indices on earlier conditioning leaves before using their comparison. No conditional uniformity given any other cell is required.

For each such j the low digit energy Σᵢ wᵢ d₀(xⱼᵢ)² is below 11700 except for joint mass less than 1.01²(2⁻¹⁶²+2⁻¹⁶³), plus the original marginal comparison exception. In particular this holds for **all** columns simultaneously at total cost below 2⁻¹⁵¹ for the five classes of [phase10.md](phase10.md), including an arbitrary repeated nonzero block. Indeed the cells from rows 24 through 28 there use five different interior phases at each j. On the common good native event these readings are independent uniforms, and (2³²/q)^(5·2048)<1.01 pays the digit substitution. Another sufficient check at fixed j is just rank five on a single large sign for the five T₁ multipliers supplying cells, on directions keeping these multipliers fixed and uniform before the five readings. Hold the other sign fixed on a product of affine sign fibers. Each raw cell lies entirely inside a single coefficient half, which is an invertible scalar-linear image of that one sign. Apply this criterion for example to the fixed rows feeding X₂[16:23].

## Collision comparison for a single column

At fixed X₂ use the [single prospective mask law](../l3/earlier.md), paying at most 1.01. Keep just the five indicated masks random. The remaining masks supply an arbitrary translation. Work in R=(ℤ/16)[X]/(X¹²⁸+1). For the distribution μ of the sum of the five products, let ν be the distribution obtained by retaining its parity vector and filling all remaining bits uniformly. Write U for the uniform law on R. In normalized Fourier notation with coefficients E_μ χ_λ, the squared L²(U) distance of the two densities is

    D = Σ_{λ∉8R} |E_μ χ_λ|².

Indeed ν is convolution with the uniform law of 2R. Translation does not change D. We claim E_grid D < 2⁻¹³² for the five independent input grids. This is a statement only about the five multipliers, so it may be transferred through the marginal comparison.

Write π=X+1. The ring is a chain of ideals πᵃR, of size 2^(512−a) for 0≤a≤512. To see this, modulo 2 the defining relation is π¹²⁸=0, so π is nilpotent and an element nonzero modulo π is a unit. The binomial relation gives π¹²⁸=2 times a unit, since the constant term of (π−1)¹²⁸+1 is 2 and all intermediate coefficients are even. Factoring off π thus gives the chain, whose successive indices are at most two and hence exactly two by cardinality. Use valuation 512 for zero.

For a single row draw independent stock mask copies c,c′ and set d=(c−c′)(X⁻¹), implementing the adjoint for the coefficient dot product. Since a raw digit is uniform modulo 16, character orthogonality gives

    E_grid D = E_{five differences} #{ λ∉8R : λdᵢ∈K for every i },
    K = ker(Pᵀ),    |K|=2⁴⁸.

By [Stock.pack](../StockSource.lean), P is a permutation of 32 singletons and 48 two-by-two blocks of determinant ±2 with unit entries. Thus K lies in 8R and has the stated size.

Let B(b) bound the probability d mod 2 lies in any fixed binary subspace of dimension ≤b. Take

    B(b)=min(1, 2⁻¹⁹⁶ Σ_{j=0,…,min(b,62)} binom(b,j) binom(k,k/2) binom(128−k,31−k/2)),   k=2⌈j/2⌉.

For a specified difference of even weight k the last two binomials count all pairs of weight-31 supports producing it, an upper bound for the colex prefix. Odd weights have probability zero. The pair counts decrease with even k. Choose an information set for the even-weight subspace inside the tested subspace. Project its elements injectively to at most b coordinates. For projected weight j use the pair count at 2⌈j/2⌉, since the original weight is even and at least j.

Let a be the minimum valuation of the five differences. For a<128 designate one such difference in five ways. Valuation ≥a implies reduction mod 2 in a space of dimension 128−a. For a fixed designated difference at most 2^(a+48) characters survive by the kernel size. For each such λ the other four independent differences must each belong, modulo 2, to a subspace of dimension at most min(48,128−a). Indeed multiplication by λ has kernel contained in 2R since λ∉8R. Thus the preimage of K has at most 2⁴⁸ distinct reductions modulo 2. Intersect with the valuation restriction. The contribution is bounded by

    5 Σ_{a<128} 2^(a+48) B(128−a) B(min(48,128−a))⁴.

For 128≤a<256 all five pairs have identical supports, costing 2⁻⁴⁹⁰, and at most 2^(255+48) characters survive. For a≥256 the differences are zero mod 4 and hence zero as integers. This costs 2⁻⁶⁴⁵ for the five pairs and allows at most 2⁵¹² characters. The sum is less than 2⁻¹³².

## Tail

For any translation, the comparison ν has energy-tail probability at most 2⁻¹⁶² by the exponential moment at base 1.035, maximizing the one-coordinate moment over the two parities. Under U the bound at base 1.046 is 2⁻¹⁹⁴. By Cauchy the actual probability is thus at most 2⁻¹⁶²+√(2⁻¹⁹⁴ D), regardless of the translation. Now use marginal comparison and Jensen on the grid, giving the claimed bound. [residue.py](residue.py) checks the constants by exact arithmetic.

This prices only one of the three response planes. It does not establish a joint comparison for different columns, nor the required complete L3 admission bound.

## Pair estimate with nine marginal rows

For each j<512 suppose the **pairs** of cells j,j+512 on nine rows have a joint packed-grid marginal at density ≤1.01. This holds for the eight-shift and twelve-shift cases of [fpacket.md](fpacket.md), for instance. The squared low-digit energy of the two cells together is below **19400**, except for total mass less than 2⁻¹⁵¹ over 512 columns, including the 2⁻¹⁵⁵ loss in that application. As before, the other rows may be arbitrary dependent translations.

Use the same comparison on R². A surviving frequency has at least one component outside 8R. The two tests for each mask difference use **the same** d, since the two cell positions share their fresh proposal. For a<128 the designated difference leaves at most 2^(2(a+48)) frequency pairs. A single component outside 8R suffices for the subspace count on each remaining difference. The other two cases also square just the number of frequencies. The discrepancy expectation is bounded by

    9 Σ_{a<128} 2^(2(a+48)) B(128−a) B(min(48,128−a))⁸
      + 2^(606−9·98) + 2^(1024−9·129) < 2⁻¹³⁶.

Conditional on arbitrary parity, the product moment at base 1.0232 bounds the comparison tail by 2⁻¹⁶¹. Under U² the bound at base 1.0282 is 2⁻¹⁹⁴. Transfer via Cauchy exactly as before. This test involves only low digits and does not imply a uniform law for the higher digits.
