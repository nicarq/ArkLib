# Counting the X₂ suffix and its contribution to the mask operator

Use [Stock.foldParts](../StockFold.lean) with Level.one. The first quotients in the suffix have lengths 32,128,64,16 ordinary cells. Compression uses two stages with outer degrees 128 and 64. Since the level degree is 2048, both stages have additional quotient cells. In global cell indices these are [30448,30464) and [30528,30536), as in [widelocal.md](widelocal.md). Thus the suffix has 264 packed radix-16 cells and 384 packed binary cells. Check [suffixcap.py](suffixcap.py) with ../l3 on PYTHONPATH. The per-cell physical energy bounds are 14336 and 224 respectively.

Write S(f) for the sum of squared evaluations of the actual input cells at odd frequency f of the 256th roots of unity. A bound of the form S(f)≤S₁(f)+S₂(f) can be used as follows. On each quartet f+64j, 0≤j<4, the squared operator norm of the mask-to-response map with squared output weights 1 on multiples of four and 2 elsewhere is bounded by

    2 max_j S₁(f+64j) + (7/4) Σ_j S₂(f+64j).

Indeed first Fourier-transform the input mask and the response by the unitary signed transform. Before the output weights, each frequency block maps the mask rows to response cells by the matrix of ordinary, unnormalized cell evaluations. Its product with its adjoint is bounded by S(f) times identity by the Frobenius bound. In this basis the squared weights are W=2I−11*/4 on each quartet with the four-entry ones vector. Sandwich the preceding upper bound by the positive square root of W. The S₁ part costs at most twice its maximum. For S₂ the resulting positive four-by-four scalar matrix, tensored by identity on the cells, has trace (7/4)Σ S₂ before tensoring. This proves the bound. It allows the two subsets to occur in the same mask row or share response addresses. No assertion of subadditivity of the actual squared operator norm is needed. It also applies to a map using just a subset of the cells.

For physical y=P x from any logical radix-16 cell, |xᵢ|≤8, the quartet sum satisfies

    Σ_j |y(ω^(f+64j))|² = 4 Σ_{r=0}^3 |Σ_{i≡r mod 4} yᵢ ω^(fi)|² ≤ 818745,

where ω=exp(πi/128). For each of the four separate inner sums, project onto the best of the directions pπ/128 up to sign. This keeps at least cos(π/128) of its magnitude. The projected absolute value is at most eight times the ℓ₁ norm after applying the packing transpose to those real cosine coefficients. The contributing logical indices have floor(i/4)≡r mod 4 by Stock.pack, giving disjoint groups. Each group's sum needs just 56 cosine terms before collecting signs, and the interval width per term is ≤11/P in l3/certificate.py units. The checker enumerates all phases for each group, all 32 odd quartet representatives and the bound after squaring. For binary cells use the simpler bound 14336 per single frequency from 64 times the energy.

Consequently one may add 389270238 to an operator bound obtained by the twice-maximum raw frequency rule of highraw.md for a suffix of this form. The same constant works for the suffix-only mask operator. With 128 additional arbitrary packed radix-16 cells the charge is 572669118. In the D block, the first four entire raw products are absent, so even allowing all of product 109 deterministically and using marginal.md for the other 105 gives

    E_D ≤ 105·687165 + 1835008 + 264·14336 + 384·224 ≤ 80300000.

The same bound follows with a joint aggregate allowance on the corresponding later products. All earlier density and exceptional prices remain unchanged. This calculation concerns only the operator and energy bounds in these estimates.
