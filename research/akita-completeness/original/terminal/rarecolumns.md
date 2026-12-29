# Three scalar bounds for the rare square removal

Use the assumptions, rates, 126 substituted means and remaining 174 T₂ readings of [singleopening.md](singleopening.md). This note supplies the diagonal and shift estimates in [onetrace.md](onetrace.md). It adds a bounded-event charge below 2⁻¹⁵⁰ on the same original law, plus a prospective clip charge included separately in that note. Run [rarecolumns.py](rarecolumns.py) and the shift checks in [rareprice.py](rareprice.py) through [onetrace.py](onetrace.py).

## Row energies

Use α=.99. For each row let Dⱼ bound all its physical response diagonals **before** the negative projection, at both detector multipliers, divided by α·10⁶. Use D=10.65 and D₂=24.6. Off the additional event we can take

    max Dⱼ ≤ D,       Σ Dⱼ² ≤ D₂².

The diagonal increases in each multiplier, so the rare detector suffices for both bounds. Use the already retained sums and individual residue deviations of [residuebound.md](residuebound.md) at this detector, and bound its total energies by 1.027 times the unweighted energies below. In the first six rows the low and middle energies before column weighting are bounded, respectively, by 970000 and 1885000 per row, and by 5355000 and 8265000 in total. Each of these fourteen tests costs at most exp(−109) before the same exp(.013) factor as in residuebound.md.

Indeed use the same L2 selection and 45-product comparison and the same five donor rows in that proof. All tests involve only the response. With n cells, conditional on parities the low squares have mean at most 22 and range at most 64. Use the independent positions and Hoeffding at total squared weight n(32+96·4). For the middle squares use the convexity argument of that proof with the positive weights wᵢ instead of the signed residue coefficients. Each column contributes at most expected(t) in [residuebound.py](residuebound.py) to the moment of its energy centered at 224·21.5 at rate 84t/224. The weights sum to 224, so the single-site rate after convexity is 84t. Every translated singleton set has total weight 56, giving the same mean singleton count 155/4. Use t=.00072 for individual rows and .00027 for the sum. There are at most 171 cells per digit per row. For shorter rows one can pad by the independent upper moment for extra cells, or use the same estimates with a zero contribution for each missing cell before centering.

Apply the formula 1.75 times energy plus residue deviation in residuebound.md. In the individual upper bound use also the deterministic high energy 171·224·64 and the three deviation bounds 90000, 370000 and 171·2688, all before multiplying by 1.027. For the sum, use 7820000 for the high energy and 3450000 for the total deviations, the latter already including the multiplier. To control the sum of squares, multiply that sum by D.

On the last six rows use just twice the physical energy times 1.027. Use all 240 opening and 192 binary cells at deterministic limits 224·64 and 224, respectively. For each of the 126 substituted means take 56 per cell. The checker counts the retained cells directly from [outerbands.md](../universal/outerbands.md). Bound the unweighted energy of these retained cells separately on each row by the same seven-list comparison as in residuebound.md. At rate t and cell count n the log moment centered at n·224·21.5 is bounded by

    (n/7) [32 g(7t)+96 g(14t)],
    g(y)=log avg_{−8≤i<8} exp(y(i²−21.5)).

A zero cell only decreases the uncentered bound. The six rates and thresholds in physical() of rarecolumns.py give exp(−109) per row before the 1.001 factor. The total of these and the fourteen response charges is below 2⁻¹⁵⁰. These are original-path tests using the same earlier exclusions, weak lift and selection comparisons as residuebound.md. The image tests involve only the retained readings, and the response tests none of the images. They can be dropped on each marginal after the mask bound. No comparison asserts independence of a retained reading given the other six lists.

## A coherent diagonal

All operators below use the ordinary physical inner product on masks. Work in complex dimension 768 by the signed shift through 64. The real trace is twice the complex trace. For an output logical cell write h for the transpose of [Stock.pack](../StockSource.lean) applied to the vector of powers of ξ=exp(πi/128). Then hₖ₊₆₄=i hₖ for k<64. The checker implements the transpose by listing each additive term, using ξ¹²⁸=−1 for the negative ones.

Divide the odd harmonics congruent to 1 modulo 4 into 16 groups of four, frequencies 1+4b+64j with 0≤b<16 and 0≤j<4. The unitary complex coordinate of a real cell y at one such frequency f is Σᵢ yᵢ ξ^{fi}/8. The physical output weight 2−1{4 divides i} thus has one block G=2I−𝟙𝟙*/4 per group. The unprojected response Gram with any scalar column multipliers respects these groups by negacyclic convolution. The normalized coherent functional of a single output cell is hᵀy/8. On group b its coefficient vector has entries

    a_f=Σᵢ hᵢ ξ^{−fi}/128.

The squared dual norm of this restriction is κ_b=Σ|a_f|²/2+|Σa_f|²/8 by inversion of G. The normalized functional on the full output averages these evaluations with divisor √512. By interval cosines of [certificate.py](../l3/certificate.py), harmonics() checks for s_b=√(κ_b/(1−.181κ_b)) that

    max s_b ≤ 1.031,     Σ s_b ≤ 2.072,     Σ s_b² ≤ 1.083²,
    |Σᵢ hᵢ|² ≥ .89·64·224.

Write Y₁, Y′ and Y₀ as in onetrace.md, for the corrected response Grams of [outerplane.md](outerplane.md) scaled by 1/(α·10⁶). They use, respectively, the moderate parameters, the moderate μ at the rare detector rate, and the rare parameters. Set N=Y′−Y₀. Use A for the moderate complex Frobenius cap, q for an upper bound on the rare plane coefficient and v for an upper bound on both contrast coefficients. Then

    max diag N ≤ z,
    z=(.29·2.072/16) [2.072D+1.083A+(1.031/4)(.205·1.366q+v/3)].

To see this, fix a physical unit site e in one row and write e_b for its projections on the groups. Each has squared norm 1/16. In any group the weighted coherent functional with column weights ℓ at the rare rate has squared dual norm at most 1.027κ_b against the ℓ-weighted output. The coefficient of this squared functional in N is at most .454−.176 by the correction formula. The one subtracted in Y′ is at most .176. Since .176·1.027<.181, the triangle inequality followed by Y′≤(1+r)Y₁ gives

    √(e*N e) ≤ √.29 Σ_b s_b √(e_b*Y₁ e_b).

Here (.454−.176)·1.027·(1+r)<.29 with r=.0066. Use weighted Cauchy. In 16 e_b*Y₁ e_b the diagonal contributes at most D, and the off-diagonal residual contributes at most the Frobenius norm of its compression to that group. These norms have sum of squares at most A². Only group zero sees U and Q. The unit site's squared projections on them are at most .205/64 and 1/(3·64), respectively, from the row amplitudes in [roleprice.md](roleprice.md). Use q₁≤1.366q. This proves the bound.

## The linear term of the raw score

Use this adjustment only on profile 0 at pricing steps j≥55. Keep the notation of [unmarked.md](unmarked.md). Write g for 1/2 at all logical positions outside M and zero on M. In [coherent.md](coherent.md) retain exactly the same rounding variable J and residue prices. The exterior linear remainder z′ now goes into the square by

    (z′)²+z′ ≤ (z′+1/2)².

The passage clip for that square can use 711 since its Gaussian rate changes from (271/270)φ/w to φ/w, so both its variance and its translated mean are covered by the old calculation. The donor-linear part in the Gaussian is unchanged at fixed argument. The hash expansion of J has no new translation. In the notation of the two coefficient formulas in unmarked.md put

    l=φ,    v=l·(85/4)·3234/w,
    h=max [l/(1−2v)+1.01c],    d=max [l(1+v/(1−2v))+c].

Take the same c and the same two choices of w as there. Before adding g the translated donor mean in the second moment of J is a vector b. Bound its norm squared by 1.01‖b+g‖²+101‖g‖², restricted to that column. The variance term needs no change. This explains the two maxima and a charge 101(max c)‖g‖². On M use the low calculation of [actualprice.md](actualprice.md) at ε=h/φ−1. Its proof uses the same available coherent saving since g vanishes on M.

With Qμ=I−μΠ, the identity

    ‖Qμ z°+g‖²+μ(1−μ)‖Πz°‖²
      = ⟨z°+g,Qμ(z°+g)⟩+μ‖Πg‖²

leaves the raw coefficient h on the right. The correction when integrating the 64 products can use the original determinant price at t and internal column weights at t₀ by [maskpower.md](maskpower.md). Write Q* for the corrected output form at t₀ and B for the response map at all 126 means. The constant costs at most 1.04h‖g‖² since the average of ℓ−1 is at most .027, the projection of ℓg has norm at least that of g's projection and 1.027+.454(1−1/1.013)<1.04. Also

    ⟨g,Q*g⟩ ≤ ‖g‖² (1.027−.454·.89·496/(1.013·512)) = H,

by the last harmonic check. Use the same decomposition at the final rate t as in actualprice.md. Place both the linear term 2h⟨g,Q*Bc⟩ and the correction (h−t/10⁶)⟨Bc,Q*Bc⟩ entirely in the ordinary mask factor of weight αu. At that stage one has dropped all label restrictions as in unmarked.md. The other terms and the plane and contrast clips are even in the full tuple c, whose prospective distribution is invariant under simultaneous sign reversal. Use cosh(x)≤exp(x²/2) and Cauchy for Q*. This replaces the quadratic coefficient by at most h(1+2hH/(αu)). The checker uses αu≥.88 and verifies that the original common raw coefficient already suffices. Thus the same t, the same detector rate t₀ and the same scalar trace interpolations apply. No invariance after selection is required.

The function shifted() deducts the full old 114688·(135/2)φ and the difference between the old and new donor determinant prices, adding the two constant costs above. In shifted_delta() the low cost uses h, while the two original missing-column deductions and the earlier change of scalar price still use their original coefficient. The correction deduct(h)−deduct(old) restores precisely these original deductions.
