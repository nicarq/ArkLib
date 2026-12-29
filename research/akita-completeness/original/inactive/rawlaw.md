# A raw input to the second fold

Use the [prospective mask bound](../universal/direction.md) at a fixed request and query. Each H below is ‖C(x)ᵀ√W G‖² for a packed L2 input cell x, with an independent standard Gaussian G, negacyclic multiplication C and weights W=(1,2,2,2) repeated. D is the actual packed low digit energy of the full prospective L2 response at that position. We bound **‖D−4816‖ₖ**, allowing the other rows to depend on all the source data. These are unnormalized moments. Only the L2 proposal must be fresh.

**Which hypothesis does this eliminate?** When just one X₁ row contributes at a column c and its contents are an ordinary raw T₀ slot, both response cells from c can be used for the middle estimate on the zero-high event, and the low cell also gives a realized D estimate. No fresh T₁ product or rank assumption is required. This covers all active raw slots of [the two-block branch](pairgap.md), even when one of the eight digit planes is a top plane. It does not assert the same bounds in the presence of arbitrary additional X₁ rows in c.

Alternatively take x directly from a uniform block of 128 field words at any one radix-16 plane. Use the direct entries in the table. In that case the mask exclusion below is unnecessary. The rows of the table follow from [rawlaw.py](rawlaw.py).

    k       H direct  H low    H middle   D direct    D via low
    4       1186555   1447917    175724        573         760
    6       1262009   1486340    254348        687         919
    8       1341359   1565377    339791        786        1055
    10      1425958   1675595    432651        875        1175
    12      1518393   1860811    535448        957        1282
    14      1624351   2188608    652863       1033        1380
    16      1756460   2609120    788474       1105        1470

## The tilted digit law of one field word

Let ρ=2³²/(2³²−99). Enlarge any single T₀ product to independent uniform centered 32-bit words at price ρ²⁰⁴⁸ on nonnegative tests. The lower ten balanced radix-eight digits of one word are independent uniform on [−4,3]. Conditional on their recomposed value L, the top digit is a uniform member of [−2,1]+1{L<0}. The independent four-way choice and translation both matter.

Write e(x)=exp(2πix/16), w(0)=1, w(±1)=.641 and w(c)=.30 at the other residues. Let u(c) and B(c) be the absolute means of e(cx) over eight and four consecutive integers. Then u≤w, and B(c)=|cos(πc/16)cos(πc/8)|. At ±1 this is at most .981·.924. At ±2 it is at most .924·.708. For 3≤|c|≤8 use B(c)≤1/(4 sin(3π/16))<.5. These bounds imply w≥B/4+1/8. For u, nonzero even labels have zero mean, and odd labels use 1/(8|sin(πc/16)|).

For any list of independent lower letters and frequency labels put A=E∏e(cᵢxᵢ) and T=E[1{L<0}∏e(cᵢxᵢ)]. A negative leading nonzero digit decides the sign. Thus |A|≤∏w and |T|≤2∏w, inducting from the highest included digit c by

    |T| ≤ B(c) |A_tail|/2 + |T_tail|/8.

If the top digit is included, discard it and lower digit 9 from the product of w bounds. With label d on top and an arbitrary label on digit 9, condition on digit 9. When nonzero it fixes the translation. At zero the additional term is (e(d)−1)T_tail. Consequently the absolute characteristic of the entire word is at most

    B(d) (1+|sin(πd/16)|/2) ∏_{j=0}⁸ w(cⱼ) ≤ ∏_{j=0}⁸ w(cⱼ).

Here |sin(π/16)|<.196 and for d other than 0,±1 the factor is at most .924·.708·1.5. This avoids paying a separate density loss at every top word.

## Six bases

A raw slot in [Stock.foldParts](../StockFold.lean) consists of eight consecutive chunks of 256 radix-eight digits. If a top chunk occurs delete it and the preceding chunk when present. Delete further chunks if needed to keep six cyclically consecutive ones. The preceding calculation bounds the absolute characteristic by the product of w over these retained digits even with arbitrary labels on the deleted ones. Each of the sixteen stride lanes uses distinct field words from every other lane.

Fix one original fresh L1 mask at the contributing row. Within a lane a 128-word response cell reads eight consecutive outputs from the 128-tap negacyclic action. The columns on the retained 96 consecutive positions mod two are length-eight windows on the binary support, up to reordering. Their cyclic starts form a consecutive interval of length 96. The interval begins at a residue 1 modulo eight since the output run begins at a multiple of eight and the retained run ends at an index congruent to −1 modulo eight. Thus only sixteen possible starts are needed per mask over all the cells. Exclude the common [six-base failure](bases.md) at cost less than 2⁻¹⁶ for the entire mask.

Let χ(t) be the joint characteristic mod 16 of this whole response cell before packing, on the centered comparison grid. Each of the six bases per lane is invertible modulo sixteen. In the product of w bounds drop all other columns and use Hölder with six equal exponents. In each resulting sum the labels range bijectively over all 128-tuples. For v=1,2 this gives

    Σ_t |χ(t)|ᵛ ≤ (1+2·.641^(6v)+13·.30^(6v))¹²⁸ = Lᵥ.

The density of the raw low digits relative to the uniform 128-letter grid has supremum at most L₁ and second moment at most L₂ by inversion and Parseval. For the true field law use ρ²⁰⁴⁸L₁<2²⁶. Now apply the final mask argument of [fromsource](../universal/fromsource.md), one direct cell, with this density on its integrated square. Use the four costs 2⁻¹²⁹, 2⁻⁹⁸, 2⁻²⁹, 1, multiplied by the density bound and capped at one. With ordinary uniform words use density ρ¹²⁸. This proves the D columns without any assertion of conditional uniformity through the other X₂ rows.

## The Gaussian calculation

Let P be [Stock.pack](../StockSource.lean). Use a random vector v of independent centered uniform half-integer letters of respective sizes powers of two at most b. Allow zeros. Add a fixed shift μ with entries at most 1/2 in magnitude. For m independent Gaussian copies given the same x=P(v+μ), let H̄ be the average of the m values H. Write l=7/8, and use unit-scale gamma variables Uᵢ,Vᵢ of shapes ml,l, independent over both families and i=1…64. Then

    ‖H̄‖ₖ ≤ [1024·(b²−1)/12 · ‖Σ Uᵢ Vᵢ‖ₖ + 4·3584 ‖U₁‖ₖ]/m.

For any positive semidefinite B with all powers of constant diagonal and diagonal 0≤J≤2I of trace 224,

    tr((√J B √J)ʲ) ≤ 2^(j−1) tr(J Bʲ) = l·2ʲ tr(Bʲ).

Apply scalar Jensen to each unit eigenvector of the left matrix before taking its jth power, using √(J/2) as a contraction and assigning the missing weight to zero. For a Gaussian quadratic form with matrix A the coefficient of tʲ in the log moment generating function is 2^(j−1) tr(Aʲ)/j. All coefficients are nonnegative, so this comparison persists after exponentiation.

Use the unnormalized evaluation x̂ at the 64 conjugate pairs of roots of X¹²⁸+1. For fixed x the first trace comparison with J=W and B=C(x)C(x)ᵀ bounds every moment of mH̄ by the corresponding moment of 4Σ|x̂ᵢ|² Uᵢ. Indeed the eigenvalue at each pair is |x̂ᵢ|² twice. The matrix is diagonal in the normalized complex Fourier basis, so every power has constant diagonal.

Given U the latter expression is another squared norm, of a linear image of v+μ. Scalarize by an independent Gaussian functional, dividing the 2k moment by (2k−1)!!. Each centered letter is a sum of independent scaled signs and can be replaced by a centered normal of variance (b²−1)/12 in this scalar moment. Expand and compare the even terms. Odd terms vanish, so multiplying the shift by one more independent standard normal also increases the bound. After this replacement take the new scalar normal moment first. Its variance is a sum of two terms, so Minkowski separates the centered and shift estimates at order k, with the scalarization identity reversed on each term. The shift costs at most 4·3584 ‖U₁‖ₖ by Σ|μ̂_p|²=64‖Pμ‖²≤3584, where μ̂_p denotes the transform after packing.

For the centered estimate, 4Σ|x̂ᵢ|² Uᵢ has matrix 256 times the real Fourier multiplier B with eigenvalues Uᵢ on pairs. Pull it back by P. Since P Pᵀ has 32 diagonal ones and 96 twos, apply the trace comparison again with this diagonal and B, using cyclicity. The moment series is dominated by that of 1024·(b²−1)/12 Σ UᵢVᵢ. This proves the formula. Function `gammas` computes the normalized moments by six polynomial squarings using the gamma rising factorials.

### Three uses

1. Use b=16 and m=1 for a uniform raw digit cell. A coordinate forced to zero is permitted. If r other words are unrestricted, deleting them and adding them back costs at most √(224·128r·(k!)^(1/k)) on the square root of this norm by the [trace bound](middle.md). This uses ‖Pz‖²≤2‖z‖² and does not require independence of the restored entries. The corresponding density price in the D estimate is at most ρ¹²⁸ 16ʳ when r words are omitted, counting any forced zeros there too.
2. For the low digit cell use the grid density second moment L₂. Apply Cauchy to the function E_G Hᵏ of the raw cell alone. Its square uses two independent Gaussians at the same x. The product of their kth powers is bounded by the 2kth power of their average. Hence the bound is the m=2 grid estimate at order 2k times L₂^(1/(2k)), before the field correction.
3. For the middle digit cell let Z be the signed L1 integer response on that cell. Except on [the separately priced high event](pairgap.md), its middle digit is (Z−low)/16. For either calculation one can extend the low digit off passage and use that quotient without balancing.

Fix the support of the L1 mask but average its signs. Z is the sum of 31 signed vectors, each a segment of 128 consecutive raw entries with fixed negacyclic signs. Each segment uses distinct field words since the width of a chunk is 256. Condition on the translation of each top entry only within that segment. This leaves independent centered letters of sizes 8 or 4 with shifts ±1/2, suitable for the b=8 single-copy estimate. Different vectors can use the same words.

For fixed G apply the linear map taking Z to C(PZ)ᵀ√W G. The sign 2k moment of the Euclidean length of a sum of signed vectors is bounded by that of a scalar sum with coefficients their lengths. Expand k inner products and use absolute values on terms surviving the sign average. At fixed squared length sum, the scalar moment is maximized at equal coefficients. For two coefficients u,v, all even moments of their signed sum are the average of (u²+v²±2uv)ʲ and increase with |uv|. Equalize a pair and take a maximizer minimizing the sum of fourth powers to conclude. Thus the kth norm of H for PZ is bounded by the b=8 grid bound times ‖Σεᵢ‖²₂ₖ by Minkowski on the average squared lengths. Finally combine Z and low at the level of the square root of the norm and divide by sixteen. Restore the single field price ρ²⁰⁴⁸ to the moments. All bounds use the original support and signs.
