# Response comparison from separate T₁ marginals

These are partial honest-completeness bounds in original/Challenge.lean using StockSource.pack, response, StockFold.foldParts and StockSampler.masks. They require no T₂ law, no joint comparison with other entries of S₂, and no retained quotient, suffix, opening, E₁ or Z₁. They do not prove the realized two-plane response price in universal/separate.md.

The Wₚ bounds below concern total energy or physical cells before scattering. In an X₃ column the two planes come from different pairs of cells, as in columns.md.

Read Wₚ, wᵢ, d₀, d₁ as in l3/earlier.md. A cohort consists of 128 physical columns p=(448+128a+l) mod 1024 for fixed a in [0,8) and 0≤l<128. A T₁ product with t≡a mod 8 occupies exactly one cell in each column, since its start is 15808+128t. The same cohort with a changed by 4 is the paired cohort. The assignment of columns to L₂ mask indices can wrap in one cohort. Distinct t in a cohort use distinct mask indices at any fixed l.

## Conditional mean of the two low planes

Fix the input, request and a returned root mask. Use the **full marginal** cases of universal/marginal.md for separate nonzero products t<109. This permits every nonzero fixed row t<65, every wholly image-fed row with an active whole native product, and the other full marginal cases there. Omit the eight exceptional partial-product indices unless one has their full marginal. Nothing is asserted when too few such products exist. Tests for being active here refer to the cases of marginal.md before observing the setup.

Outside joint mass <2⁻¹⁴⁶ before L₂, the following hold simultaneously for every cohort having at least m such products. The quantities bounded are the averages over p of the conditional expectations of Wₚ **at fixed reached S₂**, averaged only over the prospective L₂ mask law or the selected L₂ mask conditional on success.

| m | Fresh | Selected |
|---:|---:|---:|
|4|11868|11924|
|6|11061|11113|
|8|10621|10672|
|10|10379|10428|
|12|10247|10296|

For the sum of two paired W's, add the bounds. No independence across columns, products or masks reused across columns is asserted. For a fresh mask use the integer extension of the digit formulas to nonpassing trials. The selected bound uses nonnegativity and the uniform passage floor 1−.0047198061 of carry/argument.md. Selection conditions the single proposal on passing because attempts are independent at fixed S₂.

### Proof

For a single output coordinate i and harmonic h modulo 256 write φ for the characteristic of one mask acting on one packed cell. The input vector to the sign sum is a signed permutation of this cell. The averaging over signs gives the product of cosines. Taking absolute values, dropping forced positions and applying Maclaurin to the k optional positions drawn without replacement among n gives an upper bound per colex cylinder of

    exp(−(k/n) Σ_optional [1−|cos(2π h v/256)|]).

The average of the cylinder bounds dominates |φ|. In the first cylinder n=126 and k/n≥.246. In the next two n≥121 and k/n≥.239. Keep 126 or 121 positions respectively, dropping the others. The remaining cylinders have total mass ≤.0012. These claims follow from the exact colex unranking in l3/certificate.py. For m chosen products, the modulus of the full characteristic is ≤ the product of their |φ|'s by fresh row independence at this output. Apply AM–GM to bound this by the average of the m values |φ|^m. Within each value apply Jensen to the cylinder mixture. Thus we need the averages of

    H = exp(−m r Σ_kept [1−|cos(2π h v/256)|])

for each product separately at r=.246 or .239. The cost depends only on the residue distance j of h to 128ℤ. Use the same 121 positions for both smaller cylinders. The sign permutation at i is fixed by StockSource.response and independent of t and l.

For fixed i the H values are independent over the 128 cells on a product's own full grid. To average over i at weights wᵢ/224, Jensen on the exponential of the sum over cells bounds its moment by the largest separate i moment. Each cell has 32 independent singletons x and 48 independent pairs (x+y,x−y) up to signs, x,y independent uniform digits −8,…,7. For the u-th moment let X and Y denote the respective expected exponential factors for one singleton and one complete pair using exponent u. Dropping a=2 or 7 positions loses at most b singletons and a−b complete pairs for some 0≤b≤a. Dropping both members of an affected pair only raises the bound. Hence

    E H^u ≤ max_{b=0,a} X^(32−b) Y^(48−a+b).

Log-linearity gives the two endpoints. For a positive integer tilt T, mean.py sums the exponential series through N=2T+20 and bounds the rest by exp(T) E H^N. With this upper value M, it verifies (M exp(−T z))^128 ≤2⁻¹⁶⁴ at the reported internal z in units of 1/100000. This bounds the probability that the weighted aggregate H exceeds z. Integer upward rounding, l3/certificate.py trigonometric intervals and its exponential majorant are used throughout.

There are at most 109·64·5·2 tests for the products, residue distances, m choices and kept sizes. Restore field-grid density (2³²/q)^2048≤1.01 for each test and add the <2⁻³²⁰ marginal exceptions. The union costs <2⁻¹⁴⁶. These are tests on each separate product alone. They can be bounded before imposing actual L₁ passage since T₁ precedes that selection. There is no comparison conditional on the other products. On their intersection use Fourier inversion of f=d₀²+d₁²−43 and bound each nonzero mode by the corresponding characteristic price. The frequency 128 costs its absolute amplitude 1/2 directly. The residual cylinders cost ≤112·.0012 by the absolute Fourier sum of f. The resulting average is bounded by 9632 plus 224 times the total weighted Fourier charge as checked in mean.py.

## A replica bound for realized low digits

Use one cohort **without a wrap** (a≠4). For a=4 the same argument below works separately on the two halves with the corresponding shorter sums. Choose m even disjoint groups of d products in the cohort. Within each group require an independent full grid comparison of its d products, with no other S₂ values held. The groups may be arbitrarily coupled. For d=1 use exactly the preceding marginal law. For d>1 this is an additional hypothesis. Choose groups before reading the products, or prove the corresponding comparison for the chosen group. Retain only a good submeasure dominated marginally by ρ times the independent grid for each group. The standard field-grid factor ρ≤1.01 suffices for d≤5. Pay the mass outside the good submeasure separately.

Let F be any nonnegative test on the cohort response modulo 16 or 256. Let G have Fourier coefficients |F̂| on that product group. Then

    E[1_good F(response)] ≤ ρ E G(Y),

where the left uses fresh masks and Y consists of d independent packed grids acted on by d independent **sums of m masks**. Each summed mask is used on all 128 cells of its grid. To prove this, take a Fourier mode, average the independent masks at fixed S₂ and drop absolute characteristic factors from all unchosen rows. The remaining m factors each depend only on their group's S₂ products. Hölder with exponent m and the m separate marginal dominations bound their product integral by ρ times the common grid expectation of |φ|^m. Here φ is the group's conditional characteristic. It is real by sign symmetry. Since m is even this last integral is the characteristic of Y and is nonnegative. Fourier inversion proves the assertion. The numerical result below uses no wrap.

### First-plane tail

For one no-wrap cohort let X be the average over p of Σᵢ wᵢ d₀(xₚᵢ)². For each separately prescribed row below, the joint probability of selection and X at least the cap on good paths is at most 1.01²·2⁻¹⁴⁸, once for grid density and once for selected masks. The exceptional cost of the marginal hypotheses is additional.

| m | d | Cap | Moment |
|---:|---:|---:|---:|
|4|1|11163|46|
|6|1|9462|52|
|8|1|8825|56|
|10|1|8518|60|
|12|1|8375|60|
|2|2|7897|66|
|2|3|6709|102|
|2|4|6340|138|
|2|5|6175|176|
|4|2|6907|92|
|4|3|6327|140|

For a=4 use the 64-cell mean on each half separately. Each product uses just one mask row within that half. In table order the corresponding caps are 11235, 9577, 8956, 8638, 8491, 8030, 6879, 6525, 6377, 7067 and 6509. The two halves need no joint law since an exceedance of the full mean forces one half to exceed the cap. Thus for prescribed choices on all cohorts the total cost for these realized events is ≤9·1.01²·2⁻¹⁴⁸<2⁻¹⁴⁴ on the good paths.

Use F=(2n(X−4816))^k for even k with n=128 or 64 cells. Translating every digit argument by 8 gives all nonnegative Fourier coefficients. Indeed the single centered term 2(x−8)²−43 for x=0,…,15 has zero mean and its cyclic second difference is 4−64·1{x=0}. Nonconstant Fourier coefficients are therefore positive. Products preserve nonnegative spectra, so G is exactly this translated power.

Conditional on the d summed masks Y is uniform on a product of subgroups, one per cell. Stock.pack on uniform residues mod 16 has image containing 2 times the full module by its singleton and determinant-two pair structure. In R=(ℤ/16)[X]/(X¹²⁸+1), α=1+X satisfies α^128=2u for a unit u. Indeed the middle binomial coefficient divided by two is odd, and all the other interior ones divided by two are even, by the binomial valuations 7−v₂(j). Reduction modulo two is thus X^64. A polynomial nonzero modulo two generates an ideal containing 2R. Write its mod-two image as α^r times a unit for r<128, lift that unit and absorb the 2R remainder into α^r times a unit using α^128=2u. Invertibility lifts since 2 is nilpotent. Consequently the output contains 4R if any summed mask is nonzero modulo two, and contains 8R if any is nonzero modulo four. For the latter claim divide an all-even mask by two first.

For a nonnegative Fourier spectrum averaging on a larger subgroup only decreases the expectation since it removes terms of the annihilator sum. Thus use independent uniform multiples of h=4,8,16 respectively. Let Vₕ denote the translated moment there. For one summed mask let pₑ bound the probability of vanishing modulo 2^e. The needed expectation is ≤V₄+p₁^d V₈+p₂^d V₁₆. For m=2 exact collision costs are 2⁻⁹⁸ and 2⁻¹²⁹. Otherwise extend all supports to the full shell in the count of successful tuples retaining denominator 2^(129m). By Fourier inversion mod 2^e each one-mask sum after signs is the degree-31 elementary symmetric function of the coordinate cosines times 2³¹. With i nonzero cosines of which j are negative this function is [z³¹](1−z)^j(1+z)^(i−j). Modulo two take i=128. Modulo four there are binom(128,i) binom(i,j) 2^(128−i) characters of this type. This proves the concentration formula in plane.py. Ordinary integer moment convolution computes Vₕ. Markov at the displayed cap proves the table.

### Remaining need for W

For the actual centered two-plane polynomial f, put g(x)=Σ |f̂(h)| exp(2πihx/256). For even k the absolute spectrum of the k-th power of Σ wᵢ f(xₚᵢ) is bounded coefficientwise by the spectrum of the k-th power with g in its place. The replica comparison therefore still applies with this latter power. Conditional on summed masks the 128 cells are independent, with the same 128-variable digit law in each. Unlike the mod-16 result the source digits are not uniform mod 256. A moment or nonlinear price estimate under this conditional law and its mask average remains needed. The conditional mean result alone does not imply the realized W or the per-column spline price. Neither calculation handles cohorts with no available nonzero marginal, or implies image rank, high-plane or opening control.

Run in this directory.

    python3 -B mean.py
    python3 -B plane.py

The checks use the existing arithmetic helpers and Python standard library. They do not check the written implications or the underlying marginal and admission lemmas.

## Realized second plane by harmonic transfer

This supplies a weaker alternative to pricing the centered power of g above. Use the identical groups and hypotheses as the first-plane table and choose one line before the comparisons. For each line the average of the actual two low planes Wₚ over the cohort is at most the sum shown except on the two charged events. The two individual bounds use different tests and need no independence. Combining both planes for all seven ordinary cohorts and the two half-cohorts of the wrap costs ≤18·1.01²·2⁻¹⁴⁸<2⁻¹⁴³ on their good paths. In lines with deterministic second-plane bounds 14336 no exception is needed for that plane. The extra first-plane lines m=2,d=6 and m=6,d=2 appear in plane.log.

| m | d | Ordinary first | Ordinary second | Ordinary W | Wrap first | Wrap second | Wrap W |
|---:|---:|---:|---:|---:|---:|---:|---:|
|2|2|7897|14061|21958|8030|14336|22366|
|2|3|6709|12902|19611|6879|13581|20460|
|2|4|6340|11777|18117|6525|12476|19001|
|2|5|6175|10871|17046|6377|11632|18009|
|2|6|6133|10173|16306|6369|11043|17412|
|4|2|6907|13336|20243|7067|13905|20972|
|4|3|6327|11808|18135|6509|12352|18861|
|6|2|6640|12873|19513|6809|13369|20178|
|12|1|8375|14320|22695|8491|14336|22827|

Run in this directory.

    python3 -B cosine.py

### Positive trigonometric price

For integer weights c₁,…,c₄≥0 from choices in cosine.py, write S for their sum and

    L(x) = Σ_h (cₕ/S) cos(2πhx/256)
    A = max_{x mod 256} (d₁(x)² − S L(x+128)).

Use 224(A+S u) as a second-plane cap if the average of L(x+128), weighted by wᵢ/224 and then averaged over n cells, is at most u. The script takes a certified upper bound for A. For a positive tilt t use the replica lemma on the exponential of t times the sum over cells of these weighted averages. Translation by 128 is removed by taking absolute Fourier coefficients since the untranslated exponential has nonnegative spectrum by the exponential series. On the replica grid each cell therefore has the test exp(t C) with C=Σᵢ wᵢ L(Yᵢ)/224.

Fix the d summed masks. The cells are independent under the digit grids only at this step. Write aₕ and bₕ for upper bounds on the Lⁿ norms over masks of the conditional first and second moments of Cₕ, defined using just harmonic h. Jensen pointwise bounds C² by the mixture of Cₕ². Put a,b equal to the same mixtures of aₕ,bₕ. Since |C|≤1,

    exp(t C) ≤ 1+t C+(exp(t)−1−t)C².

The triangle inequality in Lⁿ bounds the mask average of (E_grid exp(t C))^n by (1+t a+(exp(t)−1−t)b)^n. The checker chooses t and u so this times exp(−n t u) is ≤2⁻¹⁴⁸, or uses the deterministic cap when no gain is available. All parameters depend only on the chosen m,d,n. The m masks in a replica sum are independent draws from the original law, even if their source products in the real experiment coincide.

### Conditional moment norms

Let G=.993612. A raw digit's characteristic at argument j has modulus ≤G^min(j²,192) for |j|≤192 by the exact trigonometric check. Each summed mask has entries of magnitude ≤m. A frequency at one output or a signed pair before packing gives h times an entry or a sum or difference of two entries, with negacyclic signs absorbed. After the transpose of packing, raw arguments have magnitude ≤4hm≤192. Before this transpose give each entry v (including h) cost min(v²,48). On singletons charge once and on other positions twice. A pair (v,w) transforms to v+w,v−w up to signs and order. If either transformed magnitude has square ≥192 it alone pays the required total. Otherwise use the sum of squares identity. Absolute conditional characteristics are thus bounded by G to this weighted cost summed across all d masks.

For one summed mask and one output let J₁ bound the expectation of G to n times this cost. For two distinct outputs of displacement δ use J_L with L=min(8,128/gcd(δ,128)), uniformly over the two relative signs. By independence of the d summed masks, and the triangle inequality over i or over the cosine product identity for i,j, take

    aₕ = J₁^(d/n),
    bₕ = (s₀ + Σ_{δ=1}^{127} sδ J_L^(d/n)) / 224²,
    sδ = Σᵢ wᵢ w_{i+δ mod 128}.

Diagonal products are bounded by one. These formulas apply separately at each h; no correlation bound between harmonics is presumed.

### Transfer for J

Extend the m supports to all positions of the shell in the nonnegative cost sum. For any z>0, upper bound shell selection by weighting each selected site by z and dividing by z^(31m), allowing all supports of all sizes. Still divide by 2^(129m) for the original signed law. At one site the resulting weight of a sum j is gⱼ=[X^j](1+zX+z/X)^m. Put Kᵣ(v)=G^(nr min(48,h²v²)) for r=1,2. One frequency has

    J₁ = (Σⱼ gⱼ K₁(j))³² (Σⱼ gⱼ K₂(j))⁹⁶ / (2^129 z^31)^m.

For two frequencies, the edge constraints run on cycles of displacement δ and common length l=128/gcd(δ,128). The absolute contributions are bounded by the partition sum with site weights g and edge weights Kᵣ(i±j). Each cycle's sum is the trace of the ordered product of matrices with entries √(gᵢgⱼ)Kᵣ(i±j). These are Tᵣ for subtraction or Tᵣ times a reflection permutation for addition, since g is even. Therefore each edge has Schatten-l norm (tr Tᵣ^l)^(1/l) by symmetry and even l. Trace Hölder bounds the cycle by the product of these norms. Decreasing l to L=min(8,l) only increases each norm by ordinary ℓᵖ monotonicity on the singular values. There are exactly 32 singleton and 96 paired positions across all cycles. Hence

    J_L = (tr T₁^L)^(32/L) (tr T₂^L)^(96/L) / (2^129 z^31)^m.

The script computes the traces by diagonal similarity with matrices gᵢ Kᵣ(i−j), squaring nonnegative matrices with upward rounding. The fixed trial z values need no optimality claim. Roots and the Markov step are checked by integer or rational comparisons. In particular, this argument preserves the actual prefix denominator even when the summed-mask estimate extends support tuples.

These caps remain above the desired typical W scale and apply to cohort averages. They do not give the nonlinear response comparison required by separate.md. For d>1, independence within each separate group must come from another argument; individual full T₁ marginals suffice only for d=1.
