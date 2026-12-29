# A limit of using every late triple separately at each middle frequency

This concerns one method of upper bounding the honest L2 middle statistic in [spectralbase](spectralbase.md). **No unrestricted hypothesis is discharged.** The point of the calculation is to locate the loss before optimizing the moments. It gives no lower bound on Akita failure and does not apply to a method using the four earlier L1 low rows, extra products, facts about the joint early law beyond its marginals, or cancellation between modes.

## Scope

Take the 7+5 line, with exactly seven prescribed products and five late products used per part. A part can be one side of the nine parts in [dual](dual.md) or both sides of any of the five paired parts in [pairedlow](pairedlow.md). One may use refinements by splitting these parts. Each product gives the required portion of a uniform big field product, passed through the original decomposition and packing. On a paired part take a row to contain both products and use the same mask on the two sides. In particular one may use arbitrary subsets of up to four big groups per side with distinct residues modulo four, provided each retained row is read throughout that part. Earlier readings need only have uniform individual marginals. Within a paired row the two late products are independent. Apply either of two systems of requirements.

* In the pair calculation each two late rows are independent, and all late readings together are independent of the entire early record.
* In the triple calculation each three late rows are independent and each pair is jointly independent of the whole early record. There is no joint requirement on a triple with an earlier reading.

Both systems of requirements are allowed on the grid used to bound each individual mode. The second permits all ten triples, even for paired rows, beyond what [spacedtriple](spacedtriple.md) currently supplies. Neither system requires coincident observations on actual protocol paths.

For a mode h on a part, let φ_h(x) be the conditional characteristic of one prospective original L2 mask acting on row x, with this mask shared throughout the part. It is real by sign symmetry. Write g(x)=|φ_h(x)|. Let B(h) be any **mode-by-mode bound** on the integral of the product of the twelve absolute characteristics, valid for every coupling with these marginals and independence properties. It can use all ten late pairs simultaneously. All other rows have been dropped at fixed X₂. Include the constant frequency with B(0)≥1. The proof applies to the exact field law, or with the field products already enlarged to independent radix-16 digit grids. The factor for enlarging the law can only increase the upper estimate.

Suppose the proof upper bounds the indicator of R>2056 pointwise by a sum of arbitrary real tests on such parts. Its charge obtained by adding

    Σ_h |Fourier(F)(h)| B(h)

for each test F exceeds 6·2⁻¹³⁶ for the pair calculation and 1.4·2⁻¹³⁶ for the triple calculation. The tests may have arbitrary degree and may be signed, provided their sum dominates the indicator everywhere. This includes a single positive power or square with threshold tangents on the parts. The same obstruction applies to a proof of a part moment by this operation followed by a norm inequality on the parts, with the applicable common comparison factor below. It does not apply if one integrates the signed modes together, retains correlations with separate precursor terms, uses a known early law ruling out coincident observations, or uses further joint information, for example independence of a late triple through one early row.

## Five pairwise independent rows at one frequency

For each fixed mode separately take one row of independent uniform field products X. Use a common copy as all seven early rows. Give each of five late rows the same marginal law as X, independently of the early readings. To couple the late rows order the finite row space by decreasing g. Sample rows by the quantiles

    (U + iV) mod 1,     i=0,…,4,

with U,V independent uniform real variables on [0,1). These quantiles are pairwise independent since (j−i)V mod 1 is uniform and independent of (U+iV) mod 1. If p(t)=Pr[g(X)≥t], all five rows have value at least t with probability at least p(t)²/4. Indeed the regions 0≤V≤p/4 and 0≤U≤p−4V, and their reflections using negative V and p−U, each have area p²/8. Thus the expectation of the product is bounded below by the fifth moment of their minimum, at least

    (5/4) ∫₀¹ t⁴ p(t)² dt ≥ (5/36) (E g(X)³)²,

by Cauchy on 3∫₀¹ t²p(t) dt. The early contribution is E g(X)⁷. Consequently

    B(h) ≥ (5/36) |E φ_h(X)⁷| |E φ_h(X)³|².

Here a different admissible coupling can be used at every h because the upper bound is required separately at each h. This does not construct a single coupling causing an actual high middle tail.

## Adding all ten late triples without retaining the earlier grid on them

Again sort the row space in decreasing order of g. Take independent uniforms U,V on [0,1) and W on [−1/2,1/2). Give every early row the same quantile 2|W| and the five late rows the quantiles

    (U+iV+cᵢW) mod 1,    c=(0,0,2,1,2),    i=0,…,4.

Every late pair remains independent uniform conditionally on W, by the previous argument. Every late triple is independent uniform on dropping W. Indeed the integer matrix with the three rows (1,i,cᵢ) has nonzero determinant for every choice. Its transpose therefore sends a nonzero integer character to a nonzero character, giving the uniform law on the torus.

Let the threshold on the early value be s and that on all late values be t. For s≥t put a=p(s)≤p(t)=p. On |W|≤a/2 replace V by V+W/2 modulo one. The residual coefficients cᵢ−i/2 span an interval of length 3/2. At each such W there is an interval of length p−3|W|/2 so that if all five unperturbed quantiles fall there, adding their residuals places them in the required interval of length p. This statement uses intervals modulo one. Both U and the new V remain independent uniform. The two triangles used for the pair calculation show that the joint probability is at least

    ∫_{−a/2}^{a/2} (p−3|w|/2)²/4 dw
        = (ap²/4)(1−3a/(4p)+3a²/(16p²)) ≥ (7/64) ap².

Use zero if p=0. Lower bound the product of the late values by their minimum to the fifth power. Integrating the thresholds of that minimum and the common early value gives at least 7/64 times the integral of

    7s⁶ · 5t⁴ · p(s) p(t)²

over s≥t. That half-square carries at least half the integral since there the integrand dominates the one with s,t interchanged. The unrestricted integral factors, and Cauchy as above gives

    B(h) ≥ (35/1152) |E φ_h(X)⁷| |E φ_h(X)³|².

The quantile choices across different frequencies need not agree. This is exactly where the assumption of a separate upper bound at every mode is used.

## One auxiliary law for all the tests

Use three independent field grids over the physical cells and three independent sums of 7, 3 and 3 original masks. Share each summed mask across every physical cell of its grid. For each of the eight original cohorts give each grid its own uniform big field product of 2048 words. In the wrapping cohort use the two halves of that same product. Equivalently one can use independent digit grids throughout if defining B that way. Form the sum of the three packed convolutions, and add one independent common translation modulo 256 as below. Its restriction to any one allowed part has characteristic of modulus at most |E φ_h(X)⁷| |E φ_h(X)³|². The two paired sides use separate field products of the same grid. For the pair calculation take a mixture of this auxiliary law with weight 5/36 and independent uniform response residues modulo 256 for the remaining weight. For the triple calculation use 35/1152 instead. The mixture has characteristic of modulus at most B(h) on every part, since the uniform component kills every nonconstant mode. Its constant characteristic is exactly one. Fourier inversion therefore bounds the expectation of every test under this one mixture by its charge, even if the constant coefficient is charged with its actual sign. Summing and using the pointwise majorization proves the stated comparison. A moment argument followed by Minkowski on the parts also applies unchanged to this probability measure. Its mass of R>2056 is at least 5/36 or 35/1152 times the auxiliary probability of R>2056. There are thirteen masks on this auxiliary measure, deliberately distinct from the twelve in the comparison. None is added to the original experiment.

## A lower bound under the auxiliary law

Use [the mask count in obstruction](obstruction.md) separately for m=7,3,3. Require every support to lie in the first 126 taps and each summed coefficient to have magnitude at most two. Split the count by the total sum of squares s across the three sums, keeping only s=139,141,…,153. The checker uses the original signed-sites count with its cutoff set to 153, convolves twice and divides by 22¹⁰·2^(129·13). The factor 22^(m−1) enforces the individual support sizes in each sum as proved in obstruction. The sign of each nonzero summed coefficient remains independently fair given all magnitudes, since flipping every sign at that tap in that sum preserves the restrictions.

For θ=2π/256 use the translation 128+z, with probability of z proportional to

    |Σ_{j=0}^{59} (j+1)(60−j) exp(iθjz)|².

Its centered Fourier coefficients are the normalized autocorrelations, zero above distance 59 and greater than .998 at one. For the scalar periodic middle square translated by 128, the real cosine amplitude at one is greater than 26.1 and those at two and three are positive. After multiplying by the autocorrelations, the sum of the absolute real amplitudes at harmonics 4 through 59 is below 16. The symmetry under a global sign change of the convolution makes the imaginary parts irrelevant.

First use independent radix-16 letters. At any rotation let v denote the three signed vectors of the rotated sums and P the packing matrix applied on each grid. Write u=Pᵀv, w for the diagonal of PPᵀ, and e for the row sums of P, concatenated over the grids. Then |uᵢ|≤4, |eᵢvᵢ|≤4 and

    x=Σ uᵢ²=Σ wᵢvᵢ²≥s.

As in obstruction, the centered characteristic of the independent uniform letters is unchanged by flipping any vᵢ, because this only interchanges absolute arguments in a packing pair. The phase due to the letter mean −1/2 therefore averages to a product of cosines at θheᵢvᵢ/2. All centered factors and phase factors are positive at harmonics one through three. At one their product is at least

    exp(−.006539 Σ wᵢvᵢ² − .000076 Σ eᵢ²vᵢ²).

Both w and e² have mean 7/4 under every shift of the normalized energy weights (1,2,2,2 repeated, divided by 224). This follows by summing each of their sixteen-position blocks, as checked for all shifts. Jensen thus bounds the weighted rotation average of this characteristic from below by exp(−.006615·7s/4). At every h=4,…,59 and |uᵢ|≤4 the raw letter characteristic is bounded in modulus by .993612^(12uᵢ²), by the direct trigonometric checks. The combined absolute contribution of those harmonics per unit of weight is at most 16·.993612^(12s).

Returning to genuine field words costs at most 14336·3·128·99/2³² in the mean of a cell, since at most 128 words per grid supply that cell. Each field word is obtained by deleting 99 of the 2³² possible radix-16 tuples and conditioning. The one-cell estimate is uniform in the chosen magnitudes and does not compare the conditional mask law with any new support law.

Let Y denote the weighted mean excess Mₚ−4816 over physical cells, with w at (3p+1) mod 512 and total weight 42400. At fixed s the foregoing gives

    E Y ≥ b_s = 224 [26.1·.998 exp(−.006615·7s/4) − 16·.993612^(12s)]
                     − 14336·3·128·99/2³².

Because Y≤9520 and R≥2Y by the physical pairing and Cauchy, the conditional probability of R>2056 is at least max(0,(b_s−1028)/(9520−1028)). Summing with the integer counts above gives more than 1.48·2⁻¹³¹. The final factors 5/36 and 35/1152 therefore still give more than 6·2⁻¹³⁶ and 1.4·2⁻¹³⁶ respectively.

Run python3 -BP pair_obstruction.py with the original universal and l3 directories on PYTHONPATH. The numerical inequalities use rational and integer arithmetic. The coupling argument, packing identities and Fourier comparison are written proofs.
