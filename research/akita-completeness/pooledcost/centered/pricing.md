# Centered moments and the unsplit charges

Use the assignments and two character bounds from rows.md. Put ε = 2^(−97), η = 913/10^7, d = 1.003291 and ρ = q/(q−99·128). Each expectation below uses the original reached subprobability, with a zero contribution before reaching L2. No conditional normalization is used.

## The two Fourier estimates

For a nonnegative test f of one output, on the locally passing nonzero-source event I, expand f in characters of the 128 output words over F with normalized Fourier coefficients. Let N bound its total Fourier mass and R its mass on the **nonconstant** characters on a single small component of one specified sign, uniformly in that sign. The one-proposal integral is at most

    Pr[I] ρ E_grid f + ε N + 2 η R.

Indeed translation on the affine setup fiber supplies the hit tests in rows.md. The constant term is the uniform-field mean. The passage to the independent balanced digit grid costs (2^32/q)^128 ≤ ρ on this nonnegative test by the injective canonical encoding. A structural zero may instead cost the same reference if it is covered there, charging the disjoint part of unit probability. The first-success change of measure through L1 in residualrank/response.md costs d once on the whole bound after dropping unrelated stops. The true event or amount being charged must be nonnegative before those stops are removed. No cancellation between different physical rows is assumed.

Write X_j = (E_j−4816)/400 for the normalized energy of logical plane j. Each E_j is a sum of squared balanced digits with weights 1 at multiples of four and 2 elsewhere, by the packing identity in excess/argument.md. There are 16 paired unit weights and 48 paired double weights, since shifting by 64 preserves the weights. To bound N use the eight individual estimates of frequencies/spectrum.log and the polynomial rules of frequencies/README.md. Their input per X_j is 224 m_j/400 with m_j read in ordinary units.

The one-sign bound R refines deficient/factor.md. A character on one component has frequencies (u,σu) in each pair of words, σ² = −1. First consider two centered digit squares g_j, g_k where g_j = digit_j²−43/2. For any j,k the linked sum satisfies

    Σ_(u≠0) |ĝ_j(u) ĝ_k(σu)| ≤ 4.1.                         (1)

Here is a short independent estimate. Use the translated address convention [99,2^32) of frequencies/README.md with digit period p = 16^(j+1), and r = |p u|_q the least absolute residue. For u nonzero,

    |ĝ_j(u)| ≤ min(20,3168/r).

The first bound uses Cauchy and the second moment on the entire digit grid multiplied by 2^32/q. For p < q translate the address sequence by p modulo q. Only the p terms that wrap can change. Over that full period the wrapped values are shifted by 99 in the periodic sequence since q ≡ −99 mod p. Its total variation is 128, so the sum of absolute differences is at most 99·128. For p = 2^32 the translation modulo q is 99. The cyclic variation of the truncated period is at most 128 by the triangle inequality, yielding the same bound. Divide by q times the Fourier difference factor 2|sin(πr/q)| ≥ 4r/q.

After interchanging the two words if necessary the linked residues satisfy s = |σ16^(k−j)r|_q with 0 ≤ k−j ≤ 7. The transformation on positive representatives is a permutation with inverse corresponding up to sign to the reciprocal scale. More explicitly, the set of terms with small s may be bounded by the same sum as that with small r after changing the scale to its reciprocal. For an upper bound that treats the two sets identically one needs symmetry under this change. We check both orientations explicitly in kernel.cpp. For r,s above 2^21 use the large-residue bound on one factor and the full one-digit Fourier mass ≤ 660 on the other. Count both signs. The integer envelope uses units of 2^(−36). All products and the final numerator scaled by 1000 are below 2^128, since there are 2^21 terms of size at most (20·2^36)².

## Counting mixed moments without assuming independent planes

Put D_j = 2 digit_j²−43. For an exponent vector u on the eight planes, let F_u be the product of D_j to powers u_j on one word. Write M(u) for its full digit-grid mean, a product of the one-digit moments computed by one in tariffs.py. These single-word moments are nonnegative through degree twelve, including zero for degree one. A pair has reference moments

    A(x) = Σ_(u+v=x) binom(x,u) M(u) M(v)

for powers of D_j(first)+D_j(second). Products of binomial coefficients assign the occurrences to the two sides. Take R on a pair to mean the sum of absolute nonzero linked Fourier coefficients.

For total degree n = |x| > 0, bound **the sum** of R and the absolute difference of the constant coefficient from A(x) by the following B(x).

* For single-sided assignments there is only a constant coefficient. Deleting 99 representatives changes each mean by at most 2(99/q)85^n. Both assignments together cost 4(99/q)85^n.
* For a split across both sides at n = 2, the nonconstant contribution costs at most 4·4.1 by (1). Its constant error is at most ((99/q)85)² per assignment because each digit is centered on the full grid. This fits in the same first term, by using (99/q)85² per single-sided assignment at n = 2, where the product has nonnegative full-grid mean no larger than 85². For products of two **different** digits the full-grid mean is zero, which also gives the smaller bound.
* For n > 2 and both sides present use (2^32/q) ceil(√(M(2u)M(2v))) + |M(u)M(v)|. Indeed the full linked Fourier sum including its constant is bounded by Cauchy and Parseval with each nonnegative second moment enlarged to the grid.

Each split term uses its binomial multiplicity. Set B(0) = 0. For the product over independent *reference coordinates* the mass of the nonconstant linked Fourier coefficients is bounded by the mixed binomial convolution of A+B over all pairs less the convolution of A alone. To see this, expand each pair into its reference constant plus a Fourier array of total mass ≤ B(x). Apply the triangle inequality to terms with at least one remainder. This only uses a tensor product inside the Fourier transform on the full field. It makes no statement of independence under the actual law.

Scale moments of double-weight pairs by 2^n. Sum 16 unit and 48 double pairs by repeated binomial convolution, dividing degree n by 800^n for X. The positive part of each power vector can be sorted since bounds ignore the plane labels. All 258 partitions through degree twelve are checked. A alone has denominator dividing 16^n, so the 2^64 units keep its full convolution exact. Upper bounds involving B round upward after each convolution. Subtracting the exact value is therefore conservative. The routine polypowers expands the symmetric sum of single-plane polynomials raised to the needed power and combines coefficients within each sorted shape before taking absolute values. Symmetry ensures equal coefficients on permutations of a shape, so this is valid for a uniform shape bound.

## Price and energy calculations

For each selected residual image use the original unmerged assignment, weight and band. Use the quartic a_i, quadratic b_i and correction k_i J² of general/README.md, with p,c,h from residualrank/response.md and scale h/(1000 w). The uncapped price polynomial is nonnegative. On an all-zero source use p plus the constant of H, which is covered by its reference mean. On the nonzero source the original unsplit polynomial covers the capped price including an accidental zero output. The total Fourier mass N is below 2^75 for each allowed placement. The per-sign R and d w (ε N + 2η R) are printed by tariffs.py. Each image is chosen before the draws, so there is no ten-way row factor. Among its possible weights use the worst fee by band. Sum the largest applicable fees in each block for the selected count. The resulting upper bound on the sum of the 22 **positive excesses** in Δ104 is 885 ppb using this older selection factor. The refinement in selection.md pays the full fee within the original offers, bringing these excesses to zero. Each slot uses its existing reference, with structural zero paid from the same unit of reference mass. No part of this calculation changes the proof size, bands or assignment of the earlier 140 images.

For a plane use the nonnegative test E_j or (E_j−4816)² with the latter charged only on a nonzero source. Their reference means are 4816 and 157352. A linear sum has no nonconstant paired frequencies. For the square use the degree-two mixed estimate. The reached bounds are 4832 and 157871 respectively. In particular the positive deviation squared bound also applies through zero sources.

For the centered contribution to x_D of an active residual image take the nonnegative test

    (h/1000)² (Σ_j a_i(X_j))².

On a structural zero take the original zero deviation. For robustness, replacing an accidentally zero plane's deviation by zero costs at most h |a_i(−4816/400)|/1000 times the square root of its reached probability in L². A zero plane requires the indicated digit to vanish in all of the first six words. Every nonzero character there is active on both factors. A single digit indicator has Fourier mass at most 2200 by the shift argument above with cyclic variation 2 and absolute constant ≤ 1. Indeed the bound is 1+99 Σ_(r=1)^((q−1)/2) 1/r < 2200, using the sum through 16 plus 27 log 2, with log 2 < .694. Hence the reached live zero probability per plane is bounded by d[(2^32/(16q))^6 + ε·2200^6] < 6.052·10^(−8).

Use the L² triangle inequality on the reached measure, including eight such possible corrections. The maximum over the permitted rows in each block gives

    ||Y||₂ ≤ 0.014766911,        E[1_R2 Y²] ≤ 0.000218062,

where Y is the sum of the 22 actual normalized centered contributions to x_D. The mean energy was never substituted into a nonlinear price.

## Positive contributions and the multiplier

For each of these 22 images let Z be its normalized centered quartic sum on a nonzero source. On the full digit grid E Z ≤ 0 by the rounded center. Conditioning the independent reference words on their accepted encodings, the field mean of Z is at most

    ρ √((1−1/ρ) E_grid Z²).

This follows by Cauchy on the discarded digit addresses. For the signed local integral retain the event I and use the same nonconstant Fourier estimates as for the square, now on the first-power polynomial. For E[I |Z|] use the square root of the local second moment. Only now use 2Z₊ = |Z|+Z and restore d on the nonnegative amount. A zero-price correction may cost its absolute price times the reached zero probability. Summing the bounds in tariffs.py gives

    ∫ Σ_(22) (h z_i)₊ ≤ 0.007399765.

There is no conditional positivity claim on the signed integral after restoring stops.

For the earlier 132 whole and eight split images, on the original good event let each group have centered normalized sum T. Its positive part has grid mean at most half the root second moment, since the price is centered by an upward-rounded grid mean. The second moment of a group is at most the sum of individual rounded second moments plus one per ordered distinct pair. This uses independence only on the comparison grid. Maximize over each group's permitted physical bands. For a split image use the average of the positive parts on its two doubled halves and allow eight additional price units. A zero source costs zero. The field-grid density with at most 1280 words and d give an integrated positive contribution ≤ .019754652 by multiplier.py. The earlier groups' good fibers compare separately, since their contributions are nonnegative. The local comparisons are those of halfrows/README.md and the exceptional sets are already included below.

For the 36 additional covered images in blocks 23–28 use the reserve of pooledcost/narrow/multiplier.md just on those positions. Their nominal weight is (20567920217+32574022025)/46095619198−1. Their contribution to the earlier .001736226 upper quote, retaining all exceptional allowances, is at most .001736226−.001139067. Indeed the contribution solely of the earlier whole and split groups to the same reference rounds up to .001139068 in residualrank/response.log. On the event where the sum of the 36 quotes is at least one or an earlier comparison needs its exceptional allowance use a = 1. Else let a be the sum of their quotes. The accepted PooledCost.ResidualProjection.quadratic gives

    a ≥ w (p−3c/16) + 2c Σ_(36) (h z_i)₊

when a < 1. Thus the resulting intercept from the reserve is bounded by .017119150 before multiplying by five. On a = 1 the reserve inequality needed for the multiplier is automatic from m ≤ 5. The nonnegative intercept 1−5w(p−3c/16)/(2c) permits using the subprobability directly. The computation also allows an extra 5·2^(−76) on the earlier exceptional set.

Let J contain the other 102 images. These are four in each of the eight response blocks and all ten in blocks 6, 7, 8, 9, 14, 15, 29. With the same h as residualrank/response.md the chord PooledCost.ResidualProjection.chord gives

    ∫ m(x_D) ≤ 1.221367830 + 5h ∫ Σ_(J) (z_i)₊.              (2)

There is no assumption on the last integral. The image-level positive part, after summing its eight actual centered prices, is sufficient. Alternatively use the quadratic envelopes of pooledcost/narrow/multiplier.md on each of these planes, verified again in multiplier.py. They give an upper bound for the last price integral of

    19,291,433,328 + ∫ Σ_(J,planes) B_i (E−4816)²,

where B = (388,207,296,292) by physical band and the sum of the weights is at most 248,800. The squared term can be omitted on structural zeros. The aggregate constants maximize the intercept and the weight separately by physical block. The quantity Q_J in the examples of multiplier.log denotes the integral of the weighted sum divided by 248,800.

For example Q_J ≤ 500000 would imply ∫m ≤ 3.313709097. To convert such a bound k to an actual charge, take any physical upper price E_raw Y ≤ s V − 62·10^9 + e with e ≥ 0, ∫e ≤ b, s ≥ 3 and Y the capped pooled cost on enabled raw passes. Put t = (512·10^9 + 62·10^9)/s. Apply PooledCost.PooledColumns.proposal_line at r = 1/2 to bound (E_raw P−β₀V)₊ by S−(α+β₀)t + (α+β₀)e/s. Use m ≤ 5 only on the last summand. Then

    ∫D ≤ (γ/g) [(S−(α+β₀)t) k + 5(α+β₀)b/s].

The numerical example in multiplier.log uses the earlier CarryBudget.uniform inputs s = 6, b = (5000000001/5000000000)(196750041897+62000000000) + 574000000000·220·10^(−12). At the displayed conditional value this gives 7.978922885. The hypothesis on Q_J is unproved. None of these examples is an observed probability or an unrestricted improvement in D at the diagnostic scale.
