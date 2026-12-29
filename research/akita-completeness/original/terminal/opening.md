# Three opening rows under the selected terminal response

Work in the unchanged coefficient experiment of original/Challenge.lean. All probabilities start at a fixed admitted request and fixed ordinary query. Use zero-based row indices. This written comparison uses original/images.md, images/partial.md and the split calculation in [terminal.md](terminal.md), split.py. No rank frequency or end-to-end Lean theorem is assumed proved.

## Test

Use the notation of [terminal.md](terminal.md). Let d₄ be the scalar rank loss of T₄ before its exposure. Let R, T, O be the response, image and opening contributions to the packed terminal source. Let C₅ be the actual signed correction from the omitted T₅ outputs. The seven O₅ partial rows have contributions P₀,…,P₆ so O is their sum. Set U=P₀+P₁+P₂+P₃ and H=36,624,205. Then

    Pr[reached terminal, d₄=0, admission at L5 ≥ 1/40,
       U ≤ 1,577,000, R+T+O−C₅ ≥ H] < 2⁻¹³⁸.

One may instead impose U+C₅≤1,577,000 and take R+T+O≥H. This form allows any sign of the correction and makes no claim that the correction is independent of the opening. The contribution of the remaining three partials is not tested. Earlier tests are also left random. The result does not divide by their joint probability. Alternatively, a pre-T₄ exponential moment condition on U at the end suffices instead of the fixed ceiling. Quantifying U on general histories is unresolved.

## Geometry and integration order

In original/StockFold.lean, X₅ consists of 512 response cells, 48 opening cells and 336 T₄ cells. A cell has 128 coefficients. By original/StockSource.lean, openingTrace uses the same seven uniform coordinates ρ in K^7 for all seven rows. Write p=2³²−99, K the opening field of order Q=p⁴, and η=2³²/p. The output in each row is the sum of the input cells multiplied by the multilinear weights. The field embedding and paired coordinate identity are in images/partial.md and independent/sources/akita-types/src/field_reduction.rs. Each cell is 32 logical K lanes of four consecutive pre-pack coefficients each. The two lanes k,k+16 for 0≤k<16 become eight physical coefficients at k+16j, j=0,…,7 by a bijective linear map. Indeed the singleton entries are untouched and the other entries pair by sum and difference, with determinant of magnitude two. Multiplication by embedded weights acts on each logical lane. The eight coefficients in a pair have common final energy weight 1 if k≡0 mod 4, otherwise 2. Each output row therefore contains 32 single-weight and 96 double-weight words. There are no suffix cells in this fold.

A point ρ can be exposed independently of all previous state, masks and decisions because the L5 acceptance rule uses only the pool and response. On its exceptional set below charge the probability directly before introducing any trial multiplier. For every retained point and pre-T₄ leaf the four Z₄-fed partials giving U are fixed. Integrate T₅ using the adaptive corrected comparison of original/images.md. Use the first-success price 40 on the specified L5 admission event, then drop that event. For the second form of the theorem first replace U+C₅ pointwise by its ceiling, retaining T−C₅. Integrate T₄ on d₄=0 using the independent centered grid after the η^(128·56) density cost. This comparison occurs on the same setup leaf. No fresh independent matrix is supplied to the process.

With the response exponential and pass indicator common, separate the other three opening factors by Hölder with equal weights. Thus each branch estimates the full response tilt together with just exp(3sPᵣ) for r=4,5,6. The split comparison in [terminal.md](terminal.md) uses a possibly different order in each branch and in its two further Hölder factors. Its late response estimates hold conditionally and uniformly in the reserved groups. The opening factor may then be integrated over these groups before charging early columns. The assumption to check is a bound uniform in all other target entries, including the changed high-digit translations. This is proved below.

In branch r the protected consecutive absolute cell indices, half-open, are

    row   principal (ρ₆≠0)    fallback (ρ₆=0)
      4     [578,638)            [560,578)
      5     [704,764)            [686,704)
      6     [836,896)            [812,836).

The endpoints are congruent to 560 modulo six. Each range comprises complete T₄ cells of the six-digit decomposition, so its words are independent on the reference grid from all other groups. Its source positions are local columns j=i−128r. In the principal case keep j=64,…,127 and in the fallback keep 48,…,63. Other contributions are harmless translations or have zero weight. In particular the fallback ignores j≥64 only because ρ₆=0. In the principal case some earlier cells in the same row fall outside the protected range and are fixed. This proof makes no distributional assumption about those fixed entries.

## Characteristic functions of a full grid group

For a comparison word in [−2³¹,2³¹) its first five balanced digits are independent uniform on [−32,31]. The last is uniform on one of the two four-element sets of original/images.md, determined by the sign of the low radix sum. This sign is determined by the most significant nonzero low digit, since all smaller magnitudes sum to less than its place value. Expose digits 4,3,… until the first nonzero digit, or until exhausted, and expose the top digit by the resulting sign. Lower unexposed digits remain independent.

Fix a logical lane, a nonzero frequency t in K for a nontrivial additive character χ, and an endpoint. For a scalar in this lane, let fₖ be the squared absolute characteristic function of the independent digit at place k with its actual multiplier. Thus 0≤fₖ≤1. The squared absolute characteristic function of the entire scalar contribution is bounded by the expectation of the product of fₖ over its unexposed digits, by Jensen. This is at most

    ∏_{k=0}^3 (1/64+(63/64) fₖ).

For the last inequality both sides are multiaffine in the fₖ, so it suffices to check Boolean assignments. If the set A of zero factors is nonempty, the left side equals the probability that every position of A was exposed. This is the probability all low digits above min A vanish, namely 64^(−(4−min A)), at most 64^(−|A|). Both sides equal one when A is empty. This step retains the actual dependence of the top digit. Physical translations contribute only a phase.

At one position k combine the four coordinate factors of its logical lane. Without the multilinear weight this product is a real characteristic function f(t) in [0,1]. It is the characteristic function of an auxiliary independent vector of four digit differences, each replaced by zero with probability 1/64. Its mean over all t is the zero-atom probability (1/64+63/64²)^4 <2^−20, since the four coefficients form a basis of K over the prime field. The mean over nonzero t is no larger. Unavailable positions have f=1. Multiplying the bounds over independent grid words shows that the chi-square divergence of each lane from uniform K is bounded by

    Dᵣ(ρ) = Σ_{t∈K*} ∏_j fⱼ(t λⱼ),

with λⱼ the actual multilinear weight and the indicated available positions. This is Parseval for each normalized likelihood, not an assumption about independence of the physical coefficients. The bound is identical for all 32 logical lanes and uniform over translations. In fact the lanes in the protected groups are independent given the fixed other cells, since the logical coordinates use disjoint grid words. No such independence is required between different branches.

## Endpoint price

Discard endpoints with two or more Boolean components at joint cost at most binom(7,2)·4/Q². If the single Boolean axis is among the bottom six, restrict the principal face accordingly. If it is the high axis with value 1 the principal face is unchanged, and value 0 selects the fallback face. On the face in use, all fixed-axis factors are nonzero. Discarded factors of the preceding product can only increase its upper bound. Absorb the common multiplier into t. The remaining weights are products of independent ratios in K* excluding −1. Changing to independent uniform ratios on K* costs at most ((Q−1)/(Q−2))^6 for a nonnegative integral.

Use the multiplicative correlation argument of images/partial.md as follows. For every node with child functions f,g on K* let A,B be their means and Z the mean of f(t)g(rt) under uniform t. The functions extend to characteristic functions on K with values in [0,1], also after multiplying dilates. Then 0≤Z≤min(A,B), EᵣZ=AB and Varᵣ Z≤Q min(A,B)/(Q−1)². Indeed each nonconstant normalized multiplicative Fourier coefficient of a characteristic function is bounded by √Q/(Q−1). This follows by averaging the nontrivial Gauss sum on point masses, with zero contribution from a mass at zero. Squaring the Gauss sum and substituting one frequency divided by the other gives Q, since the inner additive sum is Q−1 at ratio one and −1 otherwise. Parseval on the multiplicative group bounds the variance by the product of this squared bound with the squared-mean integral of the other function, at most its mean.

Compute upper moments recursively on the pattern of available columns. For a single available column set M(k)=2^(−20k) and use one for an unavailable column. Split the list into consecutive halves, omitting fixed Boolean axes. If a half is entirely unavailable return the other half's bound, since multiplication by the corresponding ratio permutes t. Otherwise set

    M(1)=√(M₀(2)M₁(2)),
    M(k)=√(M₀(2k)M₁(2k))+binom(k,2)·2⁻¹²⁷√(M₀(k−1)M₁(k−1))  for k≥2.

Indeed, condition on all earlier ratios. Expand z^k around AB using the largest second derivative on [0,√(AB)]. Integration kills the linear term. The remainder is at most binom(k,2)·2⁻¹²⁷(AB)^((k−1)/2). Apply Cauchy–Schwarz on the earlier ratios to each term. In particular the two children are allowed to share every earlier ratio.

The integral of Dᵣ is bounded by (Q−1)((Q−1)/(Q−2))^6 M(1) on each indicated branch after dividing only by the probability of its axis class. law.py gives upper bounds 2^−165 for the full face, 2^−88 for any single lower-axis loss and 2^−45 for the fallback. Here the weaker fallback price is multiplied by the probability 1/Q. Discard the remaining endpoints with 32 Σᵣ Dᵣ>2^−12. The total cost, with the earlier discard, is bounded by

    binom(7,2)·4/Q² + 96·2¹² ((1+1/Q)2⁻¹⁶⁵ +(12/Q)2⁻⁸⁸ + (1/Q)2⁻⁴⁵) < 2⁻¹⁴⁶.

The functions defining this test use only the endpoint and deterministic availability. No selection price or change-of-grid density applies to the discarded raw endpoint mass.

## Moment and assembly

Write F(t) for the full comparison grid moment of one radix-64 word and M(t)=F(t)^32 F(2t)^96. Use s=.000103 on the principal branch and .000060 on the fallback. Each pair of logical lanes has chi-square divergence at most (1+Dᵣ)^2−1≤3Dᵣ from uniform. Its bijection to eight physical outputs preserves divergence. For physical weight w let Y be the exponentiated energy of these eight words at 3s. Then

    E Y ≤ η⁸ F(3ws)⁸ + √(3Dᵣ)·√(η⁸ F(6ws)⁸)
        ≤ η⁸ F(3ws)⁸ · (1+3√(3Dᵣ)).

The first inequality uses Cauchy on the centered likelihood, and η for comparison of a uniform field word to the grid. The second uses the checked numerical bound (ηF(6ws)/F(3ws)²)^8 < 9. Multiply over the 16 independent lane pairs. After the one-third powers, the total log excess above η^(128·3) M(3s) is at most

    (1/3)·3√(48·3·2⁻¹²) < .19

by Cauchy, since the sum of Dᵣ over the 48 pairs is at most 2⁻¹². The response proof permits this charge in each of its two moment branches because it is uniform in the translations and the reserved law is unchanged. The bound holds pointwise on the common retained endpoint set.

The reference opening charge in split.py is η^(128·7) M(s)^7. Replacing three factors of M(s) by M(3s) costs at most exp(6.50), or exp(2.17) on the fallback. Replacing the other four by the fixed U bound costs at most exp(.55), or exp(3) on the fallback. These values come from law.py, using upward and downward rational bounds throughout. The four-row η factors can be left in the upper bound. The three principal response exponents including the reference charge are 96+7.35, 96+6.85, 96+6.81. Averaging and deducting 6.50+.19+.55 leaves 95.76333… . The three fallback exponents are 81.57, 81.07, 71.89 before deducting 2.17+.19+3. Therefore the sum of all charges is at most

    2⁻¹⁴⁶ + exp(−95.76333…) + exp(−72.81666…)/Q < 2⁻¹³⁸.

An alternative, without the fixed U cutoff, is to require its pre-T₄ subprobability exponential moment at .000103 to be at most M(.000103)^4 exp(.55) on the principal set, and the corresponding integral at .000060 to be at most M(.000060)^4 exp(3)/Q on the fallback. One can retain any earlier-source restrictions on which these are proved. These are integrals over earlier leaves and endpoint coins before selecting the L5 nonce. This substitution works because the preceding bounds are uniform on these leaves after applying the rank and admission charges. With no fixed U cutoff use the first form of the result including the signed C₅ correction.

Run python3 -B law.py for these constants and the independent comparison inputs given in [terminal.md](terminal.md) for the response prices. All printed logarithms are diagnostic. The actual tests use rational square-root ceilings, positive Taylor sums through degree 35 and an upper remainder of twice the first omitted term at arguments in [0,2].
