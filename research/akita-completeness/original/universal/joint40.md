# One joint test on forty positions

Fix any request and ordinary query in [Challenge](../Challenge.lean). The following sufficient estimate for the third field removes the separate base tail of [weighted40](weighted40.md). It includes the actual T₂ images, opening and high planes inside a single moment. **The proposed moment fails on [block 315](singlefloor.md#the-degree-40-moment), even after clipping.** No native rank, comparison of image laws, or alteration of the sampler is required for the implication.

Use the first two fresh successes as in [outputlaw](outputlaw.md), without normalizing. At that prefix take a prospective L2 endpoint p and an independent prospective L2 mask tuple. Extend all raw response words z periodically, using the balanced digits

    d₀(z) = (z+8) mod 16 − 8,
    dₖ₊₁(z) = dₖ(⌊(z+8)/16⌋).

Use d₀,d₁,d₂ in the [physical addresses](../columns.md) even off admission. These digits agree with the true ones on admission. Let Vⱼ be the sum of all six packed response energies, all actual T₂ planes and the actual opening in column j, plus 224 for 80≤j<272. The binary cap suffices for the unconditional table [U](../l3/review.md). The opening uses p and X₂, so it can be evaluated even off admission.

Count the four lower response planes, the opening if present and all T₂ planes in n. Choose any center cⱼ≤mₙ before drawing the masks, possibly depending on the setup, X₂ and p. Set Zⱼ=2(Vⱼ−cⱼ) and S=Σⱼ wₙ Zⱼ².

| n | columns | mₙ | wₙ | cutoff Kₙ | bₙ |
|---:|---:|---:|---:|---:|---:|
|9|432|44,368|26|94,000|158,063,620|
|10|80|49,184|35|100,000|480,842,234|

The count is 4 + 1{j<240} + #{0≤i<300 : i+30 ≡ ⌊j/8⌋ mod 64}. For integer V≤Kₙ the checker verifies

    10⁹ U(⌈V/50⌉) ≤ bₙ + wₙ (V−mₙ)₊² ≤ bₙ + wₙ (V−cⱼ)².

It uses the least energy in each bin. Thus on L2 admission, p₃<1/40 forces some Zⱼ>tₙ=2(Kₙ−mₙ) or S>A=4(512·975000000−Σⱼ bₙ)=1569796549760.

## Polynomial and remaining estimate

In the reference law alone take every Zⱼ independently as the sum of 32n independent blocks of four weighted letters 2d²−43 with weights 1,2,2,2 and independent d uniform in [−8,7]. This centers n planes of expected energy 4816 each and sets the high plus binary contribution to 1024. The true choice of centers does not change these reference constants.

Take the monic orthogonal polynomials Pₙ of degree 20 for one reference Z of type n, and R of degree 10 for the reference S. For the actual values put

    G = (R(S)/R(A))² + Σⱼ (Pₙ(Zⱼ)/Pₙ(tₙ))².

Let g₀ be its reference expectation. After checking the U table, run [joint40.py](joint40.py). The exact moment convolutions and monic recurrence as in weighted40 check orthogonality, positive norms and positivity of every coefficient in the expansions about the respective thresholds. The ratios of the squared threshold values to the reference norms exceed 2¹⁵³, 2¹⁵² and 2¹⁴¹ respectively. Using the exact ratios gives 2¹³⁶g₀<.027563. The cutoff polynomials are essential to the price calculation because the quadratic majorants need only hold up to their cutoffs.

The disproved sufficient estimate is

    E_fresh[1{first two successes and X₂ nonzero} G] ≤ 32 g₀.

This average includes p and one mask proposal without requiring L2 passage. Indeed G≥0 always and G≥1 on any L2 pass with p₃<1/40. At zero X₂ the output has zero response, images and opening, so the binary cap alone gives the admission floor. Apply [Stock.fresh_exceptional](../DrawLaw.lean) on the same fresh draw and endpoint, dropping the L2 pass after the pointwise implication. Then 32g₀<.988·2⁻¹³⁶ suffices. The estimate need only hold in aggregate, with no separate bound for the largest column.

At fixed setup, X₂ and p, every term involves at most 40 raw response coordinates. Indeed S has degree two in individual digit squares, and R² has degree twenty. Each digit square is a one-coordinate function modulo 4096. Thus equivalently use the signed Fourier sum of [weighted40](weighted40.md) with modulus 4096, then average over the endpoint and prefix. When the centers are constant each monomial even uses at most 40 digit squares in total including opening and image digits. Centers can be lowered on sparse inputs, for instance by setting cⱼ to the smaller of mₙ and the conditional mean of Vⱼ. This changes the moment being tested and retains the same sufficient bound.

[JointLaw.lean](../JointLaw.lean) proves `Stock.third_of_joint`. Its hypotheses are `coversThird` and an upper bound of .992·2⁻¹³⁶ on `jointCharge`. In this application the test is G at X₂≠0, zero otherwise. The pointwise argument above supplies coverage. The numerical bounds are written arguments with integer and rational checks. The Lean theorem handles the success indicators, endpoint and transfer to the selected output. A proof of the displayed expectation would discharge the residual tail, native and position assumptions **for this L3 estimate**. This method has no separate L2 output type or image rank test, but dependence between all of these terms is now inside G.

## Center check

A fixed choice with smaller bias on the saved records is cⱼ=4816 n+224+224·1{80≤j<272}. The first 224 is a centering choice for the two high planes together. No energy cap of 224 on them is used. Pass a v1 [setscharge](setscharge.md) JSONL file as the optional argument to joint40.py. It evaluates the normalized polynomial squares by integer Horner evaluation on the physical energies, using the 224 binary cap. Of the 142 saved records, 14 had X₂ zero. On the other 128, only 10 had G≤32g₀ with cⱼ=mₙ. With the smaller center all 128 did, with maximum G·2¹³⁶ below .141 and mean below .00789. The records influenced this choice. They do not sample the required unconditioned integral or control rare histories. Even a history exceeding 32g₀ need not be a bad L3 state.
