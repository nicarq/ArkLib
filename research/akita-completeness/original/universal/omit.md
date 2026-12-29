# Keeping an arbitrary one of the 84 low products dependent

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use the original input and query, the two strong root tests of [reserve.md](reserve.md), and its seven groups. Adopt either the [shape](shape.md) or [recovery](recovery.md) tests, allowing one of the 84 low targets outside E to be omitted. The omission is chosen from F as a linear map and the root proposal, independently of the setup. Every such target has a marginal uniform comparison by [together.md](together.md). No claim of conditional independence for the omitted target will be used. All retained targets in its group still require their projection **jointly with the group's E readings fixed**.

Use these limits in millions for the pre-mask Gram test of [gram5.md](gram5.md), with the same 25 rows as reserve.md. The columns bound L in the test tr G≤T, ‖G‖≤L, tr(G²)≤RL.

| T | R=T | R=T/4 |
|---:|---:|---:|
| 40 | 2.55 | 3.03 |
| 50 | 2.24 | 2.95 |
| 60 | 1.85 | 2.83 |
| 70 | 1.51 | 2.61 |
| 80 | 1.18 | 2.28 |
| 90 | .85 | 1.95 |
| 100 | .57 | 1.59 |
| 110 | .33 | 1.20 |
| 120 | .13 | .85 |

The joint bad L3 score and remaining exhaustion cost on this event total less than **2⁻¹³⁹**. Neither rank nor matrix test failure is covered. The original prover still uses every product. Run [omit.py](omit.py) after the earlier checks. The main change is a pointwise inequality that removes eight entries before resampling any retained image.

## A tighter conditional mean

The five masks have 155 active sites on 640 positions before packing. In the notation of [frequency.md](frequency.md) the singleton count nᵢ has period 64. Each list of four consecutive rotations spaced by 16 partitions the sites, so its counts sum to 155. All four have the same weight wᵢ. In the bound for m(310−nᵢ) use 15⁻⁵ for the aliases, as justified there by one odd entry per mask. The weighted mean bound for the sum is a convex average of

    56 Σ_{j=0}^3 m(310−n_{i+16j}),     0≤i<16,

because the 128 weights sum to 224. For any one of these partitions, a tuple of counts a,b,c,d has at most

    choose(160,a) choose(160,b) choose(160,c) choose(160,d)

supports in the enlarged experiment allowing arbitrary splits of 155 active sites among masks. Divide by 2⁴⁹⁰, the actual support count. [Occupancy](occupancy.py) computes the whole sum by sorted tuples with permutation multiplicities, checking the total against choose(640,155). A union over the 16 partitions gives conditional mean at most 10710 except on proposal mass below 2⁻¹⁶⁰. This event is removed before using a variance grade and before applying the bounded-event selection factor. The variance proof uses the original diagonal and covariance bounds, independent of this improvement. In particular no support law invariant under shifts after colex truncation is required.

## Removing the unsupported product pointwise

Write y₁,…,y₈ for the omitted product's digit-plane energies. It lies in one tile. Require each y≤t₁ and the remaining real U energies in each column to have their cutoff at the new number of U cells. Keep the E and spectral cutoffs, including the total real cutoff t₃ where needed. The individual energy and spectral cutoffs follow from the marginal comparisons. For a donor opening without a mark, apply the joint cutoff to the remaining U and the opening, using the projection of precisely those U with X₂ retained. The augmented cutoff is now t₄ after padding. For a marked donor opening keep its separate opening cutoff.

For each tilt a occurring in the schedule round y up to bin i=⌈y/50⌉, put xᵢ=(i−96)/20 and

    hᵢ = xᵢ/5 + a² xᵢ²/16,
    d = min_{1≤k≤24} (158+8 log₂ Σᵢ cᵢ 2^(k(1+hᵢ)) / 2⁵¹²) / k − 8.

Here the whole normalized sum is inside the logarithm, and cᵢ are the one-cell counts with cutoff t₁. The added 1 keeps the exponents nonnegative. On the independent grid of the single product the probability of all eight cutoffs and Σ hᵢ>d is at most 2⁻¹⁵⁸. Charge all tilts by a union bound before using this product's marginal comparison. The script uses an upward bound for d. After the spectral step multiply the eight column exponentials by 2^(−hᵢ) and replace the total threshold by the old threshold minus d, in bits. This is valid pointwise on the retained event, including for negative hᵢ. **Maximize over i separately in every affected column before using the affine projection.** This makes every factor independent of the observed y once the other variables are given.

## Normalizers and remaining averages

Define the following nondecreasing function at the rounding indices of [propagate.py](../l3/propagate.py), including the constant continuation beyond the table.

    H(v) = maxᵢ 2^(a C(v+50i)−hᵢ).

Write Kʰₘ(v) for the grid integral of H(v+Tₘ) with the cutoff Tₘ≤tₘ. Here Tₘ is the sum of m grid cell energies. For a retained E cell define Jʰₘ(v)=maxᵢ Kʰₘ₋₁(v+50i)/Pᵢ as in reserve.md. On the affected columns use Kʰₙ₋₁ and Jʰₙ₋₁ respectively. The two maxima occur in different orders for a reason.

* The omitted cell can depend on all remaining images, so form H **before** integrating any U cells. In omit.py, raw forms the maximum of the tilted payoffs. Only then does maxkernel sum the U grid. Moving this maximum outside the sum would underestimate the upper bound.
* The marked E cell is fixed on the U projection. After integrating U one can take the second maximum to separate its price Pᵢ. This is the order used by overlay. P remains normalized on the marginal E grid and the earlier rank indicators do not use the omitted value.

The same pointwise inequality with the actual y works separately for each permitted completion of missing U and E. For marked donor openings perform the integral of Jʰ₃ over the independent opening o≤t₁ last, keeping both maxima inside that integral. For unmarked donor openings the enlarged cutoff involves three U cells and one opening and gives Kʰ₄ at the remaining cost. The other columns keep their old K,J prices. All new envelopes are nondecreasing and positive, sufficient for [the normalization](../Normalized.lean) and the spline majorization.

The group bound has one additional factor 2^(d/7) after taking the common seventh root. In adjusted the possible roles of the eight affected columns are charged by replacing one complete opening row at a time, or eight of the fixed columns. The five-image case uses the first-ten calculation. The four-image case uses one power-15 endpoint expectation, including the factor 1/15. For a fixed column without an opening, charge the larger of the ordinary cost and the doubled cost divided by two. The original full fee still covers all unaffected protected columns. The binary increment is present exactly where it was before. For an opening on a donor segment the two cases use codes 35 and 54. Taking the largest *increase* in these upper bounds suffices, as the base in each case is the same numerical upper estimate with the affected summand removed. No identification of the affected columns after seeing L2 masks or the grid is needed.

## Arithmetic

Use the same tilts and norm bins as reserve.md with the new conditional mean. The first bin saves at least 145 bits after averaging the variance grades. The same sequence of powers saves at least 154 bits in each later bin with the table above. In addition to the reserve.md charges, include 1.05 times the sum of 2⁻¹⁶⁰ and (512+18)·2⁻¹⁵⁸. This covers occupancy and the individual and joint cutoffs for the single omitted product, including the marginal density. The previous spectral exceptions use only the actual images and remain unchanged. The total is below .898 times 2⁻¹³⁹. The script checks the comparison with 2⁻¹³⁹ in rational arithmetic.

The finite event implication is formalized in [charged_event](../Omission.lean). It allows the selected bin to depend on every other observation. It requires the actual debit and the averaged prices as hypotheses. The affine laws and the numerical bounds remain written arguments with separate checkers.
