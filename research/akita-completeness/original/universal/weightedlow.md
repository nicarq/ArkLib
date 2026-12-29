# Remove the realized low plane from one weighted40 test

Work in the fresh submeasure of blocklow.md and use the unrefined quadratic base of universal/weighted40.md. Fix any input, ordinary query and passing root proposal. In each cohort a=0,…,7 suppose there are 7+1{a<4} nonzero prescribed X₁ rows t<65, and 5+1{1≤a≤4} late rows 65≤t<109 containing an entire active native packet, all with t≡a mod 8. This is the full line of universal/bipartite.md. In particular it applies to every input with all native slots nonzero at arbitrary rank, with the root exception below. The smaller uniform counts in weightedlow.py give alternatives.

Write wⱼ=60 for j<240 and 25 otherwise. Let D′ⱼ be the actual sum of D at cells 171j mod 512 and its translate by 512. Let M′ⱼ use the middle energies at 171(j−1) mod 512 and its translate by 512. On the fresh law except for mass below .009·2⁻¹³⁶,

    Σⱼ wⱼ (D′ⱼ−9632)² / (512·10⁹) ≤ .308685.

Thus a sufficient remaining test uses just the pre-mask base and the middle plane. Require

    base ≤ .490,
    Σⱼ wⱼ (M′ⱼ−9568)₊² ≤ 21200·692².

Indeed 21200 is the sum of the weights, and by the triangle inequality the correction of weighted40 is at most

    (√.308685 + 692 √(21200 / (512·10⁹)))² < .485.

The checker uses the exact first term before rounding. The middle test uses the actual physical pairs. It does not replace them by two independent planes. The mass of the union of the remaining two failures on three successes is open. Keeping the .004·2⁻¹³⁶ opening and high exclusions of weighted40, .979·2⁻¹³⁶ suffices for this union with the .992 fresh allowance for the third field. For the conditional input version include undesired root proposals in the unpaid mass unless covered by the root exception. Fully occupied inputs have [positive structural activity](../inactive/admission.md) on every passing root proposal. This is a written result with arithmetic checks.

## Realized weighted estimate

Split the wrapping cohort and use all n=128 or 64 cells in each of the nine parts. For d=2 in blocklow.md use the actual statistic

    Σₚ w_{3p mod 512} (2Dₚ−9632)².

For its i-th power the shifted Fourier coefficients are nonnegative. At each frequency keep the early and late L2 characteristics. By arithmetic-geometric mean separately over each list one gets an average over pairs, each a power of the absolute early characteristic times a power of the absolute late characteristic, with exponents E and L the list sizes. On the common good submeasure the two chosen products admit the joint comparison of universal/orbits.md, applied just to this one pair. The grid density is at most ρ⁴⁰⁹⁶. The common pair exclusion costs below 2⁻⁴⁰⁰⁰⁰ by its span count and a union over at most 65·44 pairs. In the fully occupied case use the fourth-moment root estimate of orbits once per each of the first sixty rows at cost ≤60·2⁻¹⁵⁸ averaged over fresh root proposals. At a fixed passing proposal the count hypotheses themselves are required.

Use the valuation bins and j of blocklow.md with the minimum taken over all n cells. The two grid integrals multiply, giving price

    √(P_{E−E%2}(j) P_{E+E%2}(j) P_{L−L%2}(j) P_{L+L%2}(j)).

Use this pointwise frequency price before summing the bin masses. Count the cells with weight 60 by the physical permutation. To evaluate the moments on the subgroup of a cutoff, take every second entry of the dyadic cell moments multiplied by the corresponding power of 60 or 25, then binomially convolve the n independent cells. Consecutive differences give the spectral masses, exactly as in blocklow. For a trial integer h and power i the checker verifies an upper bound (4h)^i 2⁻¹⁴⁶ before density, so h bounds the part's undoubled weighted sum of squares at the stated failure price.

Finally (D′ⱼ−9632)² ≤ 2 Σ_{p:3p≡j} (Dₚ−4816)² with congruence modulo 512. Thus the weighted correction from D alone is bounded by four times the sum of the nine h divided by 1024·10⁹. No joint grid across different parts or pairs is needed.

Run weightedlow.py with universal on PYTHONPATH. The first nine rows give cohort, part size, count of weights 60, h and i. Subsequent rows give trial failure exponent per part, count choice (None for the full line), sum of h, correction rounded up in millionths, and admissible integer middle RMS using the unrounded correction. Apply just one trial line and use its corresponding failure exponent in the union bound.
