# L3 phase and individual opening estimates without the prefix lift

Fix the request, point and returned root mask in the [original experiment](../Challenge.lean). The following two uses of the lift in [broad](broad.md) can be removed.

* The entire ordinary first-harmonic estimate of [pairbound](pairbound.md) only needs T onto, with **no restriction on where this is realized**. In particular it needs no conditional setup law given T. This is a marginal estimate after the response and opening steps, at all thirteen scheduled grades.
* If T is onto from big slots [640,2560), the individual-row Jacobian test of [star](star.md) and the pre-point divisor test of [divisor](divisor.md) have their original bounds. No independence of D₀ and no correction through the upper quotient is required.

In the 13,000 argument keep the remaining estimates at their original allowances. Then using the new phase prices the bound for its covered event, including the retry term, is **below .754·2⁻¹³⁶**. This is a conditional arithmetic implication. In particular the joint paired-opening comparison for the eleven rows and the integrated response with all its translations and live faces are still required. [Cut12](cut12.md) alone does not give the latter. The larger ordinary radii and the unrestricted L3 field remain open. There is no change to an observation or test in the prover.

Run [openpoint.py](openpoint.py) after the checks of [wholelow](wholelow.md), [phasegain](phasegain.md), [pairbound](pairbound.md), cut12, star and divisor. The checker verifies the costs and address counts. The probability comparisons below are written arguments.

## First harmonic on the earlier marginal

Use the prospective masks and the phase term with share τ=.30 exactly as in phasegain. Its evaluation needs only the actual low Z₁ marginal once all other indicators have been discarded from this factor. The same argument applies if the earlier comparison generating the residual translations keeps those low digits with their upper marginal. No independence between the translations and those digits is required. As in phasegain, all translations in this term are sums of the actual non-donor cells acted on by their prospective masks. In particular the cells are determined before the prospective L2 masks. The grade and the angular offsets can be fixed at the donor masks.

Retain Z₁ low columns only for c outside [128,195). By [Stock.foldParts and raw_lengths](../StockFold.lean), the root T digits end at big slot 109·256+128 and the entire suffix ends before 109·256+195. The root response and opening are fixed given the returned mask, input and query. Thus in every retained column the shifts outside the 44 raw slots are fixed with no observations of setup. Apply the 44-row proof of wholelow on the **unconditional** T marginal. It uses precisely these fixed shifts in its word calculation. Omitted columns have zero frequency, even when a word meets both kinds of columns. There is no need to substitute the root B product, or to observe the root D or A product. The usual density below two and the prospective L1 comparison are external to the phase price. The joint letter bound 1.001 and the single exclusion below 2⁻³⁴³ are unchanged.

For a source cell p from 0 through 1023 use each response row r below 12 where 1024r+p=48c+y for a retained c and 0≤y<16. The sets of mask rows and sizes of the resulting groups are

    rows       0,3     0,3,9     1,4,10     2,5,11
    size        48       304        336        336.

There are no repeated low cells. Split by Hölder with weight f equal to group size divided by 1024. At a fixed grade let the positive tilt at p in the group be qₚ=βdₘ/(τf) from phasegain, with j=(3p+1) mod 512 and m=6 for p<192 or p≥704, otherwise 5. Write C(d,q) for the upper log₂ price of the d-pair comparison in phasegain.cost on the whole group, with the vector of tilts q. Charge the group

    τf C(1,q)                                          for two rows,
    (τf/2) [ C(1,5q/7) + C(2,7q/5) ]                 for three rows.

Indeed expand the exponential of the weighted sum of cosines in powers and characters. Integrate the independent prospective masks before applying wholelow, dropping all unneeded characteristics in absolute value. At a resulting frequency array let a be the mean square of the real conditional mask characteristic on one uniform grid, with a common mask for all cells. The two-row case costs at most a, and the three-row case costs at most a^(3/2), besides the common density. For a monomial of total degree h write the latter as the geometric mean of (5/7)^h a and (7/5)^h a². Cauchy on the positive series gives the two comparisons in the displayed charge by [cohort](cohort.md). All other phase, cosine and quantile bounds are unchanged. The earlier density is paid once across these groups.

For each grade the original exponent lower bound in pairbound already includes its old phase price. Multiply its probability charge by at most the upward power of two for the positive part of the new minus old price. The script includes the grade probabilities, the final failed grade, the common factor four, the low-digit exclusion and both terms of divisor.existing. The resulting fraction of 2⁻¹³⁶ is less than .754. In particular the new estimates require no additional exclusion budget.

## Jacobians and exceptional divisors on the original law

Now assume only T onto from [640,2560). These are tests of the actual pre-point rows. The [partial donor](cut12.md#a-partial-donor-retaining-row-9) is used for bounded events, with its price below 2⁻²⁰⁰. In particular its Y products are available together with F. Discard any extra observations when using just this marginal.

For response rows 0 through 11 in star discard columns [129,141), 151,152 and [184,195) except 191. Substitute B₀ by the high correction of cut12 and retain the first 256 big slots. As in [dshift](dshift.md), none of the selected columns uses D₀ or A₀, and after dropping the correction indicator the remaining shifts can be held independently of T. Choose nine complete low groups in each row as in stars() of the checker. The ascending-column argument of star applies because the chosen raw word groups start at plane zero and only affect their own and the next column. The two disjoint stars in each still cost 2⁻¹⁰ each conditionally.

For opening rows 14,15 the [interior O₁ estimate](../terminal/raw.md#independent-low-digits) uses only T and the first 256 slots, now independent on their actual marginal. Omit the other root readings entirely. Rows 16 through 22 still use the uniform prefix marginal for the first contributing fixed product, with zero rows treated separately. For rows 23 and 29 use the raw faces of star from the Y marginal. The total pre-point failure bound stays below 2⁻¹⁷¹. In particular each required Jacobian can be chosen from its own row as before.

For the pre-point property of divisor keep all low-axis tests. They use only individual faces, available by the same arguments. For high axes in rows 16 through 23 the fixed products and any needed late products still have exactly the marginal required for the eight shifts. In rows 14,15 use the two interior faces or the interior face with a held fixed product, as in divisor. In row 29 take face zero as before. Its partner, according to the selected high bit, has index 1,2,4 or 8. On the partial donor, after fixing other raw products and all other Y cells, **at least 56** of the partner's 64 entries are held, independently of the entire first face on the comparison grid. More precisely indices 1,2 are disjoint raw cells, 4 uses the middle A₁ except on the eight omitted endpoints, and 8 uses compression cells determined by the retained reductions and prefix. The first face uses complete independent digit positions with all its other letters free. The affine-relation test can therefore be made on 56 entries only. There are at most two free K values in the span of the partner and the constant vector, so the probability is at most

    (1+64²) 16^(−4·54).

This still gives the original 2⁻⁷⁴ pre-point allowance, hence 2⁻¹⁸⁹ jointly with the exceptional endpoint collection by its conditional bound at every pre-point history. The calculation never substitutes a grid conditional on that endpoint event. It does not address the separate integration of the response through the missing columns.
