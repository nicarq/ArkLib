# One ordinary estimate with 174 images removed

Use the same honest fresh law and input conventions as [critical.md](critical.md). The following sufficient estimate for the third field removes all opening values and 174 image values from a single score. It requires no rank assumption or hypothesis about the capped tail. The remaining ordinary probability estimate is open.

At each successful fresh prefix, before the L2 opening, use the **actual choices** of the following comparisons. Break ties by a deterministic rule and assign any legal indices where an earlier exception has occurred.

* Keep the 126 fixed indices of [spectralbill.md](spectralbill.md) and the selected triple of [endtriple.md](endtriple.md) in each of rows 0 through 5, 10 and 11. Call these 150 indices primary.
* Take the 19 additional late indices of [adjacent.md](adjacent.md) and the five extra indices of [fourth.md](fourth.md), choosing rows 0,3 and one eligible row in each of the three pairs in that note. These 24 indices are secondary.

In each tile use the price D, number of primary images and fee of the 150-image score of spectralbill. Evaluate it as in [sorttile.md](sorttile.md), excluding both primary and secondary images from the residual. Append one copy of HALF in sorttile.py per secondary image in the tile, including possible overlaps. Append the ordinary subset table for any opening of rows 16 through 28. Keep the opening cap on every other opening, and 224 on binary cells. Use the same convex estimate and rounding as there. Call the result A₁₇₄. Run [ordinary174.py](ordinary174.py) after the prior checks. It suffices to prove

    Pr_fresh[three successes and A₁₇₄ > 39/40] ≤ 0.967·2⁻¹³⁶.

The mask choices, setup and earlier observations may all enter the index choices. This score never takes a minimum over unproved selections. A maximum over possible choices is a sufficient alternative. One may instead replace the event by joint failure of this test and the earlier ordinary A, A′ in critical, without additional cost.

To prove sufficiency work on the fresh histories up to and including the opening. The exact selected S₁₅₀ score at X₃ passes jointly with p₃<1/40 on mass below 2⁻¹⁴³ by spectralbill, including its fixed S₉₀ and S₁₂₆ alternatives. This is the history-dependent selection used in the proof of that note. Its estimate on the reached law also applies to the fresh paths. Indeed on the original setup, point draws and all proposal tables, histories with a successful first attempt in each of the three steps are a subevent of arrival using first passes, with identical chosen masks. Equivalently the fresh comparisons need no first-pass multipliers. The exact S₀ adds no failure mass.

The subset bounds fail for the 13 openings at cost below 2⁻¹³⁶/80 by the same calculation as critical (keeping its exact sum in ordinary174.py), and for the 19 late images at cost below 2⁻¹⁵⁰ by sorttile. For the five additional positions use the common exclusion of fourth and its two separate half comparisons. A half is uniform on 64 words at factor at most 12 in this fresh upper bound. The same independent digit estimate as sorttile thus adds at most

    48·2⁻¹⁵⁰ + 2·5·12·255·η⁶⁴·2⁻¹⁶⁶.

No product law across comparisons is required here. Outside these exceptional events each passing pre-opening score implies that one of the exact scores passes by sorttile or outputlaw. Several overlapping tables still bound the same partial sums by summing the corresponding entries.

Apply [OutputLaw.third_output](../OutputLaw.lean) directly with the nonnegative output test G=1[p₃<1/40]. On the left the output mean equals the original exceptional mass by the definition of score, since an earlier stop gives score one. On the right the fresh test only reads the final admission probability. The intermediate choices used to upper bound that probability need never be recoverable from the final witness. Thus no maximum over the 120⁸ possible selections is required. The preceding prices including the proposed ordinary estimate, multiplied by 2¹³⁶, sum to less than 0.992 by ordinary174.py. This proves the required third-field estimate under the displayed ordinary hypothesis.

For A₁₇₄ alone there remain 126 image values. These are 51 in the eight nonsuffix response rows, 40 in the four remaining response rows, 20 in rows 14 and 15, five late low images and ten in row 29. The true Z₂ energies also remain. The score uses no T₂ or opening values of the removed cells, although it can depend on their selected positions.

[DrawLaw.third_of_draw](../DrawLaw.lean) checks this last probability transfer in Lean under the stated hypotheses. Its ordinary test can use the entire setup and three earlier attempts. Its endpoint is averaged separately. The required bounds are 0.967·2⁻¹³⁶ for failing the ordinary test, 0.004·2⁻¹³⁶ for the secondary images, 0.0125·2⁻¹³⁶ for the openings and 2⁻¹⁴³ for passing an exact score below the admission floor.

## Check before using this estimate alone

[drawrange.py](drawrange.py) evaluates every combinatorial choice, even allowing choices that need not have a valid comparison. Each image occurs in just one tile. Track the counts of primary bands for each row, fourth bands for each required group, and low-band counts for each late row. Add up minimum and maximum costs at fixed counts and discard counts unable to reach their quotas. The checker verifies the final multiplicity 120⁸·7⁵·2³·4⁵ and ten assignments by a separate computation. Give it the four runs directories of [outputlaw](outputlaw.md).

Only 14 of 142 saved records passed A₁₇₄ even at the minimum. Both 70-record directories had seven passes. The two single-record native runs had minimum 1.11707 or higher. This is reason to retain the earlier tests and improve the score. It says nothing adverse about admission itself.
