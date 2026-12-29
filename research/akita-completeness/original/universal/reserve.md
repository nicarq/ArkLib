# L3 without any projection test on the first 36 low products

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Fix the original input and query before setup. Use the **two strong root tests** of [retain.md](retain.md). Assume either the local rank increments in [shape.md](shape.md) for all 84 low targets or just test 1 of [arbitrary.md](arbitrary.md). Neither choice requires a test of the values of F, the L1 point or any of the low products E below. Use the pre-mask matrix test of [gram5.md](gram5.md), replacing its limits by this table, in millions. For each pair choose any triple that fits.

| T | L with R=T | L with R=T/4 |
|---:|---:|---:|
| 40 | 2.68 | 3.03 |
| 50 | 2.50 | 2.95 |
| 60 | 2.17 | 2.87 |
| 70 | 1.84 | 2.79 |
| 80 | 1.51 | 2.66 |
| 90 | 1.20 | 2.35 |
| 100 | .88 | 2.03 |
| 110 | .56 | 1.69 |
| 120 | .30 | 1.25 |

Specifically, omit X₂ rows 24 through 28 when forming G, and bound tr G by T, ‖G‖ by L and tr(G²) by RL. On the event of these tests the joint probability of reaching L3 with score below 1/40, plus the exhaustion contribution of the rest of this event, is **less than 2⁻¹³⁹**. A proof for every input would still have to count bad admission on the complement. All rank conditions refer to the actual setup maps and are used only in the argument. No new protocol randomness is used.

Run [reserve.py](reserve.py) with the prerequisites of [padding.md](padding.md), [keep.md](keep.md), [shape.md](shape.md) and [gram5.md](gram5.md). The normalization step is proved for arbitrary finite weights in [Normalized.lean](../Normalized.lean). The other implications are written mathematics. The script verifies the numerical bounds.

## Which averages are needed

Use the seven groups of [grouped.md](grouped.md), with no eighth group. Let E be the 36 T₂ products on rows 12,13,16,…,22 and bands 0 through 3. Call all other T₂ products U. Each E product supplies eight cells in one tile of eight columns. Its tile is given by (30+10r+b) mod 64. All 36 such tiles are distinct, so at most one E cell occurs in each column.

1. For estimates of bounded exceptional events involving just the images, use the seven marginal comparisons of [together.md](together.md). In particular this applies to the high-frequency events of [spectrum.md](../l3/spectrum.md) for every column with at least four actual nonstructural images. The statistic R in that proof involves only those images. Its implication for rejection holds for every realization of the remaining contributions.
2. For the exponential calculation use [shape.md](shape.md) or the last paragraph of [arbitrary.md](arbitrary.md). At the real earlier observation through the L2 mask and opening, the U in **one group** is free with that group's E and X₂ fixed. The common projection loss is below 2⁻¹⁷¹. We will never need U to be free with E in *other* groups fixed.
3. After removing U, keep the actual E and all X₂ data outside the donor segment when applying [keep.md](keep.md). Use the good-path domination from the two rank indicators in its affine tree, before its final total variation conversion. These indicators depend on the earlier readings, F, the actual T₁, the two first compression maps and the B₁ candidate. The direction constraints for E use its multipliers only. No E value or U value enters these indicators. In particular they may be retained in step 2. Their total cost with the earlier comparisons is bounded here by 2⁻¹⁶⁵ plus 2⁻¹⁸².
4. On the resulting comparison E is still computed on the true setup prefix. Its multipliers use the fixed X₁ rows, the L1 point and F. At the end we use [grouped.md](grouped.md) on this prefix at fixed L1 point. No independence between E and the non-donor translations is needed.

## Cutoffs and missing cells

Use n=4 images at 80≤j<240 and n=5 elsewhere. A column is marked if it has an E occurrence, even if that occurrence is structurally zero. Write x for the energy of that cell. Use tᵢ from [tiles.md](../l3/tiles.md). Bound x by t₁ where present. For the actual m nonzero U cells require energy ≤tₘ. On columns having fewer than four actual images also require total real image energy ≤t₃. These are marginal comparisons in step 1. Where appropriate the stronger cutoff using the actual number of images implies t₃.

For the 40 donor-opening columns 192≤j<232 use two additional cutoffs. In unmarked columns bound the sum of U energy and the opening energy o by tₘ₊₁. On marked columns require just o≤t₁ in addition to the preceding cutoffs. Their costs use the [protected face](../terminal/early.md) with m images or with no images, respectively. For the former one may use step 2 at fixed X₂ and then drop E, and for both cases use the donor comparison with the L2 point fixed. Charge at most twice 2⁻¹⁶⁰ per such column before the common densities. The combined allowance of 1600 cutoffs covers 512+288+512+80.

Complete missing cells by the independent restricted energies of [padding.md](padding.md). The increase of tᵢ between consecutive indices is large enough to preserve all U and augmented cutoffs. At fewer than four real planes the spectral price D at the actual energy is bounded by the average of C on the enlarged column plus 1/20000. The added variables only enter this numerical inequality. For each missing cell include its density ρ from padding.md in the column normalizer below. This places the density *inside* the geometric mean, even if missing cells concentrate in a single group.

## Separating one reserved cell

Fix the grade and the norm bin of gram5.md, using b=7, and a from the quarter-integer schedule in the checker. Let v denote the contribution other than image energy. It includes the response, the opening when present and a binary cap of 224 at 80≤j<272. Work in bins of 50 with upward rounding. Put

    Kₙ(v) = E_grid 1{Tₙ≤tₙ} 2^(a C(v+Tₙ)).

Here Tₙ is the sum of n independent digit-plane energies. In the numerical upper bound round Tₙ and v up separately. For the one-cell law let cᵢ count the outcomes of energy in bin i after imposing t₁. Use the positive integer weights wᵢ of ratios() in the checker and define

    Z = Σ cᵢ wᵢ / 2⁵¹²,      Pᵢ = wᵢ/Z.

Thus Σ cᵢ Pᵢ / 2⁵¹² = 1 and Pᵢ≤2¹²⁸. On a marked column use the envelope

    Jₙ(v) = maxᵢ Kₙ₋₁(v+50i)/Pᵢ.

Then the U expectation at a retained E value in bin i is at most Jₙ(v)Pᵢ. The script rounds the reciprocal weights up at scale 2¹⁹². No smoothness, monotonicity or probabilistic model is needed for the chosen wᵢ. The envelope is increasing in v. Use Kₙ on unmarked columns. For an unmarked donor opening keep the inner cutoff T₄+o≤t₅ instead of the separate T₄ cutoff, as in early.md.

## Normalizing before taking the group comparisons

At the fixed earlier data let Mⱼ be the preceding K or J factor, including ρ for each missing cell. In particular Mⱼ never uses a measured E value. It is positive. Write Mₖ for the product over group k and B for (∏ₖ Mₖ)^(1/7). Let Yₖ be the product in that group of the exponentials of the enlarged prices, with its own enlarged cutoffs. For the ordinary, unmarked donor columns the augmented cutoff suffices. On the bad-score event with all original cutoffs the added cells satisfy these indicators for every completion. Jensen in the additions, followed by the arithmetic-geometric mean inequality, gives the pointwise majorant

    2^(−a·512·(.975−1/20000)/7) E_additions [ B · (1/7) Σₖ Yₖ/Mₖ ].

Indeed the factors Mₖ cancel in the geometric mean. See normalized_event and normalized_grid in [Normalized.lean](../Normalized.lean) with natural logarithms of the factors. The majorant is nonnegative elsewhere. We may drop all score, spectral and image cutoff restrictions outside the individual Yₖ after this step, keeping the common earlier indicators. In particular this argument does not take an expectation conditional on passing a future rank test.

In summand k apply step 2, drop the projection indicator after use and extend the independent U readings in that group to digit grids. The density for all 300 products would be below 1.001, so that bound suffices. The Mₖ denominator cancels the envelopes and the density costs of completing missing U cells. A missing E cell already has an independent added energy, so E P on that restricted grid is at most ρ, canceling the remaining density in the denominator. The remaining factor in addition to B is just

    Aₖ = ∏ 1{x≤t₁} P_bin(x)

over retained nonstructural E cells of group k. This is the only place where its E values are needed. It suffices to bound each of the seven expectations of B Aₖ by the same number.

## Averaging the five donors and the endpoint

Use the original L2 first-passing comparison, then step 3. Aₖ is preserved, as are the grade, norm bin and the pre-mask matrix test, the latter two being evaluated without the actual five raw rows. The indicator for the good endpoint and the first ten paired projections in [first.md](../terminal/first.md) is determined by retained data. Earlier exclusions for the low costs, grade and last high-plane atom use their original unweighted event prices. In particular the high-plane excess is removed on the true law before the exponential estimate. No such price is multiplied by Aₖ.

Repeat the low and high comparison and the opening-face split of [m5.md](m5.md) with all data outside the five donors retained, using no omitted windows. Every factor is raised to power 1/7. Protected columns use power 2/7 and a square root. For donor openings use 4/7≤1 on the independent opening grid. Unmarked donor openings give K₅ at the remaining response and binary cost. For marked ones the expectation before the seventh root is bounded by

    Σᵢ cᵢ J₄(v′+50i) / 2⁵¹²,

where v′ excludes the opening. Here cᵢ arises from the cutoff o≤t₁ on the **opening**. The maximum defining J₄ stays inside this last sum. In the code 4,5 indicate K, 14,15 indicate J and 24 indicates this last average. Each is nondecreasing. Apply the quadratic splines of [shift.md](../l3/shift.md) with these arrays and the exact seventh-root comparison of [dense.py](dense.py). The opening majorants use upward steps of 100 with the extra 300 on four-image columns for the binary cap.

The 240 fixed columns from j≥272 have 128 marked. Of the remaining 72 fixed columns, 32 are marked with a binary cap, 16 unmarked with that cap and 24 marked with that cap and a donor opening. Pay the greatest additional half-power cost of 64 ordinary protected columns or 16 binary ones, maximizing also over both mark types. A protected column cannot itself have an opening. These are the fixed and fee calculations of plan().

After these integrations the only L2 mask dependence is through the grade and the bin. Use the uniform grade and translation calculation of gram5.md before dropping the matrix test. For each bin and grade the remaining prices are functions of the earlier data, the point and the bin and grade parameters. Keep Aₖ as a common weight in all earlier expectations.

For the opening expectation use the strong root comparison including the independent actual quotient. Thus **all ten** initial rows, including row 6, enter the paired estimate. In the first.md and [basis.md](../terminal/basis.md) Hölder split give each of the 15 remaining non-donor rows weight 1/15. For the twelve rows 10 through 13 and 16 through 23 include the entire initial ten-row factor raised to 5/4. Keep the paired good indicator there. In the other three factors drop the indicator. Each of the fifteen integrands includes Aₖ to the first power. This recovers exactly the required product.

As in gram5.md the twelve selected rows do not change under the internal triple variations in the first ten rows. E also remains unchanged. In particular it only reads F and the fixed-row openings of X₁. The preliminary substitutions of [keep.md](keep.md) leave all these rows as fixed-prefix readings or independent T₁ grid digits. Drop the L1 selection indicator after applying its one-proposal domination. Drop the root rank indicators after substituting B₀ and the actual quotient. T₀ is now independent of the true setup prefix and hence of E. This order permits the first.md pair calculation at fixed E. Use its uniform bound and forget the paired test. Among the initial 80 prices there are 32 marked. For each remaining factor the fresh L2 point is independent of E and the fixed row prior to its opening. Apply basis.md at exponent 15. Nine out of those fifteen rows are marked. In the three factors with no initial-row price the same endpoint comparison is valid directly, since retained or substituted rows are bounded at the vertices and use no L2 point. After integrating the endpoint only Aₖ remains. No knowledge of E was used to choose the norm or variance parameters.

On the true prefix at fixed L1 point apply step 4. Each of the ≤8 E products in one group supplies eight distinct cells, so Aₖ≤2^(64·128). The rank exception from grouped.md of less than 2⁻¹⁸⁰⁰⁰ therefore costs less than 2⁻⁹⁸⁰⁸ here. On the independent grid the expectation of Aₖ is exactly one. The density plus this exception is below 1.01. The root tests on the input and returned proposal never require a density conditioned on passing a test of E. This explains why no rank of E on the leaf retaining X₂ is needed.

## Final arithmetic

Use the 18 variance grades of gram5.py with its convex upper bound for their sum. The schedule in steps selects a tilt for each of the 15 norm ceilings and each variance grade. The first bin saves at least 150 bits on the integrated grade law before common fees. At the lower boundaries 7000,7500,…,13500 use respectively k=6,5,5,4,4 and then k=3. Use k=1 for overflow. On each triple in the table the sum of the saved exponent and the powered grade exponent is at least 154. Use 18^(1/k)≤3 for finite later bins. The whole later-bin sum costs at most 3·512·15·2⁻¹⁵⁴. None of these grade estimates selects a triple after observing the masks.

Charge the .00005 shift and ρ for at most 720 missing cells within B, at total cost below 1.05 by verify(). The two 1.05 factors are this fee and the T₀ grid. Ten 1.01 factors cover the two first-passage comparisons, T₁ and U densities, opening likelihood, pair likelihood, Aₖ and slack. The sum including the four earlier rank allowances, the unconditional exceptions, 2⁻¹⁵⁷ for the paired projections and the actual retry bound is below .879 times 2⁻¹³⁹. These charges apply to the intersection in the statement only.
