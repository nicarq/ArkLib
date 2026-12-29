# Six upper tails on the output of L2

**Retired on unrestricted inputs.** [Block 315](singlefloor.md) disproves the type-10 maximum requirement. [Block 1022](thirdfloor.md) disproves its third-count requirement.

**What this removes.** For the L3 field of [Stock.Challenge](../Challenge.lean), one need not fit a law at thousands of thresholds, assume native surjectivity, or supply any 48 positions. The six tests here suffice on the fresh law in [ActivityLaw](../ActivityLaw.lean), together with the [no-source estimate](../inactive/admission.md). The six probability estimates cannot all hold, even though the prices and the reference calculation below check. This route only uses the original proposal and fixed parameters.

## The six events

Fix a table and ordinary query before the common setup. Draw one prospective attempt at each of the first three folds and use their actual points, including the fresh endpoint in [DrawLaw](../DrawLaw.lean). Keep only S, three passes, with a>0. Do not normalize. In each column use the energy V of [the actual layout](../columns.md), including the 224 allowance on 80…271. There are two types. Type 10 consists of columns 0…79 and type 9 of 80…511.

For tile ⌊j/8⌋, take its first occurrence among X₂ rows 16…22 of [grouped](grouped.md), in increasing row order. This is a product **of** X₂ yielding one plane **in** X₃. Mark a column structural if this occurrence has a structurally zero source row, i.e. its linear rank there is zero. This depends only on the fixed request and root proposal. Do not use the accidental vanishing of a product.

For each row of the table, let N count columns **of that type** with V strictly above the applicable cutoff. The sufficient bound on the fresh mass of S, a>0 and N≥k is **2⁻¹³⁶/80 per row**. No condition on the spectral tests below enters these events.

| Type | k | Ordinary cutoff | Structural cutoff | Model slack in whole bits |
|---:|---:|---:|---:|---:|
| 9 | 1 | 63,400 | 60,900 | 23 |
| 9 | 2 | 58,250 | 55,900 | 34 |
| 9 | 3 | 54,650 | 52,400 | 0 |
| 10 | 1 | 69,050 | 66,350 | 23 |
| 10 | 2 | 63,550 | 61,050 | 33 |
| 10 | 3 | 59,750 | 57,350 | 0 |

An alternative sufficient condition is that the **average** fresh probability over distinct k-subsets of the type that all chosen columns exceed their respective cutoffs, together with S and a>0, is at most

    2⁻¹³⁶ / (80 · binom(m,k)),   m=432 or 80.

Indeed the sum is the expected binomial coefficient binom(N,k), which dominates the event indicator. [Counts.subset_count](../OrderLaw.lean) is the finite expansion. There is no independence requirement. Using the actual count event can be much cheaper when many columns exceed at once.

## Deterministic charge

Use C from [pairprice](../l3/pairprice.md), U from [the unconditional table](../l3/review.md), D the running maximum of (U−C)₊ as in [threeactive](threeactive.md). All are in billionths at multiples of 50. Round energies upward. Each structural cutoff u is the largest multiple of 50 for which U(u)≤C(t), t the corresponding ordinary cutoff. Thus a structural column below or at u always costs at most C(t).

On nonstructural columns use [spectrum1](../l3/spectrum1.md). Outside E₁ the cap is C(t), and on E₁ it is C(t)+D(t). Keep at most four E₁ failures per group, exactly as in [threeactive](threeactive.md). Its additional charge, including the rank exception, is below .00755·2⁻¹³⁶. For clarity, on a first-pass path the first attempt also supplies the reached mask. Thus the reached grouped upper bound applies to the fresh submeasure by restricting to first passes. The assigned products cover all tiles, including those assigned twice to a single group. Each group's nonstructural eight-plane products have independent grid domination **within that group**. The digit grid is independent across the eight planes, so the fifth failure costs at most 1.001 binom(8m′,5)·2⁻¹⁷⁰ for m′ tiles. The group sizes are 6,8,10,10,10,10,10. No between-group independence is used.

All type 10 columns are in groups 0,1,2. Consequently there are at most 12 failures there and at most 28 in total. Suppose none of the six counts exceeds its allowance. For a type of size m with ordinary cutoffs t₁,t₂,t₃ write Cᵢ=C(tᵢ) and Dᵢ=D(tᵢ). If the type has F failures, its price sum is bounded by

    (m−2) C₃ + C₁ + C₂ + (D₁−D₃) + (D₂−D₃) + F D₃.

To see this, pay C₃ throughout and D₃ at failures. At most two columns need an increase to level 2, at most one the additional increase to level 1. Use both increases in D even if those columns passed. The same count works for structural and ordinary columns together because their three cutoffs are ordered consistently.

The two type totals in billionths are at most 336188595976+364636703 F₉ and 148125343898+744175091 F₁₀. Thus the average price is at most

    (336188595976 + 148125343898 + 16·364636703 + 12·744175091)
      / (512 · 10⁹) = 249539114107 / 256000000000 < .975.

By the rotation union bound this pays L3. Adding the six events and the spectral exclusions costs at most (.075+.00755)·2⁻¹³⁶ on a>0. This is below the .085 allowance. The [fresh transfer](../ActivityLaw.lean) combines a=0 and a>0 before passing back to reached histories.

## Arithmetic and the reference column

Run `python3 -B sixlimits.py` here. The last column of the table is a diagnostic only. Take the independent packed-plane model of [orderprice](orderprice.md) with h=1024. Let q be the larger of the reference tails using n planes at t+1−h and n−1 planes at u+1−h. The slack is the greatest integer b with

    2ᵇ · qᵏ · binom(m,k) ≤ 2⁻¹³⁶ / 80.

This includes the upward rounding in the reference calculation. The triples have less than one bit of slack in that model. No numerical slack from this model is used on the true law. The [many-threshold test](threeactive.md) permits more slack but asks for a weighted moment over a range of energies. Either test can be used independently.


## Lean boundary

[Threshold.six_bound](../ThresholdLaw.lean) proves the price inequality for any report satisfying the six cap implications and the two spectral failure limits in `Report.valid`. [Threshold.third_of_six](../ThresholdLaw.lean) takes a report for every actual fresh draw and endpoint. Given the zero-source bound, the spectral exception bound, the six probability bounds, and the pointwise implication that the report is valid and bounds rejection off the exception on active paths, it proves `exceptional f r 3 ≤ 1 / 2 ^ 136`. It uses [third_of_activity](../ActivityLaw.lean) to account for first passes. The actual spectral comparison, the zero-source estimate and the construction of a valid report dominating rejection are written calculations. The six true output tail bounds remain to be proved.

## Restricting the events

On each active root one may also exclude the [specified middle patterns](middlepredict.md). Let E combine them with the spectral failures above. Use .00040·2⁻¹³⁶ for the additional union and .00795·2⁻¹³⁶ for E. Let G be any other test that proves admission at least 1/40 on active draws outside E. One can always take G false or include the [direct energy test](fallback.md) with its hypotheses checked on the actual draw.

[Threshold.third_on_residual](../ThresholdLaw.lean) uses the sum of the six **active** masses restricted to ¬E ∧ ¬G. It requires `certified`, the actual price implication on that complement and the admission implication for G. The total of this sum, the active mass of E and the no-source admission failure must be at most .992·2⁻¹³⁶. No split into equal allowances is necessary.

* For any input, [third_with_absence](../ThresholdLaw.lean) allows .70805·2⁻¹³⁶ for the sum using the [sharper no-source price](../inactive/spectraladmission.md) of .276·2⁻¹³⁶ and the exclusion price above. The six original allowances total .075·2⁻¹³⁶.
* If even one native block with index below 1013 is nonzero, [absent_zero](../ThresholdLaw.lean) gives zero mass to the no-source branch. [third_of_occupied](../ThresholdLaw.lean) therefore allows **.98405·2⁻¹³⁶** for the sum, with only the exclusion and price assumptions. This applies for N≥12 by counting, regardless of rank. It also applies to single-block inputs at those indices.

The comparisons, the cost of E and the residual probability bound are separate obligations. The Lean theorems do not infer these estimates from setup independence.
