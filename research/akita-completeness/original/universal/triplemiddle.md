# Consecutive triples in the realized middle energy

Use the unmodified fresh law through L1 success and one prospective L2 proposal as in [steppedmiddle](steppedmiddle.md), allowing intersection with L2 success. Fix the input and ordinary query before setup. Write R for the paired middle statistic in [spectralbase](spectralbase.md). Each entry b separately bounds the mass above the indicated threshold by 2⁻ᵇ.

| Early counts | Active native blocks | Power | Norm sum U | b at 1728 | b at 2056 |
|---|---:|---:|---:|---:|---:|
| None needed | 1024 | 2 | 7849198082 | 3.34 | 4.56 |
| None needed | ≥1014 | 2 | 9448475970 | 2.80 | 4.02 |
| Full | 1024 | 6 | 2966451271 | 18.44 | 22.10 |
| Full | ≥1014 | 6 | 2978751390 | 18.40 | 22.07 |

Full means the intersection with the early coverage of steppedmiddle, namely 7+1{a<4} nonzero prescribed rows with index below 60 on residue a modulo eight at the fixed passing root. This intersection may be removed when every native slot is active by [orbits](orbits.md), charging the root exclusions. The first two rows require no early coverage or restrictions on occupancy within active blocks. No row needs a native rank condition. These are separate fresh estimates. The unrestricted 136-bit middle and base objectives remain open.

## Product estimates at a fixed mode

Keep the 27 physical parts and the early and four low terms of steppedmiddle with the improved tap sampling and label estimates of [mixedmiddle](mixedmiddle.md). Number the late readings 1 through l in order on the cohort, where l=5+1{1≤a≤4}. Every row has at least eleven complete packets, so each has a complete active packet. The late triples 123 and (l−2)(l−1)l are spaced by eight.

At fixed X₂ and a fixed response character, denote the conditional characteristic moduli of the late mask rows by Vᵢ. Then

    ∏ᵢ Vᵢ ≤ (V₁² V₂² V₃^(l−4) + V_{l−2}^(l−4) V_{l−1}² V_l²)/2.

Indeed the geometric mean gives the left side, including the common vertex 3 at l=5. On the full lines also average the early terms to one factor of the full early power. Keep the low terms exactly as in [adjacentmiddle](adjacentmiddle.md).

For a direct comparison the three late factors now have independent reference grids of powers 2,2,l−4. Without an earlier reading apply the [fixed-line comparison](globaltriple.md#corollary-using-the-fixed-line-estimate). With one early term apply [ratiojoint](ratiojoint.md) to the four nonnegative separate functions. The product of the four reference means is priced by the independent grids, with density at most 1.001 since the readings use at most 2048+9·256 words. The additive error is at most 2⁻¹⁶⁵ per nonconstant mode since every modulus is at most one.

For the projected main term its low price is uniform in the parity vector, so the same four-function bound applies to the other factors. For the additive error one can instead use the trivial upper one for this low price at the projection step. Indeed the sampled product is in [0,1], and parity projection is an average at fixed parities. Thus the error remains 2⁻¹⁶⁵ before density. For the other pullback modes drop the early factor and use weighted arithmetic-geometric mean to bound the product of three late powers by the average of single l-th powers with weights 2/l, 2/l and (l−4)/l. This requires only the one late and one native grid of [blocklow](blocklow.md).

Use one common submeasure for the pre-passage comparisons. The ratiojoint loss below 2⁻¹⁵⁸, the late-native loss below 2⁻³⁰⁰⁰⁰ and up to sixty root losses at 2⁻¹⁵⁸ each cost less than 2⁻¹⁵⁰. The restriction to the common submeasure precedes taking the moment and dropping passage on nonnegative products. No independence of reached products conditional on passage is used.

## Arithmetic

For each mark count t take the least of the direct charge and the projected charges with their pullback errors as in mixedmiddle. For full counts and t>0 add the [dual](dual.md) absolute coefficient sum with every mode price one, divided by 2¹⁶⁵ and rounded upward. This is term() on the empty power list in [triplemiddle.py](triplemiddle.py). No charge is needed at the constant mode. Then sum, multiply by 1.001, take the d-th root and divide by four on each part, giving the norm sum U. The mass bound at threshold x is

    (U / (10600 (x²−629408)))^d + 2⁻¹⁵⁰.

Run python3 -BP triplemiddle.py with the universal and l3 directories on PYTHONPATH. The arithmetic checker uses integers and rational numbers. The [tap comparison limit](step_obstruction.md) explains why substantially stronger estimates are needed even with the triple comparison.
