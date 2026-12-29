# Three separate estimates before L2

For the original [third-stage bound](../TierBudget.lean), it suffices to control three statistics on the law reaching L2. These concern the prospective L2 response, the prospective L2 opening and 174 specific T₂ products. **No joint estimate between these three statistics is required.** The other 126 image products and their correlation with the three statistics are paid for below. This uses any fixed input and ordinary query before the common setup. There are no rank, occupancy, mask source or donor conditions. **The separate response estimate fails.** The [six-slot example](maskfloor.md) rules out both (1) and the proposed product of roots as universal bounds. Keep the angular implication and the 126-image estimate, then use [the joint calculation](coupledclip.md) to avoid this obstruction. The [block 315 construction](productfloor.md#the-capped-joint-estimate-fails-as-well) separately disproves the new joint bound.

Use [shortproduct](shortproduct.md) with Vⱼ, nⱼ, Zⱼ, Oⱼ, σⱼ, and integrate on the two fresh passes ∫₂. Put eⱼ=224 for 80≤j<272 and zero elsewhere, oⱼ=1 for j<240 and zero elsewhere. The paid products are the [126 of prefixweighted](prefixweighted.md). Write dⱼ for their plane count in j, Iⱼ for their energy, and Jⱼ for that of the remaining products. In particular

    Vⱼ = Zⱼ + eⱼ + Oⱼ + Iⱼ + Jⱼ,
    count(Jⱼ) = nⱼ−4−dⱼ−oⱼ.

## A probability measure on test sets

The following sets consist of eight **tiles** apiece. Tile z comprises columns [8z,8z+8). All intervals are half open.

    [0,8)
    [8,16)
    [18,24) ∪ {26,27}
    [28,36)
    [38,44) ∪ {46,47}
    [48,56)
    [58,62) ∪ {16,17,36,37}
    {62,63,24,25,44,45,56,57}

The first eight options consist of choosing one of these groups. Give each option weight 2⁻¹⁶⁰. Within it form A by selecting each of its 64 columns independently, with probability 1/33 for type 9 and 1/6 for type 10. Use the ordinary row of the table. A further 512 options, of weight 2⁻¹⁷³ each, use the respective singleton A={j} and the large row. Normalize all weights by their sum W=8·2⁻¹⁶⁰+512·2⁻¹⁷³. This defines a distribution only for the estimates. In particular this requires neither changing masks nor drawing extra prover randomness.

| Option | r | response a | opening b | images c | C₉ | C₁₀ |
|---|---:|---:|---:|---:|---:|---:|
| ordinary |1.002|21000|6210|5490|49170|54660|
| large |1.006|22400|8820|6940|58980|65920|

Form the nonnegative variables below at fixed earlier history, before the fresh L2 masks ξ and the endpoint u. All sums are over A.

    B = E_ξ [1{L2 pass} r^[∑ (Zⱼ(ξ)+eⱼ−a)]],
    O = E_u r^[∑ (Oⱼ(u)−b oⱼ)],
    J = r^[∑ (Jⱼ−(nⱼ−4−dⱼ−oⱼ)c)].

Use the original laws in both expectations. All overlaps of the six response contributions within a test use the same masks at the [physical addresses](../columns.md). A single shared endpoint is used across the opening rows.

Write ⟨X⟩ for ∫₂ E_A [1{|A|≤12} X], where E_A averages the option together with its subset, including the two rates when A is a singleton. The following are sufficient **unpaid** bounds.

    ⟨B⁸⟩ ≤ 2⁵⁶,        ⟨O⁸⟩ ≤ 2⁵⁶,        ⟨J⁴⟩ ≤ 2²⁴.                 (1)

More generally it is enough that the product of the indicated eighth, eighth and fourth roots be at most 2²⁰. The powers on B and O apply **after** integrating the corresponding draw. The bounds can be restricted to a common earlier event excluding at most .48 · 2⁻¹³⁶ of the two-pass mass, paid once. Restrictions removing later failures of the paid image comparisons are also allowed, as described below.

## The angular implication

Use the structural rotation prices Pⱼ from [rotationgain](rotationgain.md) in ordinary units. With all three fresh passes S, outside the angular exception, p₃<1/40 implies ∑ Pⱼ>499.2. Put

    X(A)=r^[∑(Vⱼ+4816σⱼ−Cₙⱼ)].

If Vⱼ+4816σⱼ exceeds 79500 for type 9 or 86000 for type 10, its singleton has X>2¹⁷³ by [the checker](splitmoment.py). Otherwise one of the eight groups has price sum exceeding its quota. These quotas are 112 for the first group, 80 for the second and 51.2 for each of the other six. They sum to 499.2.

Use (2) and (3) of [shortproduct](shortproduct.md) with d₉=32, d₁₀=5 and K=12 on the winning group. The arithmetic check uses the stated quota in place of 499.2 and omits just the price bins whose *lowest* value of Vⱼ+4816σⱼ already exceeds its cutoff. The respective counts of type 10 are 64, 16 and 0. It gives

    E_A [1{|A|≤12} X(A) | this group] ≥ 2¹⁶⁰.

In both cases, restoring the full distribution of options gives W E_A [1{|A|≤12} X(A)] ≥ 1. It suffices to integrate this nonnegative test on S after paying for the angular exception. The implication uses no rank or source count.

## The paid 126 products

At fixed passing root proposal and L1 point, before averaging setup, take the common comparison submeasure of [heldbands](heldbands.md) and [mixedsix](mixedsix.md). Use no earlier fixed observations. Each comparison holds before the L1 passage restriction. Use the indices i of products in [prefixweighted](prefixweighted.md), with tile (i+30) mod 64, band i mod 10 and row ⌊i/10⌋. In any one group partition the paid products into two lists.

1. Take the opening-row products (rows 12 and 13) and the first early raw product (rows 16 through 22) on each occupied early band.
2. Take all remaining products.

Within the first list there is at most one opening product and at most one raw product per band. Use heldbands with F empty. On the prefix bands the opening products then have their own joint uniform law on the nonzero rows. In the second list there is at most one raw product per band. When there are any late products they are from one late row, and the entire second list is on bands 4 through 9. In that case use mixedsix. Otherwise use heldbands. These are direct geometry checks, also valid when restricting a group to any singleton. They give separate comparisons by independent uniform field words except for structural zeros. They give no independence across lists.

Define

    H = r^[∑ (Iⱼ + 4816σⱼ − c dⱼ)].

On the common submeasure, ⟨H²⟩≤1. For fixed A apply Cauchy–Schwarz to the two list factors of H². For a plane use the independent grid of 128 balanced letters with weights 1,2,2,2 repeated, writing D for their weighted squared sum. With ρ=2³²/(2³²−99), the checked inequality is

    ρ¹²⁸ E_grid r^(4D) ≤ r^(4c).

Distinct occurrences use different planes even if they come from the same product. Lifting field words to the digit grid costs at most ρ¹²⁸ for a product, covered on its first occurrence. The selector with σⱼ=1 always identifies a structural zero among the paid planes. Its addition of 4816 is covered by c. All other structural zeros cost at most one. This proves the assertion after dropping L1 passage for this term and averaging over the earlier proposals, point and test set. Retain this same submeasure for the other factors. Since they are nonnegative, their moments can instead be estimated before this loss.

## Separation and budget

At each earlier history and A, integrate X with the L2 admission indicator. The resulting value is at most H B O J. In fact

    a + b oⱼ + c(nⱼ−4−oⱼ) ≤ Cₙⱼ

because b≥c. The only independence used in this factorization is between the fresh point and the fresh proposal at that stop. It is important that eⱼ bounds the binary suffix even when its actual words depend on both.

Apply Hölder on the joint measure of earlier histories and test sets, with exponents 2, 8, 8, 4 in that order. If (1) holds this gives a fresh charge of at most

    W · 2²⁰ = (129/256) · 2⁻¹³⁶.

Add the .00049 · 2⁻¹³⁶ angular exception, the heldbands loss 2⁻¹⁴⁹⁰ and the mixedsix loss 2⁻¹⁴⁷ once each. Even with the optional earlier loss .48 · 2⁻¹³⁶ the result is below .992 · 2⁻¹³⁶. [Stock.fresh_exceptional](../DrawLaw.lean) transfers this to the required original nonce search estimate.

For the numerical scale only, on an independent digit grid the c price covers J at power four, and the b price covers even an eighth power of realized opening terms. Four independent logical planes at the original r cost less than a−1024. Thus a uniform allowance of 1024 for the high pair and binary charge would suffice on that model for the **conditional** B. None of these reference comparisons for B,O,J is a bound on the actual distribution. Run [splitmoment.py](splitmoment.py) after shortproduct, prefixweighted and the image comparisons.
