# Four columns of the actual L2 output

**Retired for unrestricted L3.** The [block 315 lower bound](productfloor.md#four-distinct-draws-do-not-fix-the-obstruction) contradicts (1), even after clipping its normalized price at one.

This alternative to [the six counts](sixlimits.md) uses no spectral exclusion, early activity split, 48 positions, native rank condition, or [pre-mask score](spectralbase.md). The remaining probability estimate concerns a single positive integral on **four distinct columns with the same residue modulo eight**. It is false on this input. [FourDraw.third_of_four](../FourDrawLaw.lean) proves the reduction assuming the pointwise price implication and the integral. The [rotation comparison](../l3/rotation.md) supplies the price implication on paper.

Fix an arbitrary original request and ordinary query before the shared setup. Use [the fresh law](outputlaw.md), including the first three passage indicators S. Put Vⱼ equal to the actual packed energy in the first 5712 cells in physical column j, plus 224 for 80≤j<272. Use the table Pⱼ of [the rotation estimate](../l3/rotation.md) at Vⱼ rounded up to the next multiple of 50, divided by 10⁹ and capped at 512. Use direct12 for j<80, direct11 otherwise. That estimate gives

    p₃ < 1/40   ⇒   ∑ Pⱼ > 499.2.

For each c=0,…,7 consider columns j=8i+c, i=0,…,63. Each class has the following two types.

| i | n | qᵢ | uᵢ=62.4 qᵢ | tₙ | bₙ |
|---|---:|---:|---:|---:|---:|
| 0,…,9 |10|2/65|1.92|.0053|.72 · 2⁻⁴⁴⁷|
|10,…,63|9|1/78|.8|.0061|.90 · 2⁻⁴⁶⁹|

Put xᵢ=max(.41,Pⱼ/uᵢ). In this class draw four i's independently at weights qᵢ. Pay zero if any repeat. Otherwise pay the product of their xᵢ³⁴. Let Z_c be the average over these auxiliary indices only, with **no** conditioning on distinctness. This is a statistic, with no new draw in the prover. The needed inequality is

    E_fresh [ 1_S ∑_c Z_c ] ≤ .17 · .992 · 2⁻¹³⁶.                 (1)

One may use a different labeling of the columns that preserves the type counts and price implication. The stated labeling keeps the six physical response cells for different draws disjoint and uses distinct eight-plane tiles for the image and opening data. See [the layout](../columns.md). Common setup and masks still couple these cells.

## From the scores to admission

If ∑ Pⱼ>499.2 at least one class has ∑ qᵢxᵢ≥1. Its Z_c is at least .17. The following is the finite inequality proved by [sample_lower](../FourDrawLaw.lean). It prevents a single very large column from being lost when repeated indices are discarded.

Let Zₖ(A) be the ordered k-draw sum of products on distinct indices in A, including the original weights. For w=∑_{i∈A}qᵢ, w≥.875+kδ, δ=2/65, 0≤m≤1 and ∑_{i∈A}qᵢxᵢ≥wm, we have for k≤4

    Zₖ(A) ≥ Fₖ m^(34k),
    F₀=1,    Fₖ₊₁=(.875+(k+1)δ) Fₖ .993^(34k).

For the step from k to k+1 with m>0, if every xᵢ<1.19m, removing any index leaves mean ≥.993m since the remaining weight is ≥.875. Sum over choices of the first index, using convexity to get ∑qᵢxᵢ³⁴≥wm³⁴. Otherwise select one i with xᵢ≥1.19m. The elementary bounds in [interval](../FourDrawLaw.lean) choose r≤1 such that xᵢr³≥1.14m and the remaining mean is at least rm. Indeed either δ(xᵢ−m)≤.875(1−r)m or r=.41 and the floor suffices. This index alone pays the step since qᵢ·1.14³⁴≥1. The m=0 case at positive degree follows by nonnegativity. Finally F₄>.17. [fresh_exceptional](../DrawLaw.lean) supplies the .992 first-passing factor.

## A sufficient estimate in raw energies

For both types and every V the integer table check gives

    xᵢ³⁴ ≤ gₙ(V) = .41³⁴ + bₙ exp(tₙV).

Thus (1) follows from the same integral of products of g on the actual four energies. Expansion asks for a positive sum of exponential moments on at most four distinct columns. Within each term the exponential splits over the actual low, middle, high, opening, image and binary energies. Splitting this function into factors does not split the expectation. No hypothesis here conditions on individual reached histories, fixes the other digits as independent shifts, or uniformly bounds the high planes by 1024.

For scale only, take the independent packed-plane reference Wₙ of [orderprice](orderprice.md) with h=1024. For A(t)=∑_{a=−8}^7 exp(ta²)/16,

    E gₙ(Wₙ) = .41³⁴ + bₙ exp(1024tₙ) A(tₙ)^(32n) A(2tₙ)^(96n).

With independent columns these expectations, multiplied by 2³⁸, are below .593 and .934 for types 9 and 10 respectively. The mixture at q is below .698. Even ignoring collisions, eight times the fourth power of this mixture in original units is below .17·.992·2⁻¹⁴⁷. This numerical comparison pays for zero actual tail events unless a bound transferring it to the real distribution is proved.

Use the `four_draw` section of [replay.py](../replay.py) after `direct_rotations`. [fourdraw.py](fourdraw.py) bounds exp(t) by its degree-11 expansion plus between zero and twice the degree-12 term, rounding out to 80 fractional bits. At the smallest energy in each positive bin it rounds down the lower exponential and checks the whole price, including the saturated bin. For the independent comparison it rounds up. With the optional [setscharge](setscharge.md) JSONL, it computes 4! times the fourth elementary symmetric function of the actual weighted powers. Across the 142 recorded cases the maximum direct mean was 75132297361 / 512000000000. The maximum four-draw statistic was less than 8.21·10⁻¹¹ times the right side of (1). Recorded cases cannot justify a universal tail bound.
