# Fifty products together from a prefix projection of dimension 67

Fix a native input, query and returned root mask. Before imposing L1 or L2 passage take the **50 raw T₂ products of sources 24 through 28**. These have a formula independent of both mask searches. Let I be the 41 T₁ indices 68 through 108. Their digit multipliers use a set G of 955 native products, as in [band.md](band.md). Write T=T₀[G], K=ker T on the original setup, P for its prefix of 256 big slots, p for the smaller of the two sign dimensions of the projection of K onto P, and δ for the sum of the two sign deficiencies of T relative to 955. These are fixed matrix ranks, with no lift or position test.

If T is onto and p≥67, the joint marginal variation from uniform of all 50 products is **below 2⁻²¹⁰⁰**. More generally put m=p−40. It suffices that m≥27 and

    floor((16·1024(m−1)−512m)/3)−32768(1+δ) ≥ 104618.

For δ=1,…,4 the required p are 74,80,86,92 respectively. Run [lastdrop.py](lastdrop.py). A full-rank matrix supported on the first 1024 big slots can fix the entire T₂ prefix upon observing T₀. If the 955 rows have rank 768 on columns 256 through 1023 on each sign, then p=69 and this comparison applies. No marginal rank is asserted after observing T₀, and no retention of earlier readings is required.

## Two maps for a fixed character

Use [ten.md](ten.md) on the five sources together. Denote the 41 products by Y. Conditional on T the multipliers of Y are fixed, and these products are reduced big-ring linear in the setup. Write X(Y) for the five source rows of packetized radix-16 digits and Z for the 50 outputs. For any nonzero scalar character λ of Z, there is a fixed linear map V on the setup with

    λZ = ⟨V(U),X(Y)⟩.

This is simply multiplication transposed at each of the 1024 ordinary positions of each of the ten bands. We compare with the coefficient obtained by replacing all Y by independent uniforms independent of U, still using the original U for Z.

On either big sign take the pure-sign part of K and impose Y successively. Write Kⱼ for this sign subspace after j products have been imposed on increments. The dimension of the projection of Kⱼ₋₁ onto P is at least p−j+1≥m on this sign. The directions before product j use only earlier raw multiplier digits. Outside the ordinary rank failures, every Y addition is onto on both signs. The ordinary rank test in ten.md at L=0 costs at most

    2 · 2^(32768δ−floor((16m·1024−512m)/3))

per sign and step. Here a single dual suffices by the field-linear structure. This uses the native grid and rank-deficiency density only to price the failure.

## Charging the last rank decrease

If the rank of V on the sign subspace does not decrease at any step on either sign, then Y and V(U) are independent given T on this leaf, by surjectivity of Y and the unchanged V image. The actual and replaced conditional coefficients agree. Otherwise pick a sign with a decrease, and let j be the **last** decrease on that sign. Write r=rank V(Kⱼ)=rank V(K₄₁). Just before this step the rank is at most r+1024.

For fixed j, sign and r the step must fail to project this next Y product freely on Kⱼ₋₁ ∩ ker V. Indeed full projection there would preserve the V image. Apply the scalar-restricted test of ten.md with L=r+1024. In detail choose m freely projected big positions of Kⱼ₋₁ on this sign and a linear section. Any nonzero next sign functional gives m·1024 independent equations on the projected multiplier coefficients of those positions by perfect multiplication over the sign field. Intersecting the section with ker V leaves at least (m−1)1024−r such pivots when positive. Each specifies both paired short digits and there are at most 256m top digits in the selected positions. Count the q^1024 possible functionals. The probability of this step event is bounded by

    2 · 2^(32768δ−max(0, floor((16((m−1)1024−r)−512m)/3)−32768)).

Use only preceding digits when determining the section and the pre-step V rank. Any condition on later digits is discarded for this price. In particular the last-decrease condition is used by implication. The estimate does not count all possible maps V together.

On these same leaves the absolute conditional coefficient, both actual and replaced, is at most **2·2^(−8r)** provided the ordinary Y tests passed. For the actual coefficient expose Y. The remaining setup directions include K₄₁, so averaging over these directions gives zero unless X(Y) annihilates V(K₄₁). For the replacement the same implication holds since all directions of K are still available. In both cases Y has the uniform field law given T. The annihilator test is fixed before Y.

To see the eight-bit rate, each pure big sign relates the second half of every big slot to the first by one constant ±ι with ι²=−1. Thus in the array V(u) the ordinary cells at local indices i and i+8 obey that same relation: each band consists of complete big slots and the same tuple of row functionals acts at each ordinary position. The transpose of [Stock.pack](../StockSource.lean) acts separately and identically in the paired ordinary cells, preserving this description and rank. Hence there are r independent equations on paired **logical** coordinates x±ιy. On the radix-16 grid each pivot determines both digits because 2·15²<q. All the digits involved are distinct, even across adjacent source rows sharing one field product. The field-to-grid density is below two. This proves the bound.

Multiplying the step price and attenuation gives an exponent before constants of at least

    8r + max(0, floor((16((m−1)1024−r)−512m)/3)−32768) −32768δ.

The minimum occurs at zero since the linear loss per unit r is only 16/3 before rounding. The hypothesis gives 104618 bits. Summing both conditional coefficients, both signs, all 41 steps and all r below 256·1024, with the ordinary rank failures, costs less than 2²⁸. For V images of higher rank on the exterior, use the attenuation alone whenever r≥256·1024, without a union over r.

## Ideal coefficient and variation

For the replaced coefficient integrate U first. Pick an active band and row with nonzero functional. Hold every other row fixed and take two complete private Y products of the chosen row. Each of their packed digit cells must be consistent with the vanishing functional at its own setup position. At most one assignment of these two products works: a different assignment changes a cell by a nonzero short difference, a unit on both small signs. The corresponding setup slot then contradicts the nonzero functional. The probability is at most q^−4096. Adding this term leaves each coefficient below 2^(29−104618). Parseval and Cauchy cost at most q^(50·128/2)≤2^102400 in variation, as required. For a bounded nonnegative test on just these 50 products, dropping all later indicators first gives the corresponding upper comparison.
