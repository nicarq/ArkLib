# Forty joint raw products when the native reading pins the prefix

Fix the input, query, returned root mask and L1 point before the setup. Take the formulae for the raw rows and the first two opening rows before imposing L1 or L2 passage. In [StockSource](../StockSource.lean) write U for the uniform setup and T₀ for the native matrix applied to it. Use the actual layout of [StockFold](../StockFold.lean). This proof concerns an earlier marginal. Its comparisons do not retain either passage, the actual T₀, the full suffix or later responses.

Let S consist of all products T₂ on sources 12,13 and 16 through 28. Choose one complete T₁ product t strictly inside the raw part of each source 25 through 28. For each t make this fixed input test.

* Select at least 185·256 native scalar output words with all eleven digit positions inside X₁ row t. Changes of the selected words with every other native output fixed must have a linear lift to U leaving [0,256) fixed in big slots.
* Require the lift to be supported outside [0,640) except for at most one band of 64 big positions. Its changes in that band must vanish at every ordinary position of the 128 cells supplied by t within its X₂ source row.

Equivalently test the image of the native matrix restricted to the allowed columns for containment of the selected coordinate space. The lifts can vary with t. Other native outputs can be dependent. The tests imply the following estimates.

1. Retain the actual T₂ products in S outside sources 25 through 28 and **all T₁ through 108 except the four chosen products**. The 40 T₂ products of sources 25 through 28 are within total variation **2⁻¹⁰⁰⁰⁰** of independent uniform field readings jointly with this retained marginal.
2. If the local hypothesis of [ten.md](ten.md) holds at source 24, all 50 products on 24 through 28 jointly have marginal variation below **2⁻²¹⁶** from uniform. There is no retention claim in this second statement.

For example put a native unit in column b of block b, b=0,…,1023, zero elsewhere. These columns are realizable by a coefficient 128^j at the constant position of the corresponding five-column group, where j is the offset within that group. This matrix has full native rank and fixes **every** setup slot of T₁ and T₂ after T₀ is observed. No positive conditional rank for these products survives that observation once their source multipliers are known. Nevertheless the stated tests hold with t=78,86,93,101 respectively. The scalar words in groups of 256 at indices i are lifted identically at big slot floor(i/8). There are 185,185,186,185 usable groups, respectively, touching just band 4, just band 7 or no band in the last two cases. Run [diagonal.py](diagonal.py).

## One replacement with adaptive linear side information

Replace the chosen T₁ products one at a time by independent uniform field products in the formula for S, leaving other products untouched. At the current t denote the selected n native words by A. The linear lift gives a decomposition into independent uniform A and complementary coordinates B, by subtracting the lift from U. Include the previously substituted independent products in B. All other native words and all of P=U[0,256) are B-only. All other T₁ products through 108 in this calculation are B-only too, since the varied digits do not leave the current row. The sources 12,13 involve only the L1 openings of fixed X₁ rows.

Write Y for the current T₁ product. At fixed B the only dependence of S on A is through Y and a linear map K(A) of at most 15·128 scalar outputs. In fact at positions of the varying setup band its contribution has multipliers known from B: the positions where Y would change a multiplier have zero setup increment. Use any basis of the actual image of K on each B. It suffices to compare (Y,K(A)) against uniform Y independent of K(A) at that B, averaged over B. The map K is allowed to depend on P and all other B data. The unchanged marginal of K(A) is uniform on its image.

For any nonzero scalar character μ of Y, the character in the A variables has phase

    Σᵢ (ξᵢ(P) · digits(Aᵢ) + ℓᵢ Aᵢ)

up to a B-only constant. Here ξᵢ has eleven entries, and the ℓᵢ can be arbitrary, accounting for any character of K. Write fᵢ for the supremum over the scalar ℓᵢ of the absolute normalized one-word expectation. The absolute coefficient is bounded by the product of the fᵢ. Under the marginal in B, P is still a uniform independent array of big slots.

For each of the 256 slots the 2048 character coefficients of the raw digits are an invertible linear transformation of the uniform setup slot when μ is active on both big signs. With one active sign they are uniform on the corresponding 1024-dimensional dual field space, by the perfect multiplication pairing. They consist of independent first-half coefficients and paired second-half coefficients equal to a fixed multiple by a square root of −1, up to sign. Thus in either case independent scalar inputs can be chosen so that each input occurs in at most two different fᵢ.

For one i, bound the fourth power of the supremum by summing the fourth powers over all q linear phases. For a fixed phase average over P and expand four independent words. The signed four-term digit difference must vanish in every independent coordinate. Even for paired coordinates this forces both differences to vanish separately since each has absolute value at most 14 and 2·14²<q. The probability of equality of the two digit differences is at most 2⁻³⁸·²⁷⁷ by [extraction.md](extraction.md), with the exact rational check repeated in the script. Consequently

    E fᵢ⁴ ≤ 2^(−6.277),
    E ∏ᵢ fᵢ² ≤ ∏ᵢ (E fᵢ⁴)^(1/2) ≤ 2^(−6.277n/2).

The second inequality follows by successive Cauchy on each independent scalar input, which occurs in at most two factors. This estimate is uniform in the adaptive linear phases. At fixed B, normalized Parseval against the product uniform law uses only μ≠0 because the K marginal already matches. Cauchy over B now bounds the mean variation by

    q^((2048+15·128)/2) · 2^(−6.277n/4) < 2⁻¹⁰⁸⁰⁰.

This compares laws of the required readings. It makes no claim of uniform Y conditional on all the original setup.

## From four replacements to forty products

Now the four substituted Y are independent uniforms independent of U. In each affected source the contribution of its Y to the ten products is a random hash of its 128 cells, using the ten disjoint setup bands. Two different Y values give a nonzero difference in some packed cell by injective decomposition and packing. The difference is a unit by the short-pair argument of [ten.md](ten.md). Hence for uniform U the collision probability over the hash for two distinct inputs is exactly q^−1280. Averaging the squared deviation from uniform via collisions and applying Cauchy gives mean conditional variation at most q^((1280−2048)/2) per source. This bound is averaged over U and permits the other contributions at each fixed U as arbitrary translations. The four conditional laws multiply given U since the Y are independent. Sum the four replacement costs and these four hash estimates. Finally marginalize and apply ten.md once to source 24 for the second assertion.
