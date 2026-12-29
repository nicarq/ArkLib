# Fifth-stage energy with the entire preceding binary suffix arbitrary

**Which hypothesis does this remove?** Remove B₂ and V₂ from [finish4](finish4.md) on the whole range of U₄. After applying the later fiber bounds on the actual observation tree, all 24,576 bits following T₂ in X₃ may be treated as arbitrary functions of that image and earlier setup data in the remaining comparison. This statement is for the energy estimate. The separate [range comparison](../precursor/lastcells.md) now removes the same conditions.

For every fixed input and query in [the original coefficient law](../Challenge.lean),

    Pr[reach X₅, E₅≥47,009,140, F₂, F₃, B₃, V₃, C₄≤0] < exp(−96).

The symbols and observation order are as in finish4. Neither selection requires an admission floor. This written argument uses [masklist](masklist.md), [projective](projective.md) and [listgrid](listgrid.md). Run [penultimate.py](penultimate.py) after the grid generation in the last_bits replay section.

## Pointwise comparison and characters

Use the same exposure through the pointwise costs of finish4. Charge the endpoint discard 2⁻¹⁴², and for U₄≤2,040,000 use masklist at h=4 for the price exp(−96.99). For greater U₄=x keep the price exp(−r(x)) of finish4. Within this last positive integral the earlier subprobability consists of reach to X₄ and F₂ only. The selection and grid cost on **positive earlier exceptions** is ≤4096η^(300·128)<4100. The signed comparison uses the actual earlier subprobability, without this cost on its zero character.

Use u for the low axis of the new point and v for the seven remaining axes. At u₀=32/33 multiply the interpolated values by 33 to recover the recombinations of masklist. The binary source cells [5712,5904) occupy just row 11 at slots 80 through 271. For j in [16,80), recombination rows 0,2,3 are clean. No position 128r+j for these rows depends on a binary cell. In particular even the actual low and high digits used in these columns can be computed without the suffix. The four complete T₂ donor rows 7 through 10 have independent radix-16 digits. At the earlier stage every proposed row is uniform on the colex prefix of 2¹²⁹ signed masks.

Use the estimate of projective.md, with the following changed counts.

* For each nonzero fixed H, joint constancy of the recombinations costs less than 2⁻²²⁶ by masklist.
* For a split use 21 draws of the four donor masks, holding the mask of row 11 fixed. After applying H, **list the additive contributions to the recombinations** from the binary cells. There are at most Q¹²⁸ such lists, one common list for all draws. This is enough for the necessary linear response equations. It gives no claim about the digit law at other values of u. Choose any r with Hᵣ≠0. All 128 positions of this row have all four donor cells. Freeze their complement. At a split with 2ᵏ rows and 128/2ᵏ columns, k=1,2,3, the ordered predictions of projective.md give at least (2ᵏ−1)(128/2ᵏ−2) forced positions. Each contributes four radix-16 pivots per draw requesting it. The direct-sum estimate of masklist and the list price give joint mass below 2⁻¹⁴⁰, allowing any split in each draw.
* For the clean pair tests use j in [16,80). At u₀ a fixed n-dimensional affine rank failure costs ≤4100·2·16^(−4(64−n)). Use again the 24 doublets, eleven at a time, and define E from their minors as in projective.md. For k≤11 selected clean pairs with a specified nonzero outside form, use this bound in dimension 2k+1 if the form is also clean. Otherwise vary the donor cells in response row 1, listing the full 24,576 actual bits once. There are 18 draws. With the other cells and the list fixed the clean design is known throughout. The ordered fit to its affine span forces at least 128−23 positions per draw. The cost is below 2⁻¹²⁰.
* For cancellation there are now seven variables after integrating x, at most seven factors and at most 21 intersections. The same proof gives the error 2/Q^(3/2)+(10⁶+6|E|)/Q². Explicitly the intersections cost at most 21·49/Q². The simultaneous zeros of the two coefficient polynomials in a factor cost ≤2·6³/Q². The numerator of the rational phase has total degree at most 13 and the degree needed to remove a vanishing leading coefficient and minor together is at most 32. Summing these contributions across the factors fits the same constant. A split with nonconstant high slices costs at most 7/Q including their possible single constant slice.

Consequently the moment comparison at the end of projective.md holds with identical hₙ and 2⁻¹⁹⁰. Use the degree-34 square for the upper word comparison in listgrid.md. This bounds the part outside E.

## Removed values of the low axis

Use just the 64 clean columns. At u₀ test the three clean rows for full affine rank 32 on these columns. On failure the possible contribution is bounded by e/Q times the failure price, with e=44 binom(24,11). The three nonzero minors can lose rank at no more than 96 values in all. Away from them cap the remaining row at 224·5124 and use T₁₂₈ of [latefree](latefree.md) on the clean rows at average threshold (x−224·5124)/672, with multiplier e/Q.

At the at most 96 values with u≠1 use T₈ at the same adjusted threshold with multiplier 96/Q. For the necessary pair ranks first test rank two at u₀ on the first 14 clean columns and charge failures times 96/Q. For each pair there are at most two finite candidate ratios from this minor. On the remaining 50 samples use the two-site calculation of finish4 with atom a=3·31/256. An isolated class always exists for **some** offset by the gap argument of finish5. This is enough here, since a K-linear functional nonzero on a lane has a nonzero K coefficient at each of its four raw basis sites. Thus failure at a candidate costs at most a⁵⁰+50a⁴⁹. There is no union over filter patterns. At u=1 the high-only estimate of finish5 and mat5 applies directly to all four rows. A constant site on the actual high-digit pass has magnitude ≤32 and its digit energy is at most 1025.

Finally integrate both tails in steps of 2000 against increments of the upper pointwise price, starting at zero before 2,040,000 and stopping at one. In units of exp(−96) the smaller-U estimate costs less than .372, the endpoint discard .089, exceptional ranks 10⁻⁹, the main tail .002 and the removed-value tail .037. Their sum proves the claim.
