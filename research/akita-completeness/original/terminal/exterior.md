# Six marginal comparisons for the terminal estimate

**Which hypothesis does this eliminate?** For every request replace the entire F₃ test in [the terminal proof](differences5.md) by six separate comparisons using at most 47 products each. None requires any randomness in bands 0 and 1 of T₃. All 1024 ordinary setup cells feeding those bands may already be fixed on the earlier leaf, including just the first 512 as in [the prefix example](../universal/prefixhold.md). The proof does not assert the six comparisons, d₄=0 or C₅≤0 on all inputs. In particular keeping a completely fixed prefix also obstructs d₄=0 in the original order. No later condition is inferred from this argument.

Fix any request before sampling setup. On a retained law of reaching X₄ with the comparisons below, using the unchanged continuation of [Stock.Challenge](../Challenge.lean),

    Pr[reach X₆, d₄=0, C₅≤0, E₆≥36,624,205]
        < 2.7 · 40.96 exp(−96) < 5 · 2⁻¹³⁴.

Any prior removal must be charged separately. Use a restriction on the original record before L4 proposals that preserves the later conditional comparisons, for example measurable in the earlier affine readings. The arithmetic of [exterior.py](exterior.py) uses the histogram and checks of [totals5](totals5.py).

## What to compare

Index the unpacked X₄ cells by x=256i+64r+j. Use these six sets of positions.

| Mask rows i | Components r | Columns j | Exterior products |
|---|---|---|---:|
| 4,5 | all four | 0…63 | 46 |
| 5,6 | 0,1 | 0…63 | 28 |
| 4,5,6 | 0,1,2 | 6…51 | 41 |
| 4,5,6 | 0,1,3 | 6…51 | 42 |
| 4,5,6 | 0,2,3 | 6…51 | 44 |
| 4,5,6 | 1,2,3 | 6…51 | 47 |

Positions below 1108 use the L3 opening. For x≥1108 write x−1108=7n+t, 0≤t<7. Position x is digit cell t of product n. Call it exterior if n mod 8 belongs to 2,…,7. This is exactly the setup band in [Stock.images](../StockSource.lean), since each of the twelve blocks reads eight consecutive width-512 bands.

For each of the six sets separately dominate its marginal on nonnegative tests by an arbitrary law of mass at most one on the nonexterior entries followed by independent uniform field words for each exterior product touched, formed into its digit cells. It also suffices to use independent 32-bit grids at total cost η^(96·128) including the earlier mass, with the same low-before-top rule as [images](../images.md). The comparisons concern the same retained law. They require no conditioning on untabulated positions. F₃ implies all six by projection on its pre-reading leaves, even keeping the actual nonexterior products. A single sufficient alternative is uniformity of bands 2 through 7 with the first two bands and the 84 opening cells retained.

Use the later T₄,T₅ and point comparisons of [differences5](differences5.md) on the original observation tree. The resulting estimates concern the actual subprobability of reaching X₅. Only the necessary events in the auxiliary mask differences will use the six comparisons. As there take the union over 4096 prospective L4 indices, extend off success, and dominate i active masks by the full shell at price .7115⁻ⁱ. Write Dᵢ=4096 η^(96·128)/.7115ⁱ. Take repeated draws first at fixed actual setup, using the same inactive masks. For a conditional event probability a and forbidden price δ per draw, d successes with the required exclusions have probability at least (a−δ)₊ᵈ. Use Jensen on the actual law, padding to mass one. After passing to necessary conditions on differences all inactive entries cancel. Only now use a table marginal. A grid upper bound w for each allowed tuple gives cost at most Dᵢ(δ+w^(1/d)) since the density is at least one. No extension preserving the true binary cells is needed. They never appear in the resulting differences.

## Characters and splits

For the last nonzero component r of a fixed character use masks 5,6 for r<2 and 4,5 otherwise. All required positions are in the first two comparisons. Expose earlier components first, omitting j=2. As in [the original layout](differences5.py), this avoids any earlier use of a top depending on a new low. In increasing j each exterior low cell has independent 32-way coordinates and each exterior top has conditional four-way coordinates, revealing its earlier digits if necessary. Each of the two rows has at least 36 exterior low positions in component r. Forbidding the identical tuple at the second draw leaves at least 35 such positions on a changed row, after omission. A nonzero mask difference is a unit. As each sample for the value in K has four prime pivots, the constant-character cost is at most

    D₂(L₀⁻²+32^(−4·34/2)) < 2⁻²²⁶,

where L₀ is the full shell size. This also covers the one-character estimates used at small U.

For every split use three draws and require the two differences on **each mask separately** to give row spaces in direct sum for the projected K character of component r. For the first difference it suffices to change each mask. At the second difference use [the constant coefficient pairing](masklist.md#direct-sums-from-random-masks). For a nonzero projective prime functional y on K, let w(y) be its nonzero multiplier in R. On a sign where w(y) is nonzero, the projection of the new mask difference x must satisfy

    w(y) x ∈ V

for an intersection to occur, with V the projection of the previous four-dimensional row space. In 64 prime coordinates this is a bilinear system of rank at least 60 in x, since multiplication by the projected w(y) is invertible. On that sign each mask coordinate comes from an injective ternary pair, with nine possible values before the fixed translation. Use [the incidence bound](../precursor/slopes.md) on the entire translated nine-way grid, with k=3 and r=60. Multiplying the probability by 9⁶⁴ counts at most binom(60,3)9⁷ bad assignments. This counts masks even after restricting to the shell. Sum over two signs and two rows. The forbidden price at either step is at most

    δ = 4 binom(60,3)9⁷/L₀.

At every j at least one of the two donors is exterior. At all but at most five j one is exterior low. For a split with a=2,4,8 and b=64/a discard the column containing j=2. Use the [affine column predictions](differences5.md#a-fixed-nonzero-character) for the two stacked differences. The first column is free and at most three of the remaining b−2 columns can grow the affine span. On each other column, at most three of its 2a components can determine new coefficients of the affine combination. Hence at least z=(2a−3)(b−5) predictions are required. The order in increasing j respects both row and column orders. At each site use a single best donor, fixing the other one. The direct sum gives four prime pivots per prediction even for two predictions there. Each costs 8 bits and all but at most ten cost a further 12 bits. Thus use

    w = Σ_{i=0}³ binom(b−2,i) · 2^(−8z−12 max(0,z−10)).

The sum of D₂(δ+w^(1/3)) over all partitions is below 2⁻⁷².

## The rank tests at the recombination point

Use the pairs of [differences5](differences5.md#ranks-needed-for-a-possible-constant-slice). To bound rank deficiency at least t in dimension n, expose an affine base column and then the successive columns. If the current dimension is i, a stall at the next step costs at most 2^(−b(n−i)), where b is 20 for a low donor and 8 for a top. Indeed membership in a specified codimension-h affine space over K gives 4h prime pivots. The bound follows by exposing the other coordinates of the donors, using an invertible changed mask and packing. For multiple components take the least available b. The same reasoning applies to a surjective two-donor map onto two stacked differences. In [exterior.stalls](exterior.py) start with unit mass at dimension zero. Send a copy of the price forward to i+1 and the stall cost times the price to i, discarding dimensions above n−t. Sum the result, capped by one. The checker rounds up at scale 2⁷⁰⁰.

For m≤26 pairs require rank at least m. Take two draws changing both masks 4,5 and j=5,…,63. On the last face take j=5,…,31 for m≤8. If both ranks fail the difference has affine rank ≤2m−2. Let l be the number of selected pairs in component zero. Separate its 2l coordinates from the 2(m−l) coordinates in the other components.

* The first 2l coordinates have fresh cells from row 5 on j=10,…,51, cut off at 31 on the last face. They use only complete exterior groups in the full interval. Their sampled lows have no later top in a different component. All other entries of component zero in this comparison are fixed. Use the stall bound on those fresh columns alone, giving prices S₁,S₂ for deficiency at least one and two. Condition on the entire first component afterwards. For l=0 both prices are zero.
* For sampled deficiency e=0,1 project the first component to 2l−e coordinates having full affine rank on the sampled columns, choosing them from the first component alone. Include the constant coordinate. The projected columns then have linear rank k=1+2l−e, already attained before j=52. Each increase of this projected rank increases the augmented full column rank. On a dependent projected column subtract the combination of preceding pivot columns specified by its projection. Its residual lies in the last 2(m−l) coordinates. The rank of all augmented columns is k plus the dimension of these residuals, by elimination in column order. This uses no conditioning on future entries of the remaining components.
* For every j under consideration each of the other components has at least one exterior donor from rows 4,5. Expose them in increasing j, choosing a best donor per component. No top involving an unexposed low enters an earlier column, since the wrap positions are below 5. Thus the same stall recursion applies to residuals starting with the zero linear space. Use b=8 on every dependent column except the last twelve j=52,…,63, which are all dependent and can use their actual minimum prices. On the last face use b=8 throughout. Denote the residual deficiency price by T(e,t).

The two-draw failure bound at fixed masks is therefore S₂+T(0,2)+S₁T(1,1). If the sampled deficiency is one, dropping a first-component coordinate in this argument is safe since projection cannot increase rank. Take the maximum over l, the square root, add 2/L₀ and multiply by D₂. This is [exterior.two](exterior.py).

For a subset of s=1,2,3 pairs require rank at least s+1. Use three draws on masks 4,5,6, requiring the two differences to be invertible on every pair of masks in both factors. For each pair avoid the zero difference vector and then its line on each sign. This costs at most 6/L₀ per draw by projected injectivity. Choose any of the last four table rows covering the represented components. Keep the j=6,…,51 where every represented component has at least two exterior donors. In each component choose the two best. Their map to the two differences is invertible, and the omitted entries contribute only translations. Crossing tops have positions below 6. In dimension 4s the stacked differences have affine rank ≤3s on simultaneous failure. Use the stall recursion with t=s, using b=20 if every chosen donor is low and b=8 otherwise. Take the worst price over represented components, the cube root, add 6/L₀ and multiply by D₃. This gives [exterior.three](exterior.py).

Retain the first 26 pairs as before. Use R(0)=0 and R(1),R(2),R(3)=2,3,4, taking the multiple-hit prefix only through length 3. Use exactly the corresponding minor exclusions E and the same loss function. The new e is below 2⁴⁷. In the per-character error use the actual split price, the sum of the two-draw bounds over subsets of the first 26 pairs and the three new three-draw bounds. The checker verifies the resulting off-slice error below 2⁻¹⁹⁰. For the positive tests on E and the last face replace the old bounds by the corresponding new ones on blocks of 16 and eight pairs and on each single pair.

## A constant pair at a finite ratio

Use [the same three corners](differences5.md#when-a-whole-pair-might-be-constant) with the same largest-class restriction and forbidden count. In the necessary relation choose a nonzero alternative coefficient and divide by it, interchanging alternatives if necessary. Without listing the ratios, this gives

    ΔZ₁ + a ΔZ₂ + b ΔH₁ + c ΔH₂ = constant

in two K lanes with three unknown K scalars. Keep 36 exterior low columns for the first changed donor and fix the second donor's involved digits. Their degree-128 product groups are disjoint. At fixed raw differences the high-digit differences have at most two choices per physical site. This latter assertion uses passage, as in the original proof.

Subtract the first column. From the remaining 35 choose at most three columns whose equations contain a row basis for the system in a,b,c. Announce the columns, expose their raw differences and the first column, and allow 2¹⁶ choices of the two high differences on each of these columns. Fix any solution of this subsystem when consistent. On the event with the announced basis **every** such solution satisfies the remaining equations, since the full system is consistent and the chosen rows span its coefficient space. The constant is now fixed from the first column.

Thus at each remaining column the same four invertible two-by-two tap blocks and the same packing-fiber count as in differences5 give cost (10·63/1024)⁸. That counting argument only needs the coefficient of ΔZ₁ to be nonzero and the other coefficients to be fixed. It allows up to five high differences per varied site of the first donor and two of the fixed donor. The basis announcement was a union bound, so no conditioning on the other columns occurred. Replace the three-draw price W by

    2 Σ_{i=0}³ binom(35,i) 2^(16(i+1)) (630/1024)^(8(35−i)).

The factor two covers the choice of alternative. Use the same forbidden term and graph argument as before. The total charge for all failed projections and constant pairs is below .002586/Q.

## Frequency sum and final price

Keep the one-hit number a=.12525. For repeated hits use b=.022 for the middle model and .060 for the upper one. The histogram in [listgrid](listgrid.md) with pointwise error .07 gives root second moments bounded by 760 and 690 respectively about the stated bin centers. The checker uses these in the two-hit Parseval estimates.

For m retained pairs with s multiple hits let x be the generic rank of the first s and y that of all m over K(u). Maximize over

    max(s,R(min(s,3))) ≤ x ≤ 2s,     max(m,x) ≤ y ≤ x+2(m−s).

Use [the reverse identity tests](differences5.md#averaging-the-slice-over-frequencies) with the actual generic ranks. Outside the roots of a basis minor the price is at most

    bˣ a^(y−x) (y+2 + x²/(4b²) + s(x+1)/b
                     + (y²−x²)/(4a²) + (m−s)(y+1)/a).

Indeed the outside span test gives at most y+1 roots and the all-identity case costs one copy. If a pair adds r to a preceding rank h, a first failed identity there gives at most h+1 candidates and forgoes the price for r. For r≤1 use the length of the segment times its final rank plus one, divided by its hit bound. For r=2 use h+1=((h+2)²−h²)/4 and sum these increments separately in each segment. Keep the original chord bound at roots of the chosen minor with the new R. This proves the replacement in [exterior.charge](exterior.py).

All later comparisons and the two square degrees are unchanged. With the same generated listbins.hist run exterior.py in the terminal replay environment. It uses the rank schedule above and substitutes these prices into the [terminal integral](totals5.py). The total is below 2.409 in units of 40.96 exp(−96), with the claimed 2.7 threshold checked by rational arithmetic.
