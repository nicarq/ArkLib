# Concentrated missing rows

This case uses at most 40 missing T0 labels and an earlier column c with fewer than eight active slots. Its set I_c of 44 labels has at least 37 missing, leaving at most three missing outside. By activation.md every S1 row 65 through 109 has a complete active label. Write I_v for the 44 labels at any column v. Every group of four low inputs at one channel has source columns spaced by 64. At most one of them intersects I_c. The same holds in the eight-column groups spaced by 32 for the high resources. These claims are checked directly in cert/concentrated.py.

At a matched pair choose two of the three low blocks with source label sets disjoint from I_c. Each has at least H−3 active matches. Use dev with H−3 at every such address, including the actual plane d and the actual column weights. For the high correction use the final estimates of high.md. For the tail and high-address carried terms use three low factors with at least 41 active slots. Dropping the other block costs nothing for these absolute comparisons.

## Exceptional low groups in the main carried moments

Call a column weak if it has fewer than eight active labels. Every weak column v must have |I_v ∩ I_c|+3≥37, restricting v to within two of c modulo 256. For any two weak columns a,b the intersection has size at least 74−40=34. Among the possible offsets this requires that the distance be at most two. Therefore the weak columns fit within three consecutive columns including c. Enlarge to these three. For the remaining columns, put in the medium class each v with |I_v ∩ I_c|+3≥35. These have at least eight active slots. Every column in neither class has at least ten.

Column v contributes exactly one low interval of length 16, at positions 48v through 48v+15 reduced modulo 1024. The weak and medium intervals are disjoint since their columns range only a few steps around c. Any channel in one such interval has three other low sources whose label sets are disjoint from I_c. Mark every other length-16 interval within an affected 64-cell group as ordinary within that affected group. Keep every unaffected 64-cell group unchanged.

Use as a baseline all 64-cell groups with the usual 35 or 16 weight bound and four low factors at the ten-slot error comparison. In any affected group take the already selected addition of 0, 1 or 3 early rows for that degree. Split the group into intervals of length 16. Retain the same E1 count and early rows. The available N is at least 10 on all weights and 5 on ordinary-only weights, as checked in fractions. For each interval take the corresponding comparison as follows.

* For a weak interval use three low factors with the ten-slot error.
* For a medium interval retain four low factors with the eight-slot error.
* For any other interval retain four low factors with the ten-slot error.

Consequently the added cost at any affected interval is bounded by the positive part of the rounded new estimate less the rounded baseline per unit weight. Here the subtraction is from the very same algebraic baseline used in the calculation. It is not a comparison of two unknown integrals. Maximize each difference over the available E1 counts 1,2 and total T1 counts 5 through 9. Multiply by the largest total fraction of the weight in that class, enumerating every c and each three-column enlargement around it. The maxima may come from different c. The sum of the three surcharges can be added to the baseline maximum event estimate, before the steps of positive.md. The script uses these errors separately for the full and ordinary-only weights. This gives concentrated40 in cert/concentrated.log.
