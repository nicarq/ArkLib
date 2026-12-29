# Two different partitions in the low response comparison

This is a signwise discrete Brascamp–Lieb application on the actual repeated-block law, retaining all assumptions of [boost.md](boost.md) except replacing the active-count criterion by the following stronger test. The concrete comparison uses only Cauchy–Schwarz and affine counting. No general theorem about entropy is required.

Fix the passing root proposal. In each of the eight cohorts choose m nonzero early F rows at indices below 65 congruent to that cohort modulo 8. On **each** big sign require a partition of these m rows into two independent lists of size at most five on the whole 256-slot prefix. The two partitions can be different. The test depends on the input and this root proposal only. It is sufficient, for example, that on that sign each subset S of the m rows has rank at least |S|/2, taking a balanced partition by the matroid partition theorem and then moving an element from the larger independent list to the smaller one whenever necessary. The latter move follows directly by dimension. The checker and proof use only the explicit partitions and m≤8. When used with the conditional mask split, exclude any early product touching a mask row reserved for the complement.

On the resulting reached measure the price in cohort.md uses **m additional rows** in the joint marginal bound, i.e. add m/2 to every d in the four auxiliary moments there for even m. Cost an additional joint setup exception below 2⁻⁶⁷⁷. The original 1.011 density including L2 selection suffices. The conditional product of characteristics in this statement uses the prospective masks, before conditioning a stopping decision. The assertion works with arbitrary correlations of uncounted grid terms, as in cohort.md. For explicit prices run matphase.py with ../l3 in PYTHONPATH.

[Correction.two_colours](../Correction.lean) proves existence of the two independent classes from the subset inequalities. If the sizes differ by at least two, the larger independent class has an element outside the span of the smaller one. Moving that element preserves both independences and decreases the size difference. See [the finite comparison](../terminal/hblcheck.md) for the more general test.

## Two-color comparison

For uniform independent setup signs u₊, u₋ consider affine readings Lᵢ⁺u₊, Lᵢ⁻u₋ together, taking values in the two big signs of a full product. On each sign suppose there is a partition into two classes, each jointly onto on that sign. For nonnegative functions fᵢ of the two outputs the expectation of their product is at most

    ∏ᵢ (E fᵢ(U₊, U₋)²)^(1/2),

where U₊ and U₋ are independent uniform full signs. Indeed at fixed u₋ split the product according to the plus partition and use Cauchy–Schwarz, obtaining a product of individual square roots of plus second moments. Now split this product according to the minus partition and repeat. This tolerates different colorings even for identical collections of full products, since the functions need not factor across signs.

A partition with jointly onto groups is also a certificate for the doubled map (u,v) ↦ (Lᵢ(u+aᵢv))ᵢ, by choosing the aᵢ to be 0 and 1 on the two groups. The same signs may have different choices. If one wants a single choice of aᵢ in F_q working simultaneously for both signs, multiply two nonzero maximal minors, one for each sign. The product is nonzero and has individual degrees below q, hence has a nonvanishing assignment over F_q. This observation alone is not used to infer independence on one copy.

## Obtaining the partitions on the fixed-t fibers

As in phase10.md write t for the common uniform native product and Y for the five or six distinct interior products in a cohort. Split Y in progression order at the third position, so each piece has at most three indices. On either sign take the corresponding F group and freeze all its products and t. The attainable V directions have codimension at most six in the eleven-dimensional space on that sign, fixed independently of the values of t. The products in this piece of Y are jointly onto on the remaining directions, except on the following small set of t.

Use the uniform polynomial argument of boost.md. A nonzero linear combination on at most three consecutive progression indices corresponds to a polynomial of degree at most two at the eleventh roots, after removing a monomial and permutation. Over the big sign of order H=q^1024 every nonconstant eleventh root has degree five. Thus on the formal eleven digits its cyclic multiplier has rank at least ten. Even after projecting modulo the annihilator of the attainable V, this is at least four. On formal uniform digits the probability of some nonzero relation is at most

    ((H³−1)/(H−1))/H⁴ < 1.

Hence a nonzero minor of degree at most three exists. Its zero probability under the actual t law is at most 3(5·8⁹/q)²⁵⁶ by the successive leading-coefficient argument of phase150.md. Union over two signs, two pieces and eight cohorts. Take the same partition choices on the two wrap pieces.

If any native multiplier beyond the prefix is nonzero, that unit restores t on both signs. Hence on every good t leaf the two F groups on each sign are separately onto. Their respective Y groups are onto while retaining the F group on that sign, by the preceding calculation. The setup conditional on t is uniform on the affine fiber and still splits as a product of the two setup signs. The multipliers of Y can depend on both signs of t but are fixed on this fiber. Apply the two-color comparison.

If no such slot exists, F[6:60] vanish because the first 256 slots supply exactly the first six response rows in the digit expansion. There are at most two F rows per cohort from [0,6) and [60,65). Use a common partition into singletons. In this case use Cauchy–Schwarz on the full law including the good t indicator, then integrate each class on its t fiber retaining the corresponding F. Drop the good indicator **after** integrating Y and then use that each nonzero F alone is uniform on the original unrestricted setup law. This gives exactly the same product bound. It does not require a uniform F law given t.

## Replica estimate

At each Fourier monomial of cohort.md take fᵢ to be the absolute conditional characteristic of the appropriate prospective mask on its one full T₁ product, using only the designated half in a wrapped piece. The comparison gives (E |φ|²)^((k+m)/2) for k interior products. Comparing U₊,U₋ jointly to the centered digit grid costs (2³²/q)^(2048·(k+m)/2), with (k+m)/2≤7. This is the only change to the four auxiliary moments. It can save substantial cost relative to E|φ|^m in boost.md when the extra matroid hypotheses hold, and is identical in price to the full marginal when the latter was available. This argument gives neither a new joint uniformity statement nor an unconditional rank certificate for every input.
