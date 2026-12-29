# Which projections of the setup prefix have to be held

**Which hypothesis does this eliminate?** For every request this reduces the fifth-stage comparison with the first 64 setup cells held. It reduces each outer test to at most one preassigned combination per sign. Once the prefix is held these combinations can include a coordinate direction. The stronger D₃ test is unnecessary on a support whose prefix dimension after D₃ is at least the corresponding threshold below. It is automatic if the prefix on that support is already determined after T₃. Small positive dimensions can still require a stronger D₃ test. This is a reduction to the comparison with the prefix held, conditional on that comparison, and does not discharge the fifth field.

Use [slopes](slopes.md) with its observation order, earlier comparisons, F₃ and d₄=0. Write A for the directions preserving T₃ on the pre-T₃ leaf, D for the pair of opening products D₃ and H for the pair of reduced outer products. D is known before T₃ and H has multipliers from T₃. Require D and H jointly onto on A, using the ordinary D test and [outer reduction](slopes.md#outer-products) there. Always retain their realized values. Define

    K = A ∩ ker D,      L = K ∩ ker H.

For each nonempty subset J of the two signs let P_J denote projection to those signs of the first 64 degree-128 setup cells. A subscript J below always refers to this set, including when both signs are present. Put

    K′_J = K ∩ ker P_J,
    h_J = dim P_J(A),     q_J = dim P_J(K),     v_J = dim P_J(L),
    a_J = 380 on either single sign, 1356 on both together.

All these dimensions except v_J are known before T₃. The rank of D on A ∩ ker P_J is 256−h_J+q_J. The rank of H on K′_J is 256−q_J+v_J. Both follow by counting the dimension of one joint image in the two possible orders.

## Sufficient tests

[Restoring the products separately](staged.md) weakens the sufficient D₃ tests below. It also gives cases where a joint prefix test can be omitted.

For a given J, use the following dichotomy. If q_J<a_J, require h_J=q_J and H onto on K′_J. If q_J≥a_J, require only

    deficiency of H on K′_J ≤ q_J−a_J.

In the second case v_J≥a_J follows. For q_J≥a_J+128 no conditional test at all is needed by the reduction below. In particular the D test in this case is still just ordinary joint D surjectivity on A. For a test specified entirely before T₃, use the deterministic sufficient deficiency bounds in the next section.

Use this rule first with J equal to both signs. When q_J<1356 it suffices to keep just this rule. It gives both D and H jointly onto on A with **all** 64 setup cells held, so both individual-sign versions follow by relaxing directions. When q_J≥1356 use the rule also for the individual signs. At most one individual dimension q_J can be below 380, since their sum dominates the dimension on both signs. If using only the comparison holding all 64 cells, one can instead always ask for h_J=q_J and H onto on K′_J for both signs together. The low-dimension reduction of the next section applies to that version whenever v_J<1356. The ordinary large-dimension conclusion of slopes applies where all three v thresholds hold.

## The conditional outer products

The following reduction is needed only when v_J<a_J. This condition is automatic for q_J<a_J. In the other case the argument excludes v_J<a_J outside its paid exception by contradicting the displayed deficiency requirement. All directions and choices used in the reduction are determined before observing T₃.

Use the notation W of [slopes](slopes.md#outer-products), now restricted to K′_J. On d₄=0 later directions preserving the two compression products are contained in L. The first five T₄ bands give 40 onto outputs on each sign and jointly. Restrict the later directions to ker P_J. This costs at most v_J dimensions in each of these conclusions since the directions were in L. Therefore on K′_J the projection to the first 1344 setup cells has dimension at least

    2560−v_J ≥ 1205 on either sign,       5120−v_J ≥ 3765 on both.

These bounds use the loss on the entire subspace. Disjoint addresses alone would not justify freezing the prefix. For a single coordinate slope, when the projection bound 1024−v_J is small, another argument is needed. On either half use the two complete T₄ bands as in slopes only if that bound suffices. In general **coordinate slopes are allowed as possible exceptional directions on K′_J**.

At a fixed functional the rank in x is the joint rank of the indicated W maps. The T₃ grid and paired-coordinate alphabets are unchanged. Apply the incidence estimate of slopes in this order.

1. On either sign alone apply k=127, r=254, b=16. On both signs use k=255, r=645, b=4.
2. Consider the pairs of slopes on the two signs with joint rank below 645. Two of these pairs cannot differ on both signs since their combined rank would be at least 3765. Consequently if there are any such pairs one sign has the same slope throughout. Indeed once two pairs differ at one position every further pair must agree with their common position. For a singleton choose either position. With that position fixed the two coefficients there use a single field scalar, leaving three scalars in total. Use k=191, r=513, b=4 for this family.
3. Now on each sign there is at most one slope with rank below 513 since 2·513<1205. This includes all remaining single-sign candidates. With these directions fixed, repeat the single-sign k=63, r=136, b=16 and two-sign k=127, r=380, b=4 estimates of slopes.

If the projection lower bounds fail the low event with d₄=0 is empty. Otherwise the small slope families, including the choice in step 2, are fixed before T₃. The incidence estimates charge the original T₃ grid, without any conditioning on v_J, d₄ or later observations.

For each of the at most two surviving slopes form its output G on K′_J as in slopes. The deficiency of H is bounded by the following pre-T₃ rule outside the stated exceptions on the low event. With no slopes use zero. With one slope use zero if its rank in x is at least 136, otherwise use 64. With two slopes and joint W rank less than 380 use 128, reduced to 64 if at least one individual W rank is at least 136. Indeed the space of annihilators injects into the other scalar when no pure relation survives on the first sign. With two slopes and joint W rank at least 380 all remaining annihilators must be pure. A subspace containing nonzero pure relations on both signs also contains a mixed one, so use 64 if either individual rank is below 136, and zero otherwise.

For a smaller bound one may instead test just the actual deficiency of the indicated G maps together on K′_J, imposing no condition if the pre-T₃ bound suffices. The annihilator of H identifies with the annihilator of the G maps outside the exception by extension along the chosen slopes. In particular requiring full rank only needs the individual tests below 136 and the joint test below 380. This establishes the deficiency rule even on its initially hypothetical low event.

## Integration

Before reading the four outer and opening answers, the comparison knows L and v_J. The ordinary comparison of [slopes](slopes.md#first-compression-products) removes each compression annihilator of support with v_J≥a_J at its stated price. A remaining low joint projection uses the comparison holding the full prefix. Otherwise if one single sign is low, the other is high. On the original leaf after the two binary lists are formed, the absence of any annihilator involving the high sign makes the two high-sign compression outputs uniform even given both low-sign outputs. This follows from joint projection onto that sign on the kernel of the other sign. Thus in an upper integral after the later T₄ estimate, use independent uniform high-sign values. Compute the low-sign outputs using only the actual low-sign projection of the prefix.

After this replacement drop the large-rank indicators in the positive bound. On the pre-answer leaf the joint rank of D and H with the low-sign prefix held permits using the actual marginal law of this projection followed by independent uniform D and H. The projection can be determined already. Only this projection is frozen after T₃. No uniformity of T₃ given the prefix is claimed. The exceptional costs for the prefix comparison must use its own proved estimates. The zero-character law for the binary outputs uses the same ordinary comparison on all branches. There is no need to sum identical zero-character bounds over a partition.

The three conditional outer calculations add at most 7·3 incidence fees. Including the seven of slopes, [root64.py](root64.py) gives a combined absolute price below 2⁻¹⁵⁵. Apply each fee on its original pre-reading subprobability after removing later indicators.
