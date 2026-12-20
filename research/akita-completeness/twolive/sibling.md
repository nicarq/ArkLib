# Two changes on one sign

This extends [the two-lift argument](../deficient/two_lifts.md) to an interior i that may be inactive on the opposite sign. Work just after the local T0 observations z of [the fixed honest experiment](../reverse/README.md#tests-before-observing-the-target). On a chosen large sign suppose i has two linear sections whose only other varying products lie respectively in disjoint sets A and B. Either set can be empty. Both sections use this sign alone. Then outside the existing comparisons, **on each sign**,
$$
         Z_{K_i}\subseteq L+\operatorname{span}(B_i,B_A,B_B).
$$
Here $K_i$ contains all eight multiplier addresses of the interior. The conclusion does not fix any of those multipliers in advance.

## Cancellation on a smaller kernel

For a fixed nonzero character, write an individual row phase additively as $D_j(x)\cdot m_j(x)$ with packed digits $D_j$ of the product and an affine multiplier $m_j$ on the remaining uniform tape x. Apply two directional Cauchy–Schwarz steps, one per section, with independent uniform steps h and k. Write $\Delta_h$ for forward difference along the lift of h. The fourth power of the absolute bias is bounded by the mean over h and k of the absolute mean of the phase character with exponent $\Delta_k\Delta_h$ applied to the sum.

Consider shifts w in the kernel fixing the **products** of i, A and B at z. A row outside these sets has constant digits on both sections, so its second difference vanishes. A member of A has constant digits on the second section and on w. A member of B has the same property on the first section and w. In each case two of the three directions fix the digits. Two differences in those directions annihilate the term because the multiplier is affine. The three differences commute.

For the remaining term the shift by w changes the exponent by exactly
$$
                      (\Delta_k\Delta_h D_i(x))\cdot m_i^{\rm lin}(w).
$$
Averaging over w therefore costs at most the probability that the displayed expression vanishes for all w. More explicitly, the inner character on each kernel coset has constant absolute value one and is translated by a character of the kernel. Its mean vanishes unless this character is trivial. All these steps precede any absolute value inside the basepoint average.

[TwoChanges.lean](TwoChanges.lean) proves this fourth-power inequality for arbitrary finite additive parameter groups. In `AkitaTwoChanges.two_changes`, `hc` requires the target digits fixed by the kernel and `hv` requires every other row fixed on two of the three changes. The map w can be the inclusion of the entire kernel. The additive character is taken on the scalar phase after applying the output frequency. The zero test for the resulting linear functional uses the nontrivial prime-field character.

## A pair of sibling halves

If the asserted inclusion fails on some sign, linear duality gives a kernel direction with nonzero change on a multiplier position of i there. Vary this direction by the whole large field. By nondegeneracy of the scalar pairing, success requires a linear equation in the projected second digit differences of i with a nonzero coefficient at a 256-word slot. This equation can depend on z and the chosen directions.

Write the half containing that slot as $Y=\sigma X+b$, with X the sibling half, $\sigma^2=-1$. This uses the actual sign and the two possible orientations. Given z, hold the opposite component of i fixed when averaging the **necessary equation**. Then X is uniform. Each of the two lifts translates X by an independent uniform vector, and the offset b stays fixed. At the four corners the inputs on each chosen position are $x,x+\delta,x',x'+\delta$ for three independent uniform scalars. Other products do not appear in this test.

Use [the two parallel edges](../deficient/two_groups.md#two-parallel-edges) directly on this square. In particular, there is no further fourth power. Hold all input squares outside the selected positions. For both active small factors take 256 positions, and for just one take one of each matched pair, 128 positions. Holding the common steps and the two input edge digit differences fixes the contribution from X. Inverting the pivot coefficient determines every required eight-vector on the output as there. The conditional success probability after averaging the edges is bounded by the product of the scalar collision costs $C(\sigma,b_j)$.

The product depends on the offsets even though the equation has disappeared from the bound. Drop the later choice indicator only at this stage. On the smaller observation of just the T0 labels touching i, the slot of b is uniform as a fixed nonzero multiple of the opposite component of i. Use [the ordinary local marginal](../shifts/argument.md#which-rows-are-active) or [the single-slot boundary proof](../deficient/two_short.md#the-boundary-case-of-the-sibling-argument). This applies even when that opposite component was fixed at z. The product now averages with independent offsets. The fourth-root estimates are $2^{-196}$ with both small factors active and $2^{-98}$ with one. These are bounds on the original mean absolute bias with the test indicator. They do not claim uniform offsets given the decision to use a particular section.

## When the row must stop moving

For a row varying alone on the chosen sign, use the same section twice with independent parameters. The conclusion on that sign becomes $Z_{K_i}\subseteq L+\operatorname{span}(B_i)$. The same follows with three alternative single companions if i and all three companions are independent there. Intersect the conclusions for the three pairs. More generally it suffices that the intersection of the available spaces is $L+\operatorname{span}(B_i)$ and that there are three sections with pairwise disjoint companion sets.

If $Z_{K_i}\subseteq L$ there, use [the three-section comparison](../deficient/two_lifts.md#when-a-row-has-many-interchangeable-companions). All multiplier changes of i on the three lifts vanish and the [paired fifth-order estimate](../paired/README.md) allows the actual sibling offset. Otherwise $B_i\in L+Z_{K_i}$ in a space of dimension $\dim L+1$. Thus i is stationary after K on this sign, and the [one-sign bound](../deficient/one_sign.md) gives its unconditional width cap. Neither conclusion needs variation on the other sign.

## Arithmetic and controls

The pivot may use any of seven rows, two moving signs and eight pivot slots. The edge estimate is independent of the choice of the sign of the projected equation, which of the two lifts was used, and the choice of the companion sets. [The replay](sibling.py) adds these 112 assignments to the existing [two-group charge](../deficient/two_groups.py) and checks the combined cost below $2^{-34}$ after the Fourier and selection factors. It tests the cancellation identity on 189 admissible small examples, rejects 18 cases with a shared moving companion and checks 1,458 fourth-power inequalities by exact arithmetic. Run `bash check.sh` for these tests and [all nine Lean axiom reports](axioms.log). The finite digit and boundary estimates remain separate written arguments.
