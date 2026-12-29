# Restoring the two compression products in sequence

**Which hypothesis does this eliminate?** For every request this weakens the D₃ requirement in [the prefix calculation](root64.md) without any new test. On a single sign the stronger D₃ rank with the prefix held is unnecessary as soon as qⱼ≥241. For both signs it is unnecessary if both qⱼ≥241 and either q₊₋≥784 or q₊₋−min(q₊,q₋)≥241. If the second alternative holds and the smaller qⱼ is below 241, only that sign may require a stronger D₃ test. Keep ordinary D₃ surjectivity and the H requirements of the prefix calculation. This leaves a conditional fifth-field estimate at the same cost as [seed](seed.md).

Use A, K, L and h, q, v from root64. The two grids are formed from H and D respectively. Each compression product has one value in R, denoted by W_H and W_D. The following choices of signs are made after T₃ and before observing H,D. Their rank tests are imposed only on the original event.

## The signs to retain

Let M be the signs requiring the prefix comparison for the pair in root64. Use the empty set if all v thresholds hold, the small sign if the joint threshold holds and one sign is small, and both signs otherwise. Require H onto on K′_M. For empty M this is ordinary H surjectivity. The pre-T₃ sufficient outer tests of root64 still apply, including when the low event is excluded by an upper bound on deficiency.

Now choose N⊆M for D by these rules.

* For M empty take N empty.
* For one sign j in M take N empty if qⱼ≥241, otherwise N=M.
* For M both signs write j for a sign minimizing qⱼ, breaking ties in a fixed order. If q₊₋−qⱼ≥241, take N empty when qⱼ≥241 and N={j} otherwise. If q₊₋−qⱼ<241 but q₊₋≥784 take N empty. In the remaining case take N=M.

In addition to ordinary D surjectivity require h_N=q_N, interpreting both as zero on the empty set. This condition gives D onto on A∩ker P_N. The old test h_M=q_M implies it by inclusion. The dimensions used in this rule for each possible M are known before T₃.

## A one-product incidence test

On K the dimension of the prefix projection to both signs is q₊₋. Its dimension on sign j is qⱼ. On K∩ker Pⱼ the projection to the other sign has dimension q₊₋−qⱼ. Use the bit-grid incidence bound of [slopes](slopes.md) for W_D alone. The rank in its bit list for each fixed nonzero annihilating functional equals the corresponding projection dimension on its active signs. This uses the field pairing on each active factor, exactly as for the pair of products. A single-sign functional now has just one field scalar, so use

    k=63, b=4, r=241 on either sign,
    k=127, b=2, r=784 on both signs.

Test both individual signs on K and also each sign on K with the opposite sign of the prefix held. Test the two-sign support on K alone. The five exception costs apply on the actual T₃ leaf since D is uniform there by ordinary D surjectivity. No new rank is assumed. Their indicators depend on D but not on H at fixed T₃.

Outside these costs W_D on the signs M∖N is onto on K∩ker P_N. In the split case with N empty, first produce an arbitrary output on j by surjectivity on K. Adjust the second sign on K∩ker Pⱼ, preserving the first. In the case q₊₋≥784 with q₊₋−qⱼ<241 we have qⱼ>543, so all individual and joint tests pass. All other cases follow directly. This rank statement is for the prefix after D, without keeping H.

## Order in the positive integral

Use the bounded disintegration of seed. Start with the full proposal table. First integrate T₄, then both compression products on the signs outside M given those in M, using the original rank comparisons. When M is empty use the original joint comparison directly and omit the prefix exclusions. Keep the true cap of one before any relaxation. Reinsert the original setup and split off bad prefixes there. For grid 1 use only the frequencies supported inside M, and for grid 2 only those supported inside N. In particular the grid 2 goodness indicator depends only on P_N, the L4 point and proposal table, as its phase mixtures use no other setup values. Include a second grid 2 score with only its direct phases for the error left when both opening factors have been removed. Failure for any chosen restriction is contained in failure for the corresponding sum over all nontrivial frequencies. Use the same union bounds. Keep the current candidate's indicators when summing over first success. Discard later rank restrictions in the positive integral as in seed, retaining the one-product indicator on D.

At fixed D and P_M the first answer H is uniform by its rank on K′_M. The remaining original signs of W_D are determined by D and P_M. Apply the grid 1 transfer of seed with these fixed. The new main term has independent reference H bits and W_H. In its error term remove both affected opening rows, discard the direct grid 1 factors and average keeping or removing its reference W_H factors. The bound is d A₁√B₁ C₆ C₇ in normalized units. All terms are positive, with the actual grid 2 factors still present. In the odd-column test use the corresponding absolute error with the other grid bounded by one. The grid 1 goodness indicator may now be dropped.

In the resulting integrals the only uses of the original prefix are W_D on M and the grid 2 indicator on P_N. Conditional on D and P_N the setup directions are now K∩ker P_N. Indeed at fixed D the law of P_M just used was its actual marginal, and the comparisons have removed H from the conditioning. The one-product test therefore restores independently uniform W_D on M∖N even keeping P_N. Drop the one-product indicator after this replacement. Conditional on P_N the answer D is uniform by h_N=q_N. Use the grid 2 transfer of seed on N. Its error on the first main term keeps row 6, as grid 2 does not enter row 6. Its error on the first error term uses the direct-only score and no opening multiplier. Both grid 2 scores remain at this step. After estimating the absolute errors, drop the two indicators from the positive bounds. Thus the three errors cost at most the three previous prices, including the double error. An empty sign set needs no transfer error. The independent uniform answers and bit grid densities are the same as in seed. Integrate the prefix marginal away before the T₃ comparison.

The combined incidence charge including root64 stays below 2⁻¹⁵⁵ by [staged.py](staged.py). The conditioning order uses the two actual compression products throughout the original T₄ comparison. In particular it never conditions T₄ on a fixed prefix.

## A second split for the pair

There is one further universal reduction. When v₊₋<1356, choose j minimizing vⱼ. If v₊₋−vⱼ≥380, the two products on the other sign are jointly onto even holding Pⱼ, outside the two extra single-sign incidence costs in staged.py. Indeed the dimension of the other projection on L∩ker Pⱼ is exactly v₊₋−vⱼ, and the bit lists are uniform at the original pre-answer comparison. Consequently one can keep only M={j} if vⱼ<380, or use M empty if vⱼ≥380. In the latter case first produce the j outputs and then adjust the other sign while preserving them. This is another comparison fixed before H,D. Its bad-prefix disintegration is identical to seed.

In particular no full-prefix comparison can be required if q₊₋−min(q₊,q₋)≥508. On the only relevant event v₊₋<1356 the conditional outer reduction of root64 gives q₊₋−v₊₋≤128 outside its paid costs, without a new test. Since vⱼ≤qⱼ, the displayed gap for v then holds. The same conclusion holds for a smaller q gap when the deterministic deficiency estimate in root64 is correspondingly better.
