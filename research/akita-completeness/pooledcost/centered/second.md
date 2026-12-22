# Actual second moments for the covered part of the centered sum

Fix any admitted input and query in the original reached experiment. Let X be h times the sum of the actual centered contributions to x_D of the 198 covered images. These consist of the 140 earlier whole or split comparisons, the 36 window comparisons in blocks 23–28 and the 22 new positions of rows.md. Put r=x_D−X, the original normalized centered sum on the remaining 102 positions. Then

    ∫ X² ≤ .005871250,                ∫ min(1,X²) ≤ .005613370.

The live-plane energy estimate on the same set of positions is

    ∫ Σ_{198 images,8 planes} 1_live (E−4816)² ≤ 259436078.

Here live means a nonzero packed source. Thus the reached integral averaged over the 1584 designated physical planes is at most **163786**, with no division by the reach or live mass. This also bounds the positive-deviation square averaged over those planes with structural zeros included. These results impose no rank test on the input.

For instance, for 0<t−v≤1 the actual joint mass on R2 of x_D≥t and r≤v is at most .005613370/(t−v)². The ground for this inequality is X≥t−v on the indicated event. This test leaves the distribution of r open.

## Live-plane energies

For whole outputs the grid second moment about 4816 is 157352, as in pricing.md. For split outputs the average of the two doubled half energies is the original energy. The squared deviation is at most the average of the two squares by convexity. A doubled half has centered second moment 2·157352 by the weight pattern. Thus the earlier 132 whole and eight split images cost at most

    1.000421 ρ₀ (132+2·8)·8·157352 + 140·10^9·2^(−76) ≤ 186388702.

Here ρ₀=q/(q−99·1280). The last term charges one billion units per image on every earlier exceptional history. Each plane energy lies between 0 and 14336, so this covers even the sum over eight planes on one image.

On the 22 new comparisons apply the two frequency bounds of pricing.md to the same single-plane test, with the improved early factor of selection.md. This gives **157420 for each of the 176 planes**, and 27705748 for their sum using the unrounded figures. For each of the other 36 test the sum of the eight squares divided by 10^9. It is nonnegative and below one. After dividing by the earlier slot weight, the frequency costs fit all the mass bounds of interiors/price.md, verified in second.py. The test uses at most two words per monomial. Use the earlier grid density and early factor, and charge 140 ppb times 36·10^9 to cover both the Fourier and any exceptional costs. This upper bounds the 36-window sum by 45341629. Its average per plane is at most 157437. The total stated above uses unrounded rational quantities.

## Actual centered contributions

Use the same groups and halves as hinge.md. Give each weight u=1.79w for original weight w, splitting centered contributions and weights together. Their sum is below one uniformly in the earlier designations. For each slot let Z denote its actual normalized centered contribution divided by u. Temporarily omit optional rounding of the eight split images. The original sum then obeys

    (Σ u Z)² ≤ Σ u Z².

This is Cauchy with unused mass at zero. Each term can be compared separately, including separate comparisons on the halves. Use the full actual joint mass and no independence across groups. A structural zero has centered contribution zero.

For the earlier 140 comparisons use exactly the degree-two grid moment of each group with its own original price and rounded center. Maximize over each allowed placement. On the earlier exceptional set, or an accidental zero convention on a live comparison, pay at most 31·10²·200 for the sum of these tests. Indeed every full group has at most 80 cells and the largest absolute normalized deviation of such a group is below ten by the price table. The same bound applies to an averaged split pair, or to each doubled half when expressed in units of the full weight. Every unsplit u exceeds 1/200. The probabilities paid are 2^(−76) and 2^(−190) as in reduction.md.

On the 58 residual positions put v=h Σ a_i(X_j)/(1000u), with the original centered quartic of pricing.md. Let z₀=8h |a_i(−4816/400)|/(1000u). A zero correction to one plane changes v in magnitude by at most z₀/8. For each plane let J_j indicate its digit vanishes in the first six words. A zero plane implies J_j. Thus the squared correction is at most (z₀²/8) Σ J_j by Cauchy. Use the following single nonnegative upper test on the nonzero-source comparison, valid with either zero convention.

    u Z² ≤ u [(201/200) v² + 201 (z₀²/8) Σ J_j].

For each indicator the grid mean is 16^(−6) and the full Fourier mass is at most 2200⁶, with no nonconstant one-sign frequencies. The square term uses at most eight words per monomial. Apply pricing.md, including both Fourier fees, on the 22 new images. For each block use the maximum compatible sum for its designated number of selected positions.

For the 36 windows the same test divided by the old weight meets the full and one-sign Fourier ceilings. The largest such full mass is below 2^75, the two-sign mass below .019 and the weighted total with row multiplicity and selection below 7379374383869500932237. Apply the local comparisons of interiors/price.md before dropping the other stops. The test is used uncapped only on the successful comparisons. The Fourier fees are bounded by 140 ppb. Separately allow the same 140 ppb for the union of omitted exceptional histories, including any originally charged by a cap. On this set use at most one for the clipped square, and for the raw square use the deterministic bound 1843 on the sum of the 36 terms u Z², computed by the maximum absolute value on every physical energy grid and taking the worst placement. The other comparisons are already charged everywhere they are needed by their own nonnegative tests.

In order, the grid and applicable Fourier terms of the 140, 36 and 22 comparisons are at most .002954565, .001547702 and .001110824 before the additional exception and window fees just described. Restore at most 64h for split rounding by the L² triangle inequality. For the clipped square apply the same argument to min(1,|X|), a 1-Lipschitz function. The final upper estimates in second.py use unrounded fractions and upward-rounded rational square roots.
