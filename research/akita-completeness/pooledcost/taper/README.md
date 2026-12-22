# All early readout ranks with at most two ranks lost on deletion

Fix any admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Let $H_3$ denote reaching L3 and exhausting its 4,096 attempts. Use the original direct [73,231-byte plan](../../refs/schedule-catalog.tsv#L94) including six base-eight response slots, all original addresses, masks, openings, caps, stops and selection rules. Assume

* every row of the native digit matrix M is nonzero, and
* deleting columns 0–639 of M lowers the sum of its ranks over the two large-field components by at most two.

Then **$\Pr[H_3]\le .003839219$**. This includes every pair of native ranks $(1,1)$ with all rows active, even if every column in the tail is zero. There is no condition on the response, realized energy, early rank or masks. The bound is averaged over the shared setup and honest draws. The case without the two fixed hypotheses remains open.

Here are the same bound and two sharper intersections, using [the rank d of the early readouts](../partials/exposure.md#the-rank-of-the-early-readouts) on the selected L0 draw.

| Event | Probability upper bound | Earlier upper bound |
|---|---:|---:|
| $H_3$ | **.003839219** | .013804438 |
| $H_3$ and $d\ge1024$ | .002315717 | .005497876 |
| $H_3$ and $d\ge2048$ | .001752952 | .003787487 |

[The earlier comparison](../jointten/README.md) allowed four arbitrary images. We now use a [pair of masks sharing their suffix](../maskrank/README.md) and an [upper estimate for each digit square](planes.md). The estimated quantities are functions of the same original data. The prover never samples a second mask for this calculation.

## The aggregate calculation

Follow [the integrated comparison](../jointten/README.md#integrating-the-prices). Also exclude the common failure in [the mask test](../maskrank/comparison.md#from-the-pair-to-the-test), at most .000000441473 on the selected law. For each event in the table, restrict u to the retained subset of that event's **prefix conditions**, prior to L3. With $v=\int u$, the event probability is at most $.000018364940+v$. Write Z for the integral against u of the upper image price after replacements less $B=19190611/32000000$. Use $w_0=.003982$ and keep $Z\le av+bw_0$ without dividing by v.

1. Use the 23 original [ten-target prices](../fullgroups/README.md#cost-on-the-retained-histories). Use [the four new scores](curve.md) for the low targets of block 29. The other six retain [their joint price](../jointten/high.md).
2. Fourteen partners in whole groups cost one half of their single additional price, calculated jointly by block. Give images 98 and 99 weight $3/2$ in [the joint response calculation](../jointten/response.md) for block 9. This accounts for all 16 partner increments. The other three response groups keep unit weights.
3. Use the previous nine plus one comparisons on block 14. For block 15 at $d\ge2048$ use the joint half comparisons on all ten positions. For $d\ge1024$ use the single-target half comparisons and allow one omission. Otherwise use the [three-omission comparison](../partials/price.md#using-all-three-rank-cases-together) across all d. In each case [the calculation](../partials/opening_cases.py) keeps the coefficient of u and the remainder separate, including all possible partner costs. The lower bound $v>w_0$ in the earlier price comparison enters only when dividing by v. We use the estimates before that division, valid even when $v=0$. The two sets of replaced columns have disjoint residues.
4. Keep the $4\cdot10^{-9} w_0$ allowance from the earlier comparison for the hinge exceptions. The new scores charge the common failure separately on probability. There are fewer extra copies of whole groups here than in the earlier allowance.

[The checker](all_readouts.py) gives the following upward-rounded coefficients. It uses [the same supporting lines](../population/prices.md#new-supporting-inequalities) of intercept Q and positive slope parameter s as before.

| Minimum d | a | b | Line | Image scale | Response scale |
|---:|---:|---:|---:|---:|---:|
| 0 | .331508287 | .110375259 | 5 | .765 | .785 |
| 1,024 | .211728345 | .072041252 | 5 | .795 | .655 |
| 2,048 | .147149749 | .053614582 | 4 | .813 | .602 |

For the [all-active response moment](../activity/README.md#arbitrary-placements-up-to-a-given-count-of-missing-labels) use the same retained bound .000919375, dropping all further restrictions on the nonnegative integrand. Hence
$$
 [Q-s(B+a)]v\le(200/199)\cdot .000919375+s b w_0.
$$
The [log](all_readouts.log) gives a positive lower bound for the coefficient on the left in every case. Divide and add .000018364940. This also shows the sufficient retained mean for .004 with the same image bounds and exclusions. A larger mean allowance by itself does not extend the physical hypotheses.

## Verification

[MaskRestriction](../pool/modules/MaskRestriction.lean) and [MaskSample](../pool/modules/MaskSample.lean) check the rank and counting implications. [TaperPrice](../pool/modules/TaperPrice.lean) checks the interpolation, pricing and probability inequalities under their stated hypotheses. The physical rank arguments, field transform, moment calculation and identification with the underlying experiment are written proofs and exact numerical checks. Run `bash pooledcost/check.sh --kernel` from the research root. The result is for L3 exhaustion, with no assertion about the other searches.
