# Response bounds from active rows

These estimates use only which rows of the root digit matrix are zero, with arbitrary dependencies among the others. Applying [the new prices](scaled.md) gives a joint bound of **.003983077** on L3 exhaustion with $R\le.184$ when at most 47 rows are inactive. Here R is the centered sum on the [102 remaining images](../bridge/README.md#what-to-measure). With all rows active we have **.003971708** at $R\le.273$. The probability outside these events is open.

For at most 47 missing labels in arbitrary positions the bound on X is **0.003899891**, leaving 0.000064849 for Y in the sufficient split. The joint event of H₃ and A_h≤0.683 has probability at most **0.003999213** in this class. This replaces the rank hypothesis by one on support. The universal response and unconditional exhaustion targets remain open.

## What the bounds measure

Use the direct 73,231-byte fp32 law of historymass/README.md, q=2³²−99 and the six base-eight root digits. Each admitted request and ordinary query is fixed before the shared ideal setup. Distinct fresh addresses use the prescribed independent draws, reused addresses use identical values. Keep the original labels, masks, point, stops, selection and 4,096 attempts. Write H₃ for reaching the L3 search and exhausting it. This calculation does not condition on reaching L3 or on success at an earlier level.

Use w_h for the actual subprobability of reaching L2 prefix h including the entire setup. Use A,G,Φ,Ψ in pooledcost/separate/{prices,split}.md. For a single raw mask tuple and point let R_j vanish on failure. On a pass use
~~~
 R_j = (L_j+M_j+H_j−19864+1_{i(j)<2}(O_j−4816))₊,
 μ_h = sum_j c_{i(j)} E_raw R_j⁶ / (512 · 10²⁶),
 X = sum_h w_h min(1,Φ(μ_h)),     Y = sum_h w_h min(1,Ψ(A_h)).
~~~
The weights c are 518,257,281,270,347 with counts 80,144,32,240,16. These are the original weights also in the final calculation when the last T1 half is zero. All bounds on X include the full cost of discarded prefixes. Write m for the retained sum of w_h μ_h after the exceptions in activation.md. The estimates on m are for this retained integral only.

The existing retry comparison gives
~~~
 Pr[H₃] ≤ 10⁻⁹+(200/199)(1/65536+X+Y).
~~~
Thus an upper bound on Y of 0.003964740 minus the displayed ceiling on X would suffice for 0.004. That is a remaining requirement. The last column below is a separate bound that does not require any estimate of Y. On the displayed prefix event use p_h≤G(a)μ_h on retained outcomes and charge all exceptions directly to get
~~~
 Pr[H₃ and A_h≤a] ≤ 10⁻⁹+(200/199)(1/65536+G(a)m).
~~~
The complement A_h>a is unpriced. The tables do not estimate the older variance cost or the probability of exhausting other levels.

## Arbitrary placements up to a given count of missing labels

Call a label active if its row of the 1024 by 2560 root digit matrix is nonzero. D bounds the count of inactive labels. There is no rank requirement on this matrix in either field, on any suffix, or on any stack of seen labels. All other entries and the query may be arbitrary within admission. A deficient interior row r∈[66,108] has no complete active eleven-slot interval inside its S1 slots [256r,256r+255], where label i occupies slots 16768+11i through 16778+11i. Endpoint rows 65 and 109 are counted separately in the proof.

All entries except a are upper bounds or sufficient allowances in billionths. A single row may combine different maximizers of m and X.

| Support | m | X | Sufficient Y | a | Joint probability |
| --- | ---: | ---: | ---: | ---: | ---: |
| All active | 919375 | 1988606 | 1976134 | .765 | 3989342 |
| D≤23 | 977330 | 2393017 | 1571723 | .753 | 3987457 |
| D≤31 | 1337684 | 3452898 | 511842 | .693 | 3980252 |
| D≤36 | 1363021 | 3732085 | 232655 | .690 | 3993968 |
| D≤40 | 1371073 | 3789566 | 175174 | .689 | 3996890 |
| D≤43 | 1373436 | 3789566 | 175174 | .688 | 3983134 |
| D≤45 | 1378294 | 3880081 | 84659 | .688 | 3997169 |
| D≤47 and at most one deficient interior row | 1378294 | 3880081 | 84659 | .688 | 3997169 |
| D≤47 | 1415785 | 3899891 | 64849 | .683 | 3999213 |

## Other placements including substantially fewer active labels

Apply the three following tests to the fixed support. For each r from 65 through 109 require a complete active label inside row r. For each b from 0 through 11 require a column c with 1024b≤48c and 48c+15<1024(b+1), and an active label i with slot 16768+11i+u in column c modulo 256, 0≤u≤10 and (8u mod 11)≤2. Finally require at least h active slots in every earlier column c=0 through 255. These suffice for the first four rows of the table below. The remaining rows also use the isolation test in mixed.md. At each matched address at least two of the four low blocks have an active slot whose paired earlier input at that same mask row lies in an inactive label. The last row additionally requires that for each residue modulo 64 two of the four columns have at least nine active slots.

| h and additional hypotheses | m | X | Sufficient Y | a | Joint probability |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 | 1280204 | 3789566 | 175174 | .702 | 3982844 |
| 10 | 1254813 | 3261110 | 703630 | .707 | 3998344 |
| 12 | 1233561 | 3107744 | 856996 | .710 | 3986443 |
| 16 | 1199507 | 2973806 | 990934 | .716 | 3984861 |
| 8 and isolation | 841062 | 2544338 | 1420402 | .782 | 3984450 |
| 10 and isolation | 798025 | 2061640 | 1903100 | .790 | 3986101 |
| 12 and isolation | 783776 | 1945169 | 2019571 | .793 | 3990612 |
| 7, isolation and two with nine | 953414 | 3809981 | 154759 | .758 | 3990645 |

For example the label sets consisting of just one residue modulo three, four or five all satisfy the placement tests, with h≥13,8,7 respectively. Every residue modulo five meets the extra requirement in the last row. The smallest has 204 active labels. Equal active rows with a common singleton unit digit give examples of rank one. These are fixed support examples and their probabilities are covered by the upper estimates. No data from simulated prefixes enter the calculation.

## Alternative targets for the outstanding image term

At D≤47, a smaller value of a leaves room for the rest of the event. For instance the bound on Pr[H₃ and A_h≤.600] is 0.002598526. Thus it would suffice to show that the **original reached mass** of A_h>.600 is at most 0.001401474. At a=.650 the corresponding numbers are 0.003320042 and 0.000679958. The second number of each pair is a target, with no image tail estimate claimed. These comparisons retain every selected prefix and the same A.

A different sufficient hypothesis in pooledcost/separate/images.md dominates the upper integrals of each full eight-plane image statistic by its enlarged reference at every mass. Under this additional hypothesis the existing image calculation gives Y≤0.001526961. Substituting in the split would bound Pr[H₃] by 0.003548570 for all-active requests and 0.003955013 for D≤23. With the isolated-slot tests and h≥10 or h≥12 the corresponding hypothetical bounds are 0.003621971 and 0.003504915. This hypothesis alone would not close the D≤47 estimate using these values of X. See cert/joint.log for both sets of numerical implications.

## Proof path

1. [Activation](activation.md) and [the extension](extension.md) certify the complete-label and active-half tests under the original setup. One live T1 half gives its own grid comparison. Ordinary opening witnesses use the fixed S1 row 64 or a zero cell as needed. All exceptions together cost below one billionth. The extension gives the wider case analysis wherever the first calculation used a tighter count.
2. [The low fixed-test comparison](lowtest.md) uses a nonnegative auxiliary Fourier expansion and bounded incidences. The comparison is averaged over setup for a fixed test. [Phase averages](phases.md) preserve the actual weights within a 64-cell T1 half before event Hölder. [The E1 argument](curvature.md) uses the one-array point bound and does not tensorize different evaluations of that point.
3. [The matched comparison](mixed.md) bounds mixed low and carried powers via partially exposed colex masks and two distinct blocks. In the sparser cases use the isolated-slot version or [the smoothing comparison](smoothing.md), which needs only two separate T1 marginals. The Gaussian variables integrate an auxiliary inequality. [Concentrated deficits](concentrated.md) treat even an empty earlier column in the high-activity regime by charging its affected groups explicitly.
4. [The sixth-degree majorant](positive.md) and [the high correction](high.md) give event-wise norms. [Integration](integration.md) handles the prefix subprobability, early count optimization, direct recovery of block 29 and the clipped convex fee. The same prefix events may select all variables jointly. These comparisons never charge a product of separate marginals as if it were the physical joint law.
5. [The final aggregation](cert/aggregate.py) checks the displayed numerical implications and selects the covering families. The alternative block-29 estimates, the original loose two-row estimates and the endpoint diagnostics in cliff.log are not needed for the improved X values. All bounds use proofs and finite deterministic calculations, with no sampled histories or fitted distributions.

## Checked parts and replay

The shared pool checks the following four conditional lemmas in Lean.

* PooledCost.MaskConditioning.freeze bounds a squared finite mean from a weighted comparison on pairs after exposure, using a normalized nonnegative exposed law. It uses PooledCost.PrefixPhase.paired_average for the complex norm identity.
* PooledCost.BoundedReads.holder uses positive finite normalized product laws, positive factors and bounded incidence after padding. It is used in the low and phase calculations.
* PooledCost.PositiveSixth.majorant proves the rational positive-part polynomial majorant at nonnegative scale.
* PooledCost.EventSegments.combine gives the finite rational weighted hinge sum comparison under segment bounds on the upper-event integral and mean.

The written argument also uses PooledCost.MarginalProducts.correction for the Hölder product step and PooledCost.SeparateRetry.chord, divide, split, clip, combine and sufficient for the price implications from their hypotheses. The physical projections, coefficient estimates, transfer to real comparisons and numeric bounds are written or executable checks. An end-to-end Lean theorem remains open.

From [the research root](../../README.md), run `python3 -B pooledcost/activity/replay.py --profiles --jobs 4` for the full calculation in a temporary directory. It rebuilds the original tariffs, checks the [dependency hashes](cert/dependencies.log), compiles three programs, reproduces 21 profiles and compares all summary rows. With no options it uses the saved profiles, recomputes the layout checks, numerical implications and table entries, and checks the fourth moment enumeration. Use `bash pooledcost/check.sh --kernel` for the shared Lean proofs and the new [price table](limits.log).

## What is still missing

The assumptions on activity do exclude possible fixed inputs. For instance take only labels 0 through 203 active, with identical nonzero singleton digits in one common admissible position. Its count equals that of the smallest modulo-five example, but late S1 rows entirely beyond the active interval supply none of the complete labels used for the E1 comparison. There is no implication from the number 204 alone. On an absent T1 half the physical vector is exactly zero, so the grid comparison for that half fails even for the indicator of the all-zero vector. The obstacle is to preserve enough cancellation in the low and carried products when several classes lack usable phases. The same absence does reduce the high correction, but the tables supply no uniform trade for this loss. The simple h=7 isolation calculation without the two better columns gives 0.010531746 for X, and h=6 gives only 0.394693037. These are upper estimates under the other placement tests. They show where this comparison loses precision, without suggesting the actual charge is large.

The results rely on the sixth moments and event estimates above. They do not evaluate Y. Even for all-active requests the resulting sufficient Y budget is 0.001976134, with no unconditional estimate of that size here. No protocol, proof format, sampler, threshold, or fixed request has been changed.
