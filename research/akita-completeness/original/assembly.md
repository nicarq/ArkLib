# From joint stage estimates to the response budget

> **L3 layout correction.** Use the [three physical destinations](columns.md) for each raw pair. The obsolete co-located prices cannot be used to discharge the `third` field.

## Rates for the current L4 comparison

[The Lean proof through L2](early.md) gives zero exceptional mass at each of the first three levels on every request. `through_third` supplies these estimates inside each budget. No test on the input family is required.

[TierBudget.lean](TierBudget.lean) gives three sufficient choices. Set A to the good setup event and pᵢ to the single-attempt admission, counting unreached levels as one. Let B=A∩{p₃≥1/40}. The following are joint masses, including the indicators shown.

| Obligation | CommonEstimates | TierEstimates |
|---|---|---|
| L3 | Pr[p₃<1/40] ≤2⁻¹³⁶ | Same |
| Setup | Pr[¬A] ≤2⁻¹³³ | Same |
| Fourth | Pr[B, p₄<1/40] ≤2⁻¹³⁰ | Pr[B, p₄<1/200] ≤2⁻¹³⁰ and Pr[B, 1/200≤p₄<1/40] ≤2⁻¹⁰⁸ |
| Event C for later estimates | B∩{p₄≥1/40} | B∩{p₄≥1/200} |
| Fifth | E[1_C(1−p₅)⁴⁰⁹⁶] ≤2⁻¹³³ | Same using its own C |
| Terminal | Pr[C, p₆<1/40] ≤5·2⁻¹³⁴ | Same using its own C |

The two columns give the same uniform vector of level allowances. The theorem `challenge_of_common_or_tier` permits choosing a column separately for each input and query. The [five-row L4 reduction](universal/freepair.md) targets the first column given the exterior rank, [two matrix tests](terminal/pairedshape.md), p₃≥1/40 and prior exclusions. [The unmarked calculation](terminal/singleopening.md) targets the second column under the weak lift. The same detector handles both opening regions. Its two shifted profiles give exp(−90.35) and exp(−75.50) for the two events respectively, with no extra factor of two. Both columns can use [the fifth-stage estimate](precursor/separate4.md) on four separate marginal comparisons, F₃, B₃, V₃, d₄=0 and [the terminal estimate](terminal/differences5.md) on F₃, d₄=0, C₅≤0. Pricing the matrix excess and all the missing comparisons is still required. A choice on individual histories would require a joint estimate combining the costs. For an input with [six occupied intervals](precursor/columns5.md) both columns can use .948·2⁻¹³³ for L5 under the four later tests alone. The p₃ floor already holds on C.

For the third choice `RetryEstimates`, keep the right column except for the moderate mass. In its place require E[1_C(1−p₄)⁴⁰⁹⁶] ≤ 2⁻¹³⁷+2⁻¹⁴⁹ over **all** p₄≥1/200 on B. The theorem `TierEstimates.toRetry` proves this implication and `challenge_of_common_or_retry` permits either the first or the third choice for each request. [Direct retry pricing](terminal/retryfour.md) uses the [strengthened shell coefficient](terminal/shellcross.md) and drops the moderate compression. [Either square](terminal/eitherfour.md) gives the two required prices under the earlier comparisons, weak lift, rare compression and at least one of the two square bounds. With these hypotheses the conditional calculation bounds the joint rare mass by 2⁻¹³⁰ and the joint retry integral by 2⁻¹³⁷. It leaves the cost of dropping those hypotheses open. [The shorter fourth-stage lift](universal/closerfour.md) retains these two prices with no condition on the last 1,152 big slots alone. The earlier comparisons, two local tests and remaining matrix conditions still need justification under the actual distribution.

## Older sufficient rates

[StockBudget.lean](StockBudget.lean) proves a sufficient implication on the [frozen experiment](Challenge.lean). It does not prove the hypotheses. The reduction below maps the written bounds to those hypotheses and keeps the remaining work visible.

For each request fixed before setup choose an event A on the original coins. It represents valid projections and earlier comparisons at the stages that are reached. Tests on future stages are vacuous if the stage is never visited. Use A by implication, deleting the indicators for unneeded tests before applying a grid comparison. In particular, A may include a later test which is not measurable at an earlier step. Its presence cannot justify resampling an earlier field or nonce.

Let G₃ be A together with a single-attempt probability of at least 1/40 at L3. Let G₄ add the same requirement at L4. An unreached level has score one and zero retry cost. The following are the five fields of `StageEstimates f r A`.

| Field | What must be bounded | Sufficient bound |
|---|---|---:|
| third | Mass of scores below 1/40 at L3 | 2⁻¹³⁶ |
| setup | Probability outside A | 2⁻¹³³ |
| fourth | Mass of G₃ and a score below 1/40 at L4 | exp(−92) |
| fifth | Expectation of the L5 retry cost times the indicator of G₄ | exp(−96)+exp(−94) |
| terminal | Mass of G₄ and a score below 1/40 at terminal | exp(−93) |

On every qualifying history with score at least 1/40 the cost is at most 2⁻¹⁴⁹ by [retry_price](Exceptional.lean). Use the actual power (1−p)⁴⁰⁹⁶ at L5. No L5 score cutoff is required, even for the terminal estimate. When bounding its restricted expectation one can first drop any indicators depending on the L5 proposals. The remaining ranks, earlier scores and L5 source are available before sampling those proposals. The fresh trial calculation in [first_failure](First.lean) then gives exactly the probability of exhaustion on those histories.

The Lean proof includes every applicable earlier exception separately in the bound for **each** later level. For instance the L5 charge is at most

    2⁻¹³³ + 2⁻¹³⁶ + 2⁻¹³² + 2⁻¹³⁸ + 2⁻¹³⁵.

All seven bounds are at most 2⁻¹³¹. Thus the same vector works for every request meeting the estimates and its sum is at most (7/8)·2⁻¹²⁸. Only a proof for every f and r, or a separate uniform bound for the other inputs, will give the required quantifier in [challenge_of_estimates](StockBudget.lean).

## Additional estimates at L3

For every request the [90-, 126- and 150-image calculations](universal/spectralbill.md) together give a joint L3 contribution below 2⁻¹⁴³ on the union of their tests. The `third` field would follow at L3 if bad admission outside this union costs at most 2⁻¹³⁶−2⁻¹⁴³. The [common marginal inequality](Marginals.lean) allows separate upper comparisons for the 21 groups. Only conditional laws holding on the same residual measure can be chained.

At L4, [the deterministic tilt](terminal/proxy.md) with the [Full exterior](terminal/cash4.md) reduces the spectral price at the 705000 opening cutoff to E[1_eligible R]≤268 with u=6.5. The prerequisites include the stated T₂ and binary comparisons, earlier admissions, donor comparison, and opening or correction tests. [The diagnostic](terminal/cashreplay.md) is for the full Rayleigh calculation. No observed frequency establishes the required expectation or its prerequisites.

### Replacing sufficient conditions

On the [stated root hypotheses](universal/broad.md) the [pair estimate](universal/pairbound.md) uses the [physical layout](columns.md), [six middle outputs](universal/packed.md), [divisor calculation](universal/divisor.md) and [phase gain](universal/phasegain.md). The joint bound on ordinary endpoints with max N₊ ≤ 13,000 and all exceptional endpoints, including the retry charge, is below .762·2⁻¹³⁷. On ordinary endpoints above this cutoff one can use [the corrected score](universal/scorewide.md) or [the adaptive estimate](universal/adapt.md). The [weighted moment and joint tails](universal/ngrade.md) and [individual tails](universal/nquart.md) are partial bounds for that calculation. Even adding all three universal residual tests leaves over 61% of the early L3 allowance for the complement on these hypotheses.

For the first root alternative with D₀ allowed to depend on T at fixed P₀, use [the dependent opening estimate](universal/depair.md). Its .999·2⁻¹³⁶ bound also covers all exceptional endpoints, with no change in the ordinary cutoff. The preceding 61% margin does not apply in this case. To pay for the tail one must use the actual sum of costs or a sharper estimate.

For the fifth and terminal fields together, [the joint image](universal/jointimage.md) gives a single setup exception below 2⁻¹⁵⁵, the [126-product fifth bound](precursor/narrowgrid.md) and the [terminal bound](terminal/differences5.md) on paths with the weak root lift and one joint rank equality on 2,053 cells. The [alternate restriction](universal/onewindow.md) uses 2,019 cells, separate early images and the row-20 rank increment on each sign. The [before-F version](universal/onewindow.md#retained-assumptions-and-prices) uses 33 of the original 924 direction tests. [A fixed request](universal/prefixhold.md) defeats fresh conditional ranks even on the weak lift. The 2⁻¹⁵⁵ exception does not include failures of these retained conditions.
For the setup field use [beyond](universal/beyond.md) on its stated event. When all 23 early rows are independent on both small components, the conclusion includes the full image ranks through T₄ with every listed intermediate comparison. If rows 12 or 13 are dependent it gives only the intrinsic T₂ image. Later full-grid arguments cannot then be invoked without modification. The early rank checks themselves do not have a universal price.

For L4 the [support average](terminal/mbudget.md) is an alternative to the proxy. In that argument write W for the capped cost and M for the comparison variable with E[1_good M]≤1.01². With R=(W−1−exp(6.5)M)₊ it suffices to prove E[1_eligible R]≤268 on the specified earlier law. This uses the selected source, its prefix and binary comparison, the stated coverage and the opening bound. A small maximum in [the replay](terminal/cashreplay.md) says nothing quantitative about the unsampled tail. In particular the remaining term cannot be paid by the 2⁻¹³³ setup allowance without a probability argument.

With the hypotheses of [the coherent estimate](terminal/coherent.md), the two admission tiers at L4 fit the two-tier column above. [Integrating 126 images](terminal/outerplane.md) reduces the remaining moment to a function of the earlier history. [Additional high](terminal/highplane.md) and [low images](terminal/leafplane.md) may be used if the corresponding projections pass. One must still bound the resulting moment on the actual earlier comparison law, including any histories with insufficient rank.

The [response-centered matrix estimate](terminal/adaptplane.md) gives a further two-tier option at the same rates, subject to four residual estimates. The [native rank-free scalar calculation](universal/rankslope.md) prices the earlier response without those matrix estimates.

### Eight fixed L4 moments

A different sufficient route is [radial.md](terminal/radial.md). It keeps the Full comparisons and gives a bound below exp(−92) with no spectral cutoff. Eight earlier moments must each have log at most 6.25. They keep the joint contribution of the leading eigenvalue, response and opening energies, binary comparison energy and J, a squared Gram error. The argument works for any input on the stated earlier law. Its [matrix inequality](Radial.lean) is checked given the stated projection identities. The [centering formula](Principal.lean) uses the Rayleigh and cross term hypotheses in [principal.md](terminal/principal.md).

On a law allowing eleven donors, [energyS](terminal/energyS.md) and [bprice](terminal/bprice.md) give separate estimates for the response energy and part of J. [Selfgrad](terminal/selfgrad.md) bounds another part on the same measure. The remaining factors, their dependence, and coverage of the arbitrary setup case must be priced before this route establishes an entry of StageEstimates. Earlier and additional exceptional masses must be placed in the budget once. The support average and the radial estimate are alternatives.

## What the written proofs cover

See the [unrestricted-input audit](universal/README.md) for the comparison hypotheses at each use, cases where they fail and the partial alternatives. The [five-quantity L4 test](terminal/shiftcert.md) and [centered L4 test](terminal/shape4.md) give alternative sufficient bounds on earlier histories. The latter permits one complete donor with an energy test or eleven with earlier comparisons. No automatic transfer from one fixed request to another is assumed.

* The [early coefficient bounds](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) give the L0 through L2 scores. The [L3 bound](terminal/projection.md) uses [the corrected price](terminal/scatter.md) for the [fixed input family](rank/variant.md), with zero query. [The repeated-block calculation](universal/fullbill.md) retains a test on the physical response and opening.
* On that family the rank estimates start with [T₂](rank/fullrank.md), its [two auxiliary steps](rank/next_rank.md) and [reserved positions](rank/wide.md). Use the smaller domain in [the 112-slot proof](rank/latest.md), with the [incoming constraints](rank/firstnew.md), [auxiliary and 490 raw designs](rank/smallraw.md) and [delayed row](rank/lastbands.md). These supply the joint outer rank needed in [the local correction](rank/exterior_local.md) and [forward](rank/forward.md), as well as the exterior test for [middle](rank/middle.md) and [prefix](rank/prefix.md). The earlier [120-slot argument](rank/qproof.md) and [221-direction test](rank/outerlate.md) are alternative reductions. Do not add their charges to this one. Full Tᵢ rank makes Cᵢ zero. For the [smaller domain](rank/smallbudget.md) the sum of 2⁻ⁿ for n in {147,157,149,155,168,162,165,290,177,190,1980,156,200,158} is less than 2⁻¹⁴⁶. This is the cost of the rank and donor steps at this family, before optional early exclusions in the L4 moment.
* For L4, [tilted4](terminal/tilted4.md) and its [signed refinement](terminal/signed4.md) give the required bound if one of their earlier exponential moments at rate 92 is proved. Exclude the donor comparison failures through A before applying the proof. Only the earlier exclusions, made before the grids they affect, may be retained in its moment. The [reserved opening faces](terminal/donor4.md) and [column reduction](terminal/column4.md) are partial progress. Neither the deterministic mean alone nor numerical success on recorded matrices proves this hypothesis.
* For L5 split at source energy 47,009,140. The [energy bound](terminal/penultimate.md) handles the upper tail. The [range bound](precursor/lastcells.md) covers the lower part including the conditional norm and filter tests. [Four marginal comparisons](precursor/separate4.md) give both fifth-stage rates above with sixteen products at a time and no B₂, V₂ or L3 admission tests. The earlier [range calculation](precursor/joint.md) has additional hypotheses for its stricter exp(−94) allowance.
* For the older exp(−93) terminal ceiling use [finish5](terminal/finish5.md) with all 4096 previous candidates and the original tests. For either tier above [the broader result](terminal/differences5.md) removes B₃, V₃ and the L4 score requirement from this use. The [uniform admission calculation](uniform/uniform.md) at the original caps converts the L4 and terminal energy bounds into the two score bounds used above.

The proof of the implication, the numerical certificates and the written estimates have separate verification status. This budget concerns the responses. It does not include tensor challenge failures or assert acceptance of the entire deterministic transcript.
