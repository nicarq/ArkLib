# Akita completeness at the existing proof size

Private research record. The objective is to replace the heuristic about recursive witnesses in [Akita, Appendix K, equation (340)](https://opencryptology.org/2026/1983/text) while keeping the selected caps, protocol and proof length fixed. The full claim remains open. No code in either implementation was changed.

## The unrestricted response and openings

[Charging the high pair by interval](pooledcost/switching/README.md) gives **.003973826553** for reaching L3, exhausting all attempts and having $X^\dagger\le4800$, with no rank or support hypothesis. On the full event a sufficient bound on the raw mean of $\min(11310000,(X^\dagger-1850)_+^2)$ is **37,335.415598**. The new image term clamps the argument below and adjusts the price of structural zeros on physical row 9. The mean bound remains open.

[Three lost ranks](pooledcost/thirdloss/README.md) gives **.003937927** for reaching L3 and exhausting all 4,096 attempts when at most 23 rows are inactive and deleting the first 640 columns lowers the sum of the two native ranks by at most three. With all labels active the upper bound is **.003781862**. This covers every early readout rank.

[Pricing before the opening point](pooledcost/directscore/README.md) applies to every fixed admitted input. The probability of reaching L3, exhausting all attempts and having the pre-point score $X\le2832$ is at most **.003994927763**. The corresponding intersection with $X+g\le2865$ costs at most **.003968493282**. A raw mean of at most 7,573.512832 for $\min(2365320,(X-1850)_+^2)$ would suffice without either restriction. That mean is open.

[Up to 23 inactive native labels](pooledcost/fewrows/README.md) gives **.003964768** for reaching L3 and exhausting all 4,096 attempts when deleting columns 0–639 lowers the total of the two native ranks by at most two. This allows every placement of the inactive rows and every early readout rank. With all labels active the bound improves to **.003813963**.

[The four remaining low images](pooledcost/taper/README.md) give **.003839219** for the probability of reaching L3 and exhausting its attempts whenever all native rows are active and deleting columns 0–639 lowers the two ranks by at most two in sum. This includes every all-active pair of ranks (1,1), with no realized energy or early rank restriction. For the intersections with early readout rank at least 1,024 and 2,048 the bounds are **.002315717** and **.001752952**. The calculation uses [the joint tests](pooledcost/jointten/README.md), [all partial openings](pooledcost/partials/README.md), [the ten-target comparisons](pooledcost/fullgroups/README.md) and [a shared-suffix mask estimate](pooledcost/maskrank/README.md).

With every native row active and a total rank loss of at most two on deleting the first 640 columns, [upper bits of response digits](pooledcost/pairgrid/README.md) give a joint bound of **.004** for L3 exhaustion and a centered sum on blocks 14, 15 and 29 at most .192600. This covers rank one in both fields without a tail restriction beyond the deletion bound.

With [sixteen residue classes and direct plane prices](pooledcost/upperdigits/README.md), the joint L3 exhaustion bound is **.003418203** through 38 missing ranks and **.001239447** through 32. These estimates allow every placement of those deficits.

[One fixed equation on the setup entries](pooledcost/oneequation/README.md) permits a fully determined entry. Under the joint test the L3 exhaustion bounds are **.001455614** with all rows active and **.002380165** with at most 47 inactive. Explicit examples have no tail columns in use and both ranks between one and 64.

[Preserving the ordinary products while varying the setup prefix](pooledcost/freeprefix/README.md) gives **.001454909** for joint L3 exhaustion with all rows active and **.002379460** through 47 inactive rows. These estimates require the joint projection test. Explicit examples have both ranks as low as one.

[Four differences on correlated rows](pooledcost/localsteps/README.md) give **.001128782** for reaching L3 and exhausting its attempts when the total root rank deficit is at most 20. The estimate is **.000881146** through fifteen. No local restriction on the input is needed.

[Three differences on correlated rows](pooledcost/grouped/README.md) give **.000977248** for reaching L3 and exhausting its attempts when the two root rank deficits total at most 15. Through ten the estimate is **.000882998**. This covers all placements with no local deletion or energy condition. The block 15 substitution step alone permits twenty missing ranks.

The [208-image estimate](pooledcost/eightrows/README.md) reduces the joint bound for L3 exhaustion and the proposal tests to **.000225837**, compared with .000483687 for the earlier tests. For the full event, **.003753712** would suffice for the remaining raw expectation. That estimate is open. The [two-mean calculation](pooledcost/eightrows/means.md) also gives a joint bound of .004 with the remaining 102 scores at most .207850 whenever at least 977 root rows are active, and .297139 with all rows active.

The **unrestricted probability remains open** on the original 73,231-byte plan. For any fixed admitted input and ordinary query under the shared ideal setup, the [four-output comparison](pooledcost/packet/README.md) lowers the upper bound on $\mathbb E[1_{R_2}D]$ from [11.392924065](pooledcost/capped/README.md) to **10.645216482**. The combined low and middle mean is at most **12,165,675**. This is a charge that can exceed one. The [diagnostic](residualrank/response.md#integrating-the-test) needs this expectation and two image terms to fit **0.000100309** together.

The [high-pair and retry calculation](pooledcost/highpair/README.md) bounds the probability of exhausting L3 **and** satisfying any of the [original five tests](pooledcost/balanced/README.md#what-to-measure) by **0.000060952**. Raising all five thresholds by 1,187 gives **0.002010466** for the larger joint event. A raw expectation of **0.001978753** would suffice for the [remaining cost](pooledcost/highpair/retry.md#what-remains-outside-the-tests). This expectation remains open.

With [at most 47 inactive root rows](pooledcost/activity/README.md) and arbitrary dependence among active rows, the response fee X is at most **.003899891**. The joint probability of L3 exhaustion and a remaining image score at most .184 is at most **.003983077**. The [same proof](pooledcost/activity/scaled.md) gives **.003971708** at .273 if every row is active. The remaining image term is open.

The [partial charge](pooledcost/envelopes/proposal.md) reduces the remaining expectation pointwise, keeping the same sufficient bound of **.003497259**. An alternative uses [two means](pooledcost/envelopes/README.md) on the reached law. For instance the response moment plus 1.487439 times the excess of the 102-image score above .200 would suffice at a combined mean of **.001327838**. This is a sufficient condition only.

The [combined column bound](pooledcost/combined/README.md) covers 161 tests at the same joint probability of **.000483687**. A complementary bound uses one draw before the L2 opening point. It leaves an expectation of at most **.003497259** to prove. For instance the eighth norm of the positive signed excess at a uniform column at most **3,942** would suffice.

[One actual proposal](pooledcost/proposal/README.md) now suffices to test the joint response and 102 remaining image scores. The probability of exhausting L3 and meeting any of 135 inequalities is at most **.000483687** at cutoff .250. A raw mass at most **.003497259** for passing proposals missing them all would suffice for .004. This remaining probability is unknown.

The [finite sampling calculation](pooledcost/population/README.md) permits a different choice of two coefficients at each reached history. For example, the image coefficient .839 now allows **.543** on the response. The joint probability of exhaustion and the union of [ten tests on the residual score and response moment](pooledcost/population/README.md#a-sufficient-expectation-on-every-input) is at most **.004** for all inputs. The unrestricted result still needs an estimate of a single reached expectation, with **.003220148** sufficient.

The [rotation estimate](pooledcost/rotations/README.md) applies to **every fixed request**. It scales the two retry arguments by .839 and pays .000002306 for exceptions. Removing 198 covered images leaves one response fee and one residual fee. A sum at most **.003220149** would suffice. The residual fee vanishes when the sum of the other 102 centered image scores is at most .088565.

The [eight-class comparison](pooledcost/overlap/README.md) gives **.002256782** through ten missing ranks and **.000958510** through nine, without further rank or energy conditions. The two critical cases at ten allow arbitrary energies on two images, using the other cells in their columns.

The [affine row comparison](pooledcost/affine/README.md) gives **.000904799** whenever the two root rank deficits sum to at most eight, and **.000882338** through seven. These bounds account for all 300 images and the response together. They require no local deletion or energy test.

[Paying for unknown images through the other cells in their columns](pooledcost/coverage/README.md) gives **.002843133** for reaching L3 and exhausting the proposals at total root rank deficit up to five, and **.003596044** through six. These results use no further local or column-deletion condition. The corresponding unrestricted upper bound remains open.

The earlier [198-image estimate](pooledcost/bridge/README.md) applies to every input. It would suffice to bound the sum of the [response fee](pooledcost/separate/README.md) and one fee on the remaining 102 images by **0.003122801**. This sum is unknown. Using the earlier charge D instead, the [centered calculation](pooledcost/centered/README.md) leaves **0.000132492** for D in expectation, twenty miss costs and 82 remaining excesses together.

With both field ranks at 1,024, the [response images](pooledcost/residues/README.md), [two opening blocks](pooledcost/openings/README.md) and [last ten images](pooledcost/box/README.md) now give **0.003386435** for reaching L3 and exhausting the proposals. [Locating whole missing labels](pooledcost/lanes/README.md) gives **0.003705034** with total rank deficit up to four. Neither calculation requires a column deletion test. At global deficit up to five, a local deficit up to four in block 6 suffices for **0.003717759**. The estimates combine written proofs, rational calculations and Lean lemmas. The unrestricted probability remains open.

For the [individual output comparisons](pooledcost/strips/README.md), the new response fee alone is at most **0.001463949** when the two root rank deficits sum to at most 47. With the stated additional deletion and rank conditions, the probability of L3 exhaustion is at most **0.003006020**, or **0.002600250** with total deficit at most 19. These conditions also cover some inputs with no rank in the last 1,152 columns.

There is a [stronger result with a rank hypothesis](pooledcost/sixth/README.md). Suppose both field ranks of the root digit matrix are preserved on columns $[1408,2560)$ and their deficits from 1,024 sum to at most 47. Then the original response costs at most **0.000046657** in expectation and the joint L3 exhaustion probability is at most **0.003751499**. This permits zero early response rows. [Without rank preservation](pooledcost/priced/README.md) the deficit bound alone gives 0.251418917 for the response.

The [four-word opening theorem](fourword/README.md) handles arbitrary deficient ranks. The [weighted test of neighboring digits](fourword/residual/envelope.md) cannot resolve the unrestricted question with either proposed polynomial. Its [guarded event is frequent](pooledcost/weighted/README.md) even on families with a small original response cost. [The response guide](pooledcost/README.md) separates these calculations and lists the hypotheses and checks. The [Lean index](leanpool/README.md) records theorem types and dependencies.

## Exact fourth-order allowance for paired lanes

The [quartet count](quartet/README.md) lowers the original expected response bound from **0.000625404** to **0.000613232** and joint L3 exhaustion from **0.003092805** to **0.003080828**, including the response. The [same twenty repeated periods and sixteen signed periods](pairedlanes/README.md) apply under the earlier setup and comparison hypotheses. Lean proves that 2,908,398 parts per billion is the smallest integer ceiling for the additive fourth-order allowance. The [price calculation](quartet/pool/modules/Ceilings.lean) keeps the 73,231-byte schedule.

## Wider intervals of active digit columns

For [every interval of 88 consecutive columns](widerange/README.md) with signs repeating after eight rows, the expected response charge is at most **0.003029176** and joint L3 exhaustion at most **0.003354262**. For 53 consecutive columns with signs repeating after sixteen rows, the respective bounds are **0.003013234** and **0.003344680**. These allow every ordinary query and any nonempty active subset inside the interval. The direct calculation includes the response and uses separate half prices on 32 physical columns.

## All digit lanes on the listed periods

For [all nonzero common rows on twenty digit periods](pairedlanes/README.md) and every ordinary query, the original expected response charge is at most **0.000625404**. The joint L3 exhaustion bound is **0.003092805**, including the response. Both bounds hold on sixteen of those periods with either sign on each of sixteen repeating rows. There is no lane-rank condition. The [rank obstruction](pairedlanes/readings.md) confines the exceptional fourth-order terms to weight 507/307,328. The opening calculation also [allows distinct root rows](pairedlanes/README.md#a-comparison-for-varying-rows) when the stated activity and other comparisons hold. The plan remains 73,231 bytes.

For the earlier [unit in the span](oneextension/README.md#the-span-condition), the [full-mass calculation](pairedlanes/pricing.md#unit-in-the-span) improves the two estimates to **0.000244444** and **0.002718061**.

## One unpaired lane in a periodic input

For identical nonzero digit rows at [twenty periods](oneextension/README.md), one nonzero lane with a zero partner suffices for all ordinary queries. The original expected response charge is at most **265,058 parts per billion** and joint L3 exhaustion at most **0.003957371**. On the sixteen listed periods with signs repeating every sixteen rows, the bounds are **274,412** and **0.003966253**. The [span test](oneextension/README.md#the-span-condition) also includes some rows with paired entries only. [Lean checks the comparison of sorted frequencies](oneextension/SortedCap.lean).

## The original response with only a short interval of active columns

For [signed copies with support in any 27 consecutive digit columns](sparsecost/README.md), the original expected response charge is at most **0.002973777**. The direct joint L3 exhaustion bound is **0.003306394**, including the response. This covers every ordinary query and all 256 sign patterns repeated after eight rows, with no lane-rank condition. The four earlier low cells [share the same setup](sparsecost/sources.md). The [empty-block comparison](sparsecost/pricing.md) allows a single occupied column anywhere in the input.

## Two independent lanes

For identical rows of [lane rank at least two](twoextension/README.md) at the twenty listed periods and any fixed ordinary query, the expected response charge is at most **275,445 parts per billion** and joint L3 exhaustion is at most **0.003967651**. For [either sign on each of sixteen repeating rows](twoextension/README.md#signed-inputs), the corresponding bounds are **285,111** and **0.003976533** on sixteen of those periods. The [two-lane test](fewlanes/rank_two.md) can lower both charges. The proof counts the incidence of deficient opening directions. It preserves the 73,231-byte schedule.

## The original response with either row sign

For [each sign pattern repeating after 16 rows](signedcopies/rows.md) and 16 admitted digit periods, the original response costs at most **257,651 parts per billion** and joint L3 exhaustion at most **0.003950147** under the rank-three lane condition. The signed versions of the example family at ranks 0–15 cost **29,538 parts per billion** and **0.003730913**. These estimates apply at every ordinary query with the same schedule.

## Fixed examples at lane ranks zero through fifteen

[One family at every lane rank 0–15](fewlanes/README.md#a-witness-at-every-lane-rank) has original expected response charge at most **27,581 parts per billion** and joint L3 exhaustion at most **0.003037553**. For the input with [all $2^{30}$ coefficients equal to one](fewlanes/README.md#results-on-fixed-inputs), the bounds are **82,909 parts per billion** and **0.003091373**. These examples allow every ordinary query on the fixed 73,231-byte plan. The lane rank measures a list of polynomials modulo 19. The examples have root rank one and make no assumption of independence across copies.

[The two-digit estimate](fewlanes/projection.md) counts up to 32 projected words of one common mask sum, keeping the possible parity restrictions. For [all twenty periods at lane rank three or higher](fewlanes/README.md#extending-the-previous-rank-three-condition-to-twenty-periods), the original response charge is at most 248,784 parts per billion and joint L3 exhaustion at most 0.003941265. This uses the earlier lane test without a high-digit condition.

## The original response at twenty digit periods

For identical nonzero rows at [all twenty periods with the rank-six input condition](splitprice/README.md#repeated-rows-at-all-twenty-periods), the expected response charge is at most **271,307 parts per billion** and joint L3 exhaustion at most **0.003963555**. At eighteen of these periods the respective bounds are **267,920** and **0.003960610**. These hold for every ordinary query on the 73,231-byte schedule.

For other fixed inputs satisfying the same image comparisons at each passing L0 mask, [the three baselines](splitprice/README.md) are 0.003692690, 0.003695278 and 0.003703077 for zero, one and four split outputs. Each still needs the original expected response charge. The split comparisons use no joint law of the halves.

## All sign patterns of period dividing 16

For [signed copies repeating every 16 rows](signedcopies/sixteen.md) outputs 0–3 of block 29 admit separate half comparisons when the digit columns have period 1 through 20, 32, 64 or 128. They also hold for support in at most 27 consecutive columns starting at or above 256. The [enumeration](signedcopies/sixteen.log) covers all signs, using negation symmetry. The block 29 selected loss is below $2^{-90}$.

## A comparison for each of the five longer periods

[The cyclic rank proof](cyclic29/README.md) covers identical nonzero rows of digit periods 24, 28, 32, 36 and 40. The first three have all 300 whole comparisons. For the last two, only one output uses separate halves. The block 29 loss is below $2^{-83}$ in selected mass. [Lean](cyclic29/Orbit.lean) verifies the cyclic identity. The separate [finite computation](cyclic29/orbit.log) bounds the ranks over both large fields. The schedule is unchanged.

## Six unconditional outputs in the last block

For [arbitrary signed copies of one nonzero row](signedcopies/wide29.md) and every ordinary query, six whole outputs in block 29 bring the unconditional comparisons to **296 of 300**. Local rank tests give two separate half comparisons for each of the final four outputs. The ten comparisons together cost less than $2^{-90}$ in selected mass plus the stated charge for a failed test. Pricing these halves in an exhaustion estimate requires the [half tariff](partialrank/README.md#pricing-two-halves). These results use the same 73,231-byte schedule.

## Thirteen response blocks at every positive root rank

For [one family at each rank 1 through 1,024](strata/README.md), the original expected response charge is at most **27 parts per billion** and joint L3 exhaustion at most **0.002202980**. Both bounds hold for every ordinary query outside a fraction below $2^{-246}$ of the specified prototype assignments. A split-block estimate of **5,506 parts per billion** and **0.002844177** applies outside a smaller fraction below $2^{-41114}$. These are counts within the families. They place no distribution on application inputs.

[Lean checks the cyclic shift argument](strata/cycle.md) for both opening periods. The [row count](strata/tables.md), [fresh suffix argument](strata/products.md), [300 image comparisons](strata/images.md) and [response estimates](strata/response.md) use the fixed honest shared setup and unchanged [73,231-byte plan](refs/schedule-catalog.tsv#L94). A universal bound for arbitrary fixed admitted tables remains open.

## The actual response using five late pairs

The [separate-pair estimate](fiveactive/README.md#combining-with-the-300-images) covers identical root rows with 18 possible digit periods and lane rank at least six, at every ordinary query. Its original expected response charge is at most **267,920 parts per billion** and joint L3 exhaustion at most **0.003972762**. The six-lane example with only three early products gives **44,895 parts per billion** and **0.002836378**. This uses the fixed 73,231-byte plan.

## All 300 images for periodic or localized signed copies

The [block 29 comparison](signedcopies/tail29.md) completes the 300 images for signed copies with signs repeating every eight rows if the common row is supported in any 27 consecutive digit columns or has a digit period of at most 13. The period range extends to 20 or 21 for some shorter sign cycles. For every ordinary query the [joint L3 estimate](signedcopies/tail29.md#joint-l3-cost) is **0.003704842 plus the original expected response charge**. The result uses no tail condition.

## The zero input and the first 290 images of signed copies

On the [all-zero table](zerorow/README.md), both the original expected response charge and joint L3 exhaustion vanish at every ordinary query. On a reached L2 prefix, energy at most 33,500 in every column of every passing successor suffices to make the response charge zero. This includes a [nonzero example](zerorow/README.md#one-support-certificate) at a specified prefix.

For [arbitrary signed copies of a nonzero row](signedcopies/body.md), the [block 15 comparison](signedcopies/point15.md) adds ten positions for less than $4\cdot10^{-12}$ in selected mass. This covers all images in blocks 0 through 28. The last ten images and the actual expected response cost need separate bounds. The [73,231-byte plan](refs/schedule-catalog.tsv#L94) is unchanged.

## A complete L3 estimate at rank one for signed repetitions

Take 1,024 copies of one row with a repeating string of 256 signs. Under the [common-row tests](repeatcost/README.md) the actual expected response charge is at most **5,506 parts per billion** and joint L3 exhaustion is at most **0.002844177**, including the response. [Counting just the common row](repeatcost/tables.md) puts the exception below $2^{-45757}$ for all ordinary queries and all $2^{256}$ sign strings simultaneously, using the full set of word values whose digits negate exactly. The all-positive case also has this estimate over arbitrary canonical word values. Each bound is for a fixed admitted request. The [73,231-byte schedule](refs/schedule-catalog.tsv#L94) is unchanged.

## Image comparisons for signed copies and for the last block

[Signed copies of any one nonzero root row](signedcopies/body.md) have joint image comparisons in all blocks except 15 and 29. The selected loss on these 280 positions is below $2^{-63}$ even with arbitrary signs and no tail condition. This includes every position of the 104-image excess and the earlier 36 positions in the six T1 windows.

[Additional comparisons for block 29](lastviews/README.md) keep the arbitrary-input reference at 0.003899826 and narrow the remaining missed charge. The [single-address condition](lastviews/address.md) removes all ten last-block positions, including on examples with 945 active rows and no active tail column. A missed comparison is still possible on other inputs.

## Pricing the actual carry on the high cells

The [high-digit inequality](carriedcost/README.md) lowers the original expected response charge to **5,506 parts per billion** and the joint L3 exhaustion bound to **0.002844177** under the [split-block tests](fullcost/inputs.md). The stronger thirteen-block tests give **27 parts per billion** and **0.002202980**. The latter estimates apply at every ordinary query to each admitted table outside [the counted exception](earlywide/all.md), of ambient fraction below $2^{-147721}$. On the explicit family of 94,143,178,827 tables the bounds are 2,674 parts per billion and 0.002607944 at every ordinary query, or 12 and 0.002029979 at the zero query. The proof size remains 73,231 bytes.

## A partial response bound that covers identical rows

The [first-harmonic comparison](middlepartial/README.md) charges **39,285 parts per billion** to remove the high and low cells, the projected opening and all carried-middle frequencies except the first pair on qualifying columns. It uses 90% of the response credit. The [local tests](middlepartial/sources.md) hold on all 512 columns when the 1,024 rows are copies of any one nonzero admitted row, at every ordinary query. The comparison needs no spare setup coordinate. The residual keeps the first harmonic, any unprojected openings, the actual pooled price and the pass. Together with the two image terms it has 60,889 parts per billion left under 0.004.

## Every ordinary query on almost all canonical tables

The [four-row count](earlywide/all.md) gives **633 parts per billion** for the actual expected response charge and **0.002789883** for joint L3 exhaustion including that charge. This holds for every ordinary query on every fixed admitted table outside a set of fraction below $2^{-147721}$ in the uniform count of canonical tables. [A local count](earlywide/README.md) with 300,826 free words and all other words held fixed gives 45,182 parts per billion and 0.003611069 outside fraction $2^{-487}$. These are fractions of assignments. They give no bound on how often an application selects an exceptional table.

## The actual response on a class of fixed inputs

Under [the rank and opening tests](fullcost/inputs.md) the original expected response charge is at most **45,182 parts per billion**. The [joint L3 bound including the response](fullcost/README.md) is **0.003611069**. The explicit family has 94,143,178,827 tables including equal and opposite rows. It has a stronger estimate of **0.003163572** for every ordinary query, and **0.002453415** at the zero query. The estimates use the original honest shared setup and the unchanged proof plan.

## All 300 images on inputs where the tail preserves rank

When columns 1,408 through 2,559 preserve both ranks and the combined deficit is at most 47, [the joint L3 estimate](repairclass/README.md) is **0.003704842 plus the original expected response charge**. That leaves 295,158 parts per billion under the 0.004 diagnostic. A separate [static test](fullrankearly/README.md) certifies the T1 rows used for the response, including an admitted rank-1,024 example for every ordinary query. Its stronger version with five opening rows covers thirteen full blocks.

## A combined response comparison for any fixed input

For [the original expected response charge](mixedcost/README.md), **1,895 parts per billion** cover both high cells, individually qualified low cells at five active slots and projected openings. This uses 80% of the credit. The [stronger replacement](mixedcost/guard.md) absorbs 805 units of remaining deviation at floor-average image energy at most 4,816. It leaves the pass, pooled cap and actual image multiplier in the remaining expectation. The joint L3 diagnostic leaves 98,279 parts per billion for that expectation and the two remaining image terms. Their sum is open.

## All ranks in the six T1 windows

All 36 residual positions in blocks 23–28 now have [honest comparisons](twolive/README.md) under the stated setup and the earlier price allowances. This includes rank zero with six through nine live rows and the cases where only correlated interiors move. [The final count](lateone/dense.md) uses the starts of the eleven-slot labels. In the closest case a miss needs at least 34 independent arrivals, but the window allows at most 33.

The [joint L3 bound](interiors/price.md) is **0.003899826 plus three remaining costs**. These are the missed charges after [the extra tests at 20 positions](interiors/ends.md) in blocks 15 and 29, the excesses at 104 other positions and the expected response charge. They have **100,174 parts per billion** in total under the 0.004 diagnostic. The result applies to each fixed admitted request and ordinary query in the honest ideal experiment. It does not establish that the remaining costs fit. The [73,231-byte schedule](refs/schedule-catalog.tsv#L94) is unchanged. The sections below record earlier estimates with their original hypotheses.

## Two signs moving together

For [the 36 late T1 positions](twolive/README.md), every remaining two-sign miss must use a low band. Each earlier interior rank must strictly exceed its rank after the active target entries are exposed. The only possible surviving ranks are $(1,1)$, $(2,1)$ and $(2,2)$ up to exchange. With ranks $(1,1)$ each sign must move at least three interiors and the largest fully projected set has size three through six, strictly larger than both earlier interior ranks. At size six both earlier ranks must be three or four. [The joint charge](interiors/price.md) still leaves **100,174 parts per billion** for the unresolved costs under the 0.004 diagnostic. The honest setup and 73,231-byte plan are unchanged.

## A complete L3 bound on one signed input

On the [four-shift root at the zero query](middlecost/openings.md#exact-input), the [joint probability of reaching and exhausting L3](signed/README.md) is at most **0.002429921**. This includes the response. Its [original expected response charge](signed/credit.md) is at most **33 parts per billion**. The image calculation covers all 300 positions, using [ten outputs jointly per block through block 28](signed/repair.md) and [ten individual comparisons in block 29](signed/tail.md). These results concern the honest ideal setup, the fixed input and the unchanged 73,231-byte plan. A uniform bound across inputs and full recursive completeness are open.

## An actual response expectation

For [the signed root with four shifts and the zero query](middlecost/openings.md#exact-input), the [pooled response bound](jointcost/README.md) is **2,515 parts per billion** with no residual response expectation. The proof combines [the carried middle digits](middlecost/middle.md), [the energy of the earlier inputs](earlierenergy/earlier.md) and [a four-coordinate opening test](jointcost/normals.md) on one proposal. The resulting L3 estimate for this example leaves 97,659 parts per billion for the remaining image terms under the 0.004 diagnostic. Other roots and queries still need a response bound.

## When at most one sign moves in the six windows

In each of the 36 positions in blocks 23–28, [rank zero](projections/README.md) is covered even with six through nine live products. If only one sign still moves after target exposure, the same holds at [rank one](lateone/README.md) and [all higher ranks](lateone/multibasis.md). The [interior comparisons](interiors/README.md) also cover every starting rank of at least five. These results concern the fixed honest request and the shared ideal setup.

The [joint estimate](interiors/price.md) leaves **100,174 parts per billion** under the 0.004 diagnostic. It still charges uncovered cases where both signs move, 20 other positions tested separately, excesses from 104 positions and the pooled response. The plan uses 73,231 bytes. The entries below record earlier stages with their own budgets.

## The two high digits of the response

[The high-digit bound](highcost/high.md) removes both high cells from the expected response price for any fixed admitted root and ordinary query. With one fifth of the response allowance left for the residual, this costs at most 419 parts per billion, or 440 if projected openings are also removed. The residual includes the carried middle pair, low cells still charged, unremoved openings and the actual image prices. These are alternative bounds on the same expectation. The proof still uses 73,231 bytes.

## What the response actually costs

[One shared opening point](pointcost/all_openings.md) gives a nine-outcome upper comparison for all 240 opening prices, with an exceptional prefix probability below 0.204 parts per billion. [A stronger test](pointcost/projected_slots.md) uses a single active slot. [The low-digit comparison](lowcost/low_charge.md) averages the low cells of qualifying columns on the same setup and mask law. For example, a guard increment of 600 with eight active slots and one fifth of the response allowance costs at most 14 parts per billion in addition to the remaining pooled expectation. The latter is still open for arbitrary roots. Both comparisons preserve the 73,231-byte plan.

## When interiors share directions

[The mixed-direction estimate](faces/README.md) treats interior products that can move on either sign. [A separate offset estimate](paired/README.md) treats one moving sign, including a pair of interiors with a nonmonomial ratio. [Monomial directions](monomial/README.md) and [five moving halves](five/five.md) have their own comparisons. [The new Fourier bound](frequencies/README.md) lowers the [L3 reference charge](faces/price.md) to 3,899,687 parts per billion. The actual missed costs and the response expectation still need bounds.

## Ranks zero through eight and the response cost

[The new L3 estimate](residualrank/README.md) leaves 100,309 parts per billion for the unresolved costs under the 0.004 diagnostic. A rank-zero miss requires at least six live products. At positive rank all remaining variation must be determined by the interiors, and the earlier rank-eight example is covered. [Pooling the response](residualrank/response.md) also reduces the multiplier for the raw excess from seven to five. The miss prices, other image excesses and response expectation remain unbounded in general. The schedule is unchanged.

## Remaining ranks in the six T1 windows

[The affine comparison](affine/README.md) covers every whole rank of at least nine after the active target entries are fixed. In blocks 23–28 the remaining misses have ranks zero through eight. The same argument gives scalar rank tests for 20 more positions in blocks 15 and 29. [The revised probability bound](affine/README.md#charging-actual-misses) charges only the capped prices of missed positions among these 56. Their expected cost, the other 104 positions and the response cost remain open. [The source review](affine/sources.md) records the five repository checks and local IACR searches.

## Frequency of uncovered intermediate ranks

The [new input tests](middlelaw/README.md) bound the reached probability of an uncovered position in the certified T1 windows by $2^{-2036}$ on the earlier good event. They cover arbitrary repeated coordinate choices with all earlier rows active, near-full earlier observations and some sparse or correlated inputs. Uncertified windows still require a probability bound. [The source review](middlelaw/sources.md) records the new Graphify search and the recheck of all five Lean repositories.

## Twelve-word laws on the shared setup

The [six T1 windows](reverse/README.md) account for 36 of the 160 residual L3 images. For every fixed root the new tests cover zero rank after the first observation and several cases with strong setup reuse. When the relevant T0 rows avoid the first 256 setup entries, all 36 positions pass the comparison outside the counted exceptions. The [remaining event](reverse/README.md#what-follows) for general roots, the other 124 positions and the response cost remain open. The [source review](reverse/sources.md) covers the latest five repository revisions checked for this calculation.

## L3 failure with dependent words

The [new L3 comparison](general/README.md) lowers the number of words in each image test from 32 to 12. Two independent relations among those small projections per image still leave 20,009 parts per billion for the remaining costs under the stated hypotheses. Proving how often the shared setup supplies these comparisons, and controlling the response cost on the same law, remain open for arbitrary honest inputs.

## Repeated setup images

The [repeated-image comparison](repeat14/README.md) covers the period-300 example, arbitrary repetitions and scalar mixtures, and a broader class of polynomial matrices. It bounds the contribution of block 14 to the trial estimate by 17 parts per billion. General polynomial mixing and the remaining score distribution are open. The [weighted roadmap](repeat14/progress.md) identifies the main missing probability estimates.

## Block 14 with dependent images

The [new comparison](freshrow/README.md) removes the cap on exposed rank. One opening row with 18 images left after two projections suffices for a 17 parts per billion upper bound on reaching L2 with a large block-14 score. A second argument treats relations spread across many rows. For arbitrary fixed requests the bound still charges the probability of dependence among at most eight output words, along with the remaining L3 score. The full completeness claim is open.

## Frequency under the shared setup

The [L3 frequency bounds](sharedtail/README.md) separate the probability of a trial miss from the remaining source and image costs. The [block-14 calculation](sharedtail/block14.md) controls ten more images jointly for roots satisfying an explicit rank test. The [review](sharedtail/review.md) corrects the earlier digit layout, rules out two proposed L4 arrays and checks the terminal bit budget. An unconditional pass rate for arbitrary roots remains open.

## Conditional L3 bounds for the classzero histories

The [middle-digit comparison](middlebound/README.md) brings the six earlier misses below the same L3 threshold. All 70 archived entries now pass, including two duplicates and the zero-root shortcut. The calculation fixes each L2 history. We still need to bound how often arbitrary honest executions fall outside the test.

## The remaining 160 images

The [collective comparison](collective/README.md) bounds L3 exhaustion by 0.001146142 plus one expected charge for the 160 images and source moments. The charge permits arbitrary dependence between images. The remaining target is 0.002853858 on the actual reached law. The protocol still uses 73,231 bytes.

## Shared setup and recursive witness distributions

The [140-image comparison](halfrows/README.md) uses 132 whole images and eight more priced by their two halves. Its L3 exhaustion bound is 0.003946938 plus the probability of exceeding the stated budget, which still reads 160 actual images and the source moments. [Recursive transport](halfrows/transport.md) bounds later events using one raw draw per fold with the original setup. For the 1% L3 and L4 diagnostic it suffices to bound two expected costs on that law by 0.003493047 in total. Neither their general bound nor the full completeness theorem is proved.

## L3 columns and L4 digit planes

The [review and replay guide](columnlaw/review.md) separates the Lean comparisons, the 70-entry calculation and the remaining distribution claims. The [L4 sign count](l4scope/planes/planes.md#33-locked-cells) explains why a bound over arbitrary digit arrays would be too strong. [Packing excludes that array](sharedtail/review.md).

## Direct L3 exhaustion

[Pricing one physical column](directl3/README.md) bypasses simultaneous failure of six sufficient tests. The six conditional bounds are now 0.3458% to 0.3578%. For an arbitrary fixed request the [shared-setup bound](directl3/images.md) gives 0.3942% plus the mass of exceeding the earlier price budget. A different [first-moment target](directl3/marginal.md#charging-only-the-remaining-histories) charges only histories missed by the direct test. Neither remaining distribution estimate nor the L4 energy claim is proved in general. The direct fp32 proof stays at 73,231 bytes.

## Simultaneous failure in twelve blocks

[The twelve-block calculation](blockcover/README.md) separates lack of randomness from failure of the energy tests. The zero witness has no cancellation and passes all six tests. For nonconstant products the simultaneous projection exception is below $2^{-2033}$ at combined rank at least 1,895, with separate coverage for a [rank-three family](blockcover/windows.md#a-rank-three-family). [Partial projections](blockcover/profile.md) can be combined under arbitrary dependence. The [remaining pair estimate](blockcover/pairs.md) uses 70 classes for a sufficient test before observing the setup. Its frequency on arbitrary roots, the signed leading-square estimate, eligibility and the L4 tail remain open. The schedule still uses 73,231 bytes.

## Low-row dependence with inactive blocks

[One partially free block per term](lowrankcost/README.md) now suffices. Every low cell that passes the stated distance tests has at least one active candidate. The [parity contribution](lowrankcost/residual.md) fits even for identical parity patterns across columns. The other terms can lose up to 48 bits of the local digit grid under the displayed price estimate. A [sparse family](lowrankcost/sparse.md) also has a bound before the eligibility filter. For general fixed requests the new residual, the square of the leading harmonic, eligibility and the L4 tail remain open. The schedule stays at 73,231 bytes.

## Fourth-order low-row dependence

[One low cell per term](fourrows/README.md) is enough to bound the low part of the shared-mask covariance by one part per million plus a [weighted residual](fourrows/residual.md). This quantity enters the six-test estimate through a separate probability inequality. The estimate uses any three of [twelve candidate blocks](fourrows/projection.md#seven-more-blocks-before-the-setup-is-exposed) with separate local observations. For several classes, including examples at every rank, the remaining low cost fits the proposed allowance under the stated moment certificate. Bounding that residual for arbitrary roots, the first-harmonic square and earlier eligibility remains open. The proof still uses 73,231 bytes.

## Two columns under the same masks and point

[The shared-randomness calculation](pairmass/README.md) reduces the L3 test question to two weighted covariance sums under one draw of 930 signs, plus the probability of missing the earlier history conditions. It accounts for the high digit, carried middle remainder, common point and cross terms with the squared first harmonic. The [signed calculation](pairmass/signed.md) alone improves the six conditional upper bounds to 1.2506% through 1.2861%. A [finite example](pairmass/signed.md#a-limitation-of-signed-covariance) shows why zero signed covariance would still be insufficient. The [remaining target](pairmass/README.md#remaining-probability-question) allows 206 ppm on the weighted average of the two normalized sums. Both the covariance and earlier eligibility obligations remain open for arbitrary fixed inputs. The protocol still uses 73,231 bytes.

## How often all six L3 tests fail

[Two finite models](exteriorlaw/obstruction.md) agree on the full distribution of each column given all images. The probability of missing every L3 test can still be above 0.4410% in one and below 0.0032% in the other. These models isolate a gap in the available information. Neither has been shown reachable by an honest prover. The [new reduction](exteriorlaw/pairs.md#an-integrated-target) gives a sufficient 0.4% target in terms of earlier histories and two columns sharing the same draw. Both estimates remain open for arbitrary inputs. The [family calculation](exteriorlaw/families.md) bounds the reached probability below 4.0002% under the stronger hypotheses and a prespecified choice of images. This is a failure of the sufficient tests, which can occur on successful proofs.

## Reached L3 pass floors and eight L4 images for every fixed request

The [new calculation](historymass/README.md) bounds the energy of all eight T3 images of row 9 below 1,029,572 except on joint reached mass below $2^{-64}$, including arbitrary rank-deficient roots. [Six tests](historymass/columns.md) omit 126 T2 image prices and give L3 pass floors between 2% and 60%. The reached probability of assigning a floor that is too high is below $2^{-32}$. [Single low digits](historymass/digits.md) have a separate bound before nonce selection. We still need to estimate how often no test applies and how often a passing raw proposal exceeds the [remaining L4 energy budget](historymass/README.md#what-remains). The schedule stays at 73,231 bytes.

## Joint L3 and L4 failure and arbitrary L4 inputs

For every fixed legal L4 input of energy at most 25,033,103, the [symmetry argument](admissionlaw/README.md) bounds conditional exhaustion by **0.0646%** under fresh ideal attempts. The [preselection calculation](admissionlaw/prefix.md) covers four arbitrary rows on 103 columns with joint L3 and L4 exhaustion below $2^{-179}$. A [shared setup calculation](admissionlaw/adaptive.md) allows adaptive monomial supports, including full occupation. The [first-success calculation](admissionlaw/selection.md) gives explicit targets for the remaining raw proposal cost. Its value and the general L3 residual remain open. See the [revised weighted assessment](admissionlaw/progress.md). The direct fp32 profile remains 73,231 bytes.

## L3 with repeated rows and nonperiodic columns

The [two new comparisons](sidelaw/README.md) give joint L3 exhaustion bounds of **0.6058%** and **0.6514%** for the listed nonperiodic column patterns. The [second placement](sidelaw/placement.md) leaves 400 columns free and has examples at every rank from one through sixteen. The [input count](sidelaw/counting.md#removing-the-tests-on-the-fixed-exterior) also allows arbitrary values outside 134,522 selected coefficients in a sixteen-row template. At most a fraction $2^{-713}$ of the assignments to those coefficients must be excluded to obtain the first bound for all queries. That fraction uses counting measure. The general witness law, selection and L4 remain open. The direct fp32 proof stays at 73,231 bytes.

## L3 for repeated rows with arbitrary dependencies

The [eleven-shift argument](eleven/README.md) bounds the probability of reaching L3 and exhausting all 4,096 proposals by **0.9577%** when the admitted digit matrix has row period sixteen and a column period between one and ten, with every row active. This includes rank one with sixteen distinct multiples. The [compression proof](eleven/compression.md) also works with general columns under activity and tail span. The [final four comparisons](eleven/correction.md) need more structure. The shorter-period results include **0.8998%** for constant and alternating active rows with column period five. The ideal setup, 73,231-byte proof and protocol stay fixed. The general witness law, L3 selection and L4 remain open.

## L3 from the positions the prover reads

The [local rank argument](localspan/README.md) gives examples at **every root rank from 1 to 1,024**. The [rank-one construction](localspan/examples.md#one-to-four-dimensions) uses a single setup image and its negative. Two different [carry patterns](localspan/signed.md) suffice to handle the dependence. Constant and alternating signs still fail this test. For the stated input conditions the joint probability of reaching L3 and exhausting its 4,096 proposals is at most **0.8998%** with all 57 marks and **0.9567%** with up to two missing. The earlier global rank condition alone with activity and tail span gives **3.6145%**. These bounds use the ideal experiment and the unchanged 73,231-byte schedule. General witnesses, the law after selection and L4 remain open.

## L3 without a separate compression test

The [quotient argument](quotientmix/README.md) removes the additive compression failure term for all fixed inputs satisfying the root activity, tail span and combined rank deficit conditions. On the ideal shared setup the joint probability of reaching L3 and exhausting 4,096 proposals is at most **0.9116%** when all 57 relevant early rows are marked, **0.9691%** with up to two missing and **3.6522%** with only the root conditions. The [examples](quotientmix/README.md#a-family-missed-by-the-earlier-test-on-every-draw) fail every earlier correction threshold on every draw. The 73,231-byte proof stays fixed. The unrestricted root case and transport through L4 are open.

## L3 without independent early pairs

The [one-sided moment calculation](pairedlaw/README.md) removes all 35 early pair tests. A nonzero root column with all six digits in an early row suffices to mark it. With the half projection, the joint L3 bound is **0.9116%** with all 57 relevant rows marked and **0.9691%** with any two unmarked, subject to the stated compression charge. The [examples](pairedlaw/witness.md) meet that charge and force equal nonzero pairs in every layout. The [block 15 correction](pairedlaw/kernel.md#correction-to-the-earlier-split) preserves the earlier numerical ceilings. The schedule remains at 73,231 bytes. The general compression charge, unrestricted inputs and L4 remain open.

## L3 with two late products

The [compression argument](lateonly/README.md) can use the last two products alone when the first five opening rows are cheap to preserve. A second route uses an entire early band. Both avoid the old requirement of 16 specified independent rows. The [panel examples](lateonly/panels.md) have old ranks at most 13 on every passing proposal. Their joint L3 exhaustion bound ranges from **0.6149% to 0.7329%** for any fixed ordinary query at 73,231 bytes. The all-input result and L4 remain open.

## L3 with repeated early responses

The [new rank calculation](earlyspan/README.md) uses 16 early rows for the compression estimate and tests smaller groups for the moments. It covers dense examples in which every root image is determined by the others. The upper bounds on reaching L3 and exhausting the 4,096 attempts range from **0.6149% to 0.7233%**, depending on the stated input tests. The [440 generated examples](earlyspan/family.md) have bounds of **0.6845%** or better using the actual image indices read by each correction. They span early ranks 24 through 60 in steps of three and root ranks 1,003 through 1,024. The schedule stays at 73,231 bytes. Unrestricted inputs and L4 remain open.

## L3 when repeated rows move

The [local projection argument](freerows/README.md) covers any placement of up to 21 repeated rows with independent representatives and the stated activity, span, rank and slot conditions. It bounds reaching L3 and exhausting all 4,096 coefficient attempts by **0.9881%**. The bound is **0.9410%** with scalar repair or with the stronger local rank test. One rank-1,003 example has 1,024 distinct rows and 639 participating in linear dependencies. The calculation retains the 73,231-byte schedule. Arbitrary inputs and the L4 transfer remain open.

## L3 when early products vanish

The [zero-row calculation](zerorows/README.md) bounds the joint event of reaching L3 and exhausting all 4,096 coefficient attempts by **0.8966%** on the previously uncovered identity example. The estimate is **0.9410%** on a larger family of ranks 1,003 through 1,024. It uses [low digits from L1](zerorows/mixing.md) and repairs only the columns affected by each variation. A [sufficient test](zerorows/ranks.md#a-broader-sufficient-test) allows arbitrary dependencies among 22 exterior rows under the stated rank, activity and placement hypotheses. Proof length stays at 73,231 bytes. The all-root statement and L4 remain open.

## More inputs with a bound at L3

The [five-mask test](maskrank/fixed.md) applies to a fixed table with all 1,024 entries distinct in each column. For that example the probability of reaching L3 and exhausting its coefficient attempts is at most **0.6058%**. A [separate counting argument](maskrank/counting.md) gives **0.6149%** outside at most a $2^{-486}$ fraction of completions when a specified 268,058 entries vary and every other entry is fixed arbitrarily. A [full-rank example](maskrank/README.md#a-full-rank-input-missed-by-the-test) misses the early test for every mask. The worst case and L4 remain open at 73,231 bytes.

## L3 with dependent setup images

The [rank argument](partialrank/README.md) allows 42 missing directions across the two field factors, in arbitrary positions, under the stated activity, tail and mask hypotheses. The joint bound on reaching L3 and exhausting its coefficient search is **0.6058%** with scalar repair, **0.6149%** with the weaker CRT repair, and **0.6845%** in the three-product case. A [rank-1,003 example](partialrank/README.md#two-related-examples) has 1,024 distinct rows and no individual image free given the rest. For inputs meeting only the common hypotheses, one [early mask event](partialrank/rows.md#what-is-needed-of-the-early-rows) remains to be bounded. The proof size stays at 73,231 bytes. Arbitrary roots and L4 remain open.

## L3 on nonperiodic roots at the original proof size

The [nonperiodic calculation](freeimage/README.md) bounds the probability of reaching L3 and exhausting its coefficient attempts by **0.6748%** on the specified inputs. Examples cover ranks 181 through 1,024 under the stated structure and placement hypotheses. The [local projection](freeimage/copies.md) covers an input where every setup image is repeated. The proof stays at 73,231 bytes. The full distribution argument remains outside Lean, and arbitrary roots and L4 remain open.

## L3 exhaustion below 1% on the covered families

The [new calculation](shiftprice/README.md) bounds the joint event of reaching L3 and exhausting the coefficient attempts by **0.9235%** across the stated periodic family, including the rank and four active-row conditions. The bound is **0.6925%** or less when two columns differ and **0.6720%** for the two earlier examples under their respective hypotheses. The [argument](shiftprice/joint.md) keeps the original 73,231-byte schedule. Arbitrary roots, L4 and end-to-end completeness remain open.

## Bounding L3 exhaustion without assuming a trace cutoff

The [previous argument and weighted assessment](pairenergy/README.md) give an upper bound of 3.8279% on reaching L3 and exhausting the coefficient attempts for the earlier narrow classes. The [periodic argument](pairenergy/periodic.md) removes the active-column restriction under the existing rank and anchor conditions, with a bound of 4.1659% for unequal columns and 5.8427% in general. The [tighter estimate](pairenergy/prices.md) on the narrow classes gives 0.9320% plus the probability of reaching L2 with a large score on the L1 response and opening digits alone. That probability, arbitrary inputs and L4 remain open. The proof stays at 73,231 bytes.

## Averaging the middle digit over honest histories

The [new estimate and weighted assessment](rotloss/README.md) remove the signed minimum on the stated periodic, repeated-band and two-type inputs. The [L3 bound](rotloss/prices.md) is 0.9499% plus the probability of reaching L2 above the previous trace ceiling. A [conditional rule](rotloss/prices.md#when-the-early-rank-is-low) keeps a joint rank and signed-test exception for the wider periodic family. The [proof](rotloss/average.md) accounts for repeated setup values. The trace probability, arbitrary inputs and L4 remain open. The direct proof stays at 73,231 bytes.

## Two rotation tests before the L2 search

The [rotation bounds and weighted assessment](shortspan/README.md) reduce the remaining L3 event on the 300-image classes to one trace ceiling and one signed pair floor. The [opening estimate](shortspan/openings.md) uses four coordinates at a time. The [frequency estimate](shortspan/modes.md) counts repeated input digits. The [L3 bound](shortspan/cost.md) is 0.8815% plus the unknown probability of reaching L2 with either test failing. The rank-56 example needs four additional image prices. Seven fixed reconstructions pass both rotation tests. The extension to all honest inputs and L4 remains open at 73,231 bytes.

## Low and carried middle digits on the same proposal

The [joint moment estimate and weighted assessment](characters/README.md) remove the low-digit estimates from the remaining test on several classes, including a [dense rank-56 input](characters/rows.md#a-dense-rank-56-family-member). The [mixed moment exception](characters/law.md) costs less than 0.42 parts per million over all columns. The [per-column method](characters/cost.md#combining-both-bounds-for-an-arbitrary-fixed-root) keeps the earlier general allowance and uses new estimates where a local rank test succeeds. All seven example prefixes pass the remaining limits. The probability of exceeding those limits and the L4 extension remain open. The proof stays at 73,231 bytes.

## L3 at full cell energy and the parity distribution

The [full energy result and weighted assessment](slices/README.md) remove the retained cutoff for all fixed inputs. The [general bound](slices/cost.md) leaves one unknown earlier probability plus 0.5112% at a budget of 400 billion. Under the spanning conditions the test can omit all T2 values by paying the maximum for the remaining four. The [parity bound](slices/collisions.md) controls one low-digit fourth moment over earlier honest draws for three classes. The full excess distribution and L4 remain open at 73,231 bytes.

## A prefix test without actual images on repeated inputs

The [binary product argument and weighted assessment](unseen/README.md) give all 300 local image comparisons on three restricted classes, including the two examples where an earlier rank test fails identically. The [sixth-moment calculation](unseen/cost.md) also improves the bound for every fixed admitted input with the previous fallback, from 0.9546% to 0.9446% plus the same unknown prefix probability. The distribution of that excess and the L4 extension remain open.

## The L3 test before L2 nonce selection

The [new results and weighted assessment](score/README.md) move the remaining test to a prefix before the L2 search, with a [separate charge for exceptional columns](score/exceptions.md). The [general result](score/argument.md) bounds joint L3 exhaustion by 0.9546% plus the probability of missing both prefix tests. That probability is open. The largest conditional upper bound on six reconstructed examples fell from 0.8925% to 0.7574%. The direct proof stays at 73,231 bytes.

## Response blocks and the last six images

The [response results and weighted assessment](response/README.md) lower the known additive allowance in the general L3 bound from 61 to 31 per million with the same 21 unknown losses. The [response proof](response/response.md) covers 40 images in blocks 6 through 9. The [last-block argument](response/boundary.md) adds six and gives a separate test for the remaining four. Under the [spanning and activity conditions](response/prices.md#the-spanning-class), 296 images are covered and the L3 bound leaves one score event plus two per million. The universal count remains 126. The original 73,231-byte proof and its protocol are unchanged.

## Two weights at full opening cost

The [new results and weighted assessment](puncture/README.md) allow any fixed ordinary query independent of the setup and proposals. The [root tests](puncture/argument.md) use a pair of distinct nonzero weights or two independent helper images. The [five-class case](puncture/five.md) uses signs and doubling together. Joint uniformity on 48 coefficients per row gives both the [ten-image energy estimate](puncture/energy.md) and a [block 15 contribution below 43 per million](puncture/loss.md) in the general L3 rejection bound on these roots. Twenty block terms and a joint energy event remain. The count stays at 126 universally and 136 under the tests, at 73,231 bytes.

## Bounding the remaining compression combinations

The [result and weighted assessment](quotient/README.md) extend the 136-image bound to additional roots with a single late direction. The [carry counts](quotient/words.md) bound the rank loss on one shared image. The [dimension calculation](quotient/argument.md) counts the combinations left after the available changes, including simultaneous changes in the opening. [Three signed weights](quotient/triples.md) suffice under the address and opening conditions. [Local band equalities](quotient/local.md) give additional rank-three cases. The universal count stays at 126 and the proof at 73,231 bytes.

## Shared images and changing compression relations

The [new results and weighted assessment](coupled/README.md) extend the block 15 replacement to [linear relations and varying duplicate pairs](coupled/pairs.md) and [a single reused image with spanning coefficient vectors](coupled/shared.md). Four dense reconstructions pass. A [shifted pair](coupled/pairs.md#a-random-offset-with-two-possible-carries) also shows why freezing an arbitrary offset can invalidate a concentration bound. The tests reach 136 T2 images on additional roots. The universal count stays at 126 and the proof stays at 73,231 bytes.

## Fewer observations of the shared setup

The [result and weighted assessment](residual/README.md) give two new sufficient conditions for the 136-image bound. An [aligned two-row test](residual/aligned.md) treats dense roots with distinct columns, including a polynomial family. [Late setup variations](residual/late.md) address an example where fixing all the root images makes joint uniformity of the ten outputs impossible. The replacement also permits [identical compression bands](residual/late.md#dependent-rows-and-identical-bands). [Linear relations](residual/relations.md) cover the twelve-pattern example below. The universal count remains 126 at the original 73,231 bytes.

## Opposite signs and identical later rows

The [new tests and weighted assessment](strips/README.md) cover the two previous controls at the original proof size. [Using opposite signs](strips/sign.md) bounds the number of field coordinates that survive after removing the openings. [Combining positions across rows](strips/within.md) covers inputs with identical later rows, including an example with eleven independent earlier matrix patterns. The [group search](strips/groups.log) also identifies a twelve-dimensional example it cannot cover. The universal count remains 126 images.

## When the later root images are dependent

The [block 15 result and weighted assessment](defect/README.md) show how one independent later image can suffice for ten additional T2 outputs. The [carry calculation](defect/elimination.md#getting-another-direction-from-carries) handles doubling and unequal signed ratios with arbitrary fixed openings. The [output tests](defect/head.md) include a separate estimate for the first strip. The universal count is still 126 images. The new tests reach 136 for additional roots at the same proof size.

## Six occupied positions in the same response

The [new estimates and weighted assessment](planes/README.md) cover additional roots with all six digit slots occupied. [Projecting to the relevant earlier images](planes/projection.md) lets us use a [one- or two-digit count](planes/counting.md). [Matched rows](planes/paired.md) or [independent later images](planes/later.md) give separate arguments at full local rank. The unrestricted guarantee is still 126 images. The new cases give 136 and leave the previous L3 allowances unchanged.

## Unequal setup reads and dense columns

The [new result](coincident/README.md) handles the unequal entries in rows 14 and 142 and extends the block 15 estimates to two-row and dense input classes. For any column with 715 contributing root polynomials the [probability of using only the lowest digit](coincident/activation.md) on a passing L0 draw is at most $2^{-21}$. The [block application](coincident/readouts.md) also needs setup address conditions. The [weighted assessment](coincident/README.md#weighted-assessment) records the remaining obstacles.

## The opening and image boundary in block 15

The [block 15 comparison](fifteen/README.md) covers ten more T2 images under [rank](fifteen/argument.md) or [support](fifteen/sparse.md) conditions. It includes the three repeated-input families and four single-row support classes for every row placement. Where the new conditions hold the special partitions have five remaining block losses. The earlier 126-image guarantee remains uniform over honest roots in the ideal experiment. See the [weighted assessment](fifteen/README.md#weighted-assessment).

## Overlapping image columns and the remaining expectations

The [new L3 bound](overlap/README.md) raises the residual cutoff for the 126 designated images to 3,000,000,000 with an additive error below 0.0000008 in the pinned ideal experiment. A [second reduction](overlap/marginals.md) separates the 174 remaining images into 21 bounded losses. For rank-one roots and roots with a spanning tail the open image tests reduce to six blocks, with nine actual images kept in the response test in the one-band case. The frequency of the residual events and the later folds remain open. The [weighted assessment](overlap/README.md#weighted-assessment) is 63/100. The proof still has 73,231 bytes.

## Response blocks with repeated setup

The [response argument](foldlaw/README.md) reaches 126 of the 300 T2 images for each fixed honest root and query. The [repeated-draw bound](foldlaw/argument.md#repeated-draws-bound-one-proposal) uses extra masks only in a counting proof. The joint probability of reaching L3 with more than 5,531,000 energy on the 126 selected images is below $2^{-90}$ in the ideal experiment. The [weighted assessment](foldlaw/README.md#weighted-assessment) is 62/100. The 73,231-byte proof and the earlier 108-image guarantee are unchanged.

## Image energy for every fixed honest root

A [rank and counting argument](frequency/argument.md) raises the universal minimum from 90 to 108 T2 images. For each root and query fixed independently of ideal setup, the probability of reaching L3 with combined energy above 4,899,000 on those images is below $2^{-192}$. The [image price tests](frequency/README.md) give a separate bound for both earlier cost plans. The other 192 images, the remaining response costs and the L4 distribution still need bounds. The [weighted assessment](frequency/progress.md) is 60/100 for the same 73,231-byte profile.

## All 300 T2 images on three dense inputs

The [group calculation](families/README.md) averages over all 300 T2 images on three saved dense observations. The [setup directions](families/setup.md) give 289 independent representatives and eleven linked images. The [eighth-moment bound](families/argument.md) allows arbitrary dependence between the 64 groups, with an additive allowance for errors in the individual group laws. The largest conditional upper bound for reaching L3 and exhausting its coefficient attempts is 0.9047%. The distribution of earlier histories for arbitrary roots, L4 and other stops remain open. The 73,231-byte schedule is unchanged.

## How much shared setup must remain random

The [conditional variance calculation](variance/README.md) averages over 111 to 215 of the 300 T2 images in each of 13 saved observations. The largest conditional upper bound for reaching L3 and exhausting its coefficient attempts is 0.9106%. The [two-direction argument](variance/projection.md) preserves the required pair laws with at most two hidden ring elements per active setup row. The [remaining bounds](variance/argument.md#what-remains-over-earlier-prefixes) concern the variation of earlier honest histories for an arbitrary fixed root. The schedule stays at 73,231 bytes.

## Middle-digit moments and the earlier average

The [harmonic calculation](harmonics/README.md) lowers the largest conditional upper bound for reaching L3 and exhausting its coefficient attempts from 2.6439% to 0.8925% on the same 13 earlier inputs. The [two-column criterion](harmonics/pairs.md) gives explicit sufficient mean and variance bounds for a 1% L3 estimate. Those moments over honest earlier histories remain open. A [separate polynomial bound](harmonics/averaging.md) reduces averaging over earlier histories to products of at most six column costs while keeping repeated indices and shared setup. Its largest value on the same inputs is 0.9747%. The honest earlier moments, later folds and other stops still need bounds. The proof size remains 73,231 bytes.

## Fourth moments at the existing proof size

The [fourth-moment calculation](powers/README.md) lowers the largest conditional upper bound for reaching L3 and exhausting its coefficient attempts from 9.7111% to 2.6439% on the same 13 saved inputs. All 13 bounds improve. The [new argument](powers/argument.md) integrates the full L2 sampler and shared opening point while keeping repeated setup entries fixed. The remaining expectation over honest earlier prefixes and the later folds are open. The schedule remains at 73,231 bytes.

## L3 coefficient exhaustion before the L2 nonce search

The [conditional calculation](residue/README.md) integrates the entire support distribution, common signs, first-passing selection and the single shared partial-opening point. It leaves a function of the L2 input and its actual inner images under the reused setup. For the 13 archived prefixes the [upper bounds](residue/results.tsv) range from 0.8988% to 9.7111%. They cover reaching L3 and exhausting its coefficient attempts jointly. The average over earlier honest prefixes for an arbitrary fixed root and the later folds remain open. The original schedule stays at 73,231 bytes.

## High response digits entering L3

The [paired sign calculation](upper/README.md) removes the 1,024 observed high-digit cells from the L3 score by charging their energy in pairs. Using the neighboring middle digits keeps the mixed score under its cutoff on [all 13 saved histories](upper/results.tsv). The [remaining probability](upper/argument.md#what-remains-of-the-l3-test) depends on responses modulo 256 and the earlier source and setup. The added allowance is below $2.629\cdot10^{-9}$ for the entire selected L2 response. The probability of both large scores and the later L4 distribution remain open.

## Earlier observations and partial openings

The [window argument](shifts/README.md) determines 104 of the 240 partial-opening charges without reading setup. It extends the low-digit estimate to all positions on every root with at least 929 nonzero blocks and on some roots with just eight. The [rank bound](shifts/argument.md#counting-eligible-t2-rows-by-local-rank) offers at least 231 of 300 T2 images for arbitrary rank-one placements. [Thirteen histories](shifts/results.tsv) include a repeated-column example and a single reused entry. The probability of large residual scores and the L4 law are open.

## Reused setup entries and L3

The [local rank calculation](retained/README.md) prices 90 of 300 T2 images for every admitted root and as many as 240 when the relevant rows retain enough randomness. Allowing a choice of whole blocks after seeing their energies raises the sufficient cutoff for the earlier score from 980 million to 1.08 billion at the same additive allowance below $2^{-20}$. The [two tests](retained/choices.tsv) pass on all eleven recorded histories. We still need the probability of failing both tests for an arbitrary fixed root and the distribution passed to L4 after selection.

## Current weighted assessment

The [last estimate](excess/progress.md), made before the local rank calculation, was 49 of 100 weighted points for the averaged completeness target at this size. The [separate image and response budgets](excess/separation.md) give two sufficient tail bounds to prove without requiring the two groups to be independent. The proof still needs both probabilities for arbitrary roots and the distribution after selection at L3.

## Partial openings at a shared point

The [partial-opening calculation](excess/README.md) uses the one existing tensor endpoint to control all 240 L2 partial-opening cells, including on rank-deficient inputs. The new test prices these cells from the earlier input alone. For any fixed root and query in the ideal model, the probability of reaching L3 and exhausting its coefficient attempts is at most the probability of reaching a weighted column score above 980 million plus $2^{-20}$. All eleven saved histories pass. The frequency of large scores across honest histories remains open.

## Column energy and L3 rejection

The [column calculation](columns/README.md) puts the rejection probability below 0.360800 at a common column energy limit of 46,000. At 51,500 the probability of exhausting 4,096 fresh attempts is below $2^{-50}$. Across honest histories it removes the supported low digits and 90 T2 images together. For every fixed root, the joint probability of reaching and exhausting L3 is at most the chance of reaching it with squared excess above one billion plus $2^{-21}$. All eleven replays are below a tenth of this cutoff. The distribution of the excess remains open.

## Joint concentration after the carry

The [two-plane analysis](digits/README.md) bounds the low and middle energies and their overlap in one event. In the parity case the limits are 25, 35 and 1,024, with joint failure below $2^{-20}$ including selection and reaching L3. A [root-only criterion](digits/argument.md#root-only-guarantees) covers varying entries in a common source plane. Weaker estimates allow identical setup images or restrict the sum to supported positions. The full L3 rejection score and the uncovered part of arbitrary roots remain open.

## Mixed response digits

The [mixed-digit analysis](mixed/README.md) bounds repeated patterns for every fixed input and controls a whole plane when the root supplies two active rows per class. It also bounds the expected square of the middle digit with its actual carry. The [new residual score](mixed/argument.md#return-to-rejection) removes the supported low cells and keeps the matrix images. All eleven replays pass. The next calculation gives joint tails under explicit coverage tests. A general bound on the residual probability remains open.

## How often the L3 bound is exceeded

The [residual calculation](exterior/README.md) removes 90 matrix images from the rejection test for every fixed root, or 240 with a tail rank check. It also removes all L2 binary compression outputs. With the 90-image test the joint probability of reaching L3 and exhausting the coefficient search is bounded by the probability of reaching a residual score above 0.740 plus $2^{-167}$ in the stated ideal model. The first probability is still unknown. A [separate estimate](exterior/argument.md#nearly-constant-raw-responses) controls nearly constant raw response positions under the actual selection rule.

## Rejection with the original proof size

The [L3 bound](reference/README.md) applies to the real and reference compression pairs. An energy test works for arbitrary root support even when rows have deficient rank. Preserving earlier products by changing pairs of setup slots supplies six free matrix rows for a family with full support. On [three observed classes](reference/long.tsv), the projected ranks allow 180 independent images and the probability of exhausting 4,096 L3 attempts is at most $2^{-447}$. The outstanding term is the mass of uncovered histories for each honest root, together with the remaining later-level assumptions.

**Correction.** The root response uses six base-8 digits. Use [these corrected records](reference/recheck.tsv) for the seven earlier aligned and mixed-sign cases. The prior physical tables based on base-128 responses and the earlier count of up to 31 images are superseded. Reproducing a historical hash does not validate the schedule. The old inputs remain frozen.

## From setup to selected energy in six blocks

The [six-block argument](pivots/README.md) covers arbitrary coefficients in six specified positions in each of six blocks. It bounds the joint probability of losing a set of 6–26 uniform second-fold images in the ideal experiment. The [compression argument](pivots/selection.md) uses some of those images to compare the actual B2 pair with an independent pair through nonce selection. In the largest case the error is below $2^{-32}$ for the probability of no hit in the first 32 attempts. This is a comparison error. The new calculation bounds the reference probability on qualified classes. Its average for arbitrary honest roots remains open. [Verification](pivots/replay.log) covers 26 Lean theorems, exact probability comparisons and physical examples. The schedule-specific argument remains partly outside Lean.

## Reach-weighted costs and a signed witness

The [new proof](reach/README.md) bounds the actual retry probability using a square and the conditional second moment of the last opening. It gives **99.9905% conditional success** for live rank and both nonce searches under either of two stated moment bounds. The six earlier cases and [one paired mixed-sign witness](reference/recheck.tsv) pass the numerical checks. The paired witness holds the original setup and support fixed and changes 28 signs. The [progress assessment](reach/progress.md) separates this gain from what remains open. For each honest request, [equation (154)](refs/akita.txt#L4526) needs the probability of reaching each class and exhausting its attempts. The mass of omitted histories is unknown.

## Historical calculations

All physical numbers below that depend on the old root response require rechecking before use. See the correction above.

### Shared nonce and energy after selection

[The integrated proof and six-case check](integrated/README.md) improve the previous conditional bound to **99.9893%** on qualifying observation classes at the same 73,231 bytes. The [Lean theorem](integrated/Integrated.lean#L85) carries the cost of the first successful nonce into the L4 energy estimate and permits arbitrary dependence between the rejection events for individual positions. The sixth setup exceeded 96 of the fixed column limits and the original variance limit. Its own exponential-moment calculation passed, and a [joint test of the mean and variance](integrated/Admission.lean#L75) proves enough margin. All six cases share one aligned root. Coverage for arbitrary honest roots and prefixes remains open.

## Aligned digits with a missing row

The [aligned calculation](aligned/argument.md) handles the other deliberately failed sparse example. The row that must be zero contributes zero energy. By preserving the earlier products while varying the remaining setup, 164 independent images cover 496 of 512 response positions. The other 16 can be charged their maximum. Under the [specific observation, rank, moment and sampler conditions](aligned/projection.md) the common lower bound for live rank and both nonce searches is 99.9878%. The five records include the original calculation and four new setups on the same root. The [replay](aligned/review.md) and [survey of five Lean repositories](aligned/fragments/README.md) include new checks for finite retries and conditional exponential moments. This is a conditional two-fold result at 73,231 bytes. The original all-prefix question remains open.

## Fully occupied high row

The [consecutive-block calculation](consecutive/argument.md) recovers the 25 high images lost by freezing the B0 reads of blocks 29–34. It preserves all 511 earlier product coefficients. The [Lean count](consecutive/Projection.lean) handles matrices depending on that observed product. All eight fully covered B0 windows and one fresh draw per window passed the conditional tests. On the [specified observation classes](consecutive/projection.md), full image rank and both nonce searches have joint probability at least 99.9037% under the earlier ideal assumptions. The aligned example is treated separately above. Unconditional completeness remains open. The 73,231-byte proof profile is unchanged. [Replay and scope](consecutive/review.md).

## Moving the sparse root

The [placement result](moving/argument.md) allows six varying block labels, 56 signed digit locations and collisions across blocks. For the specified random placement and ideal point law, the mass of reaching $S_2$ with any of four designated rows missing is below 0.1118%. On early observation classes passing the [separate rank and energy conditions](moving/energy.md), full image rank and both L3 and L4 nonce searches succeed jointly with probability at least 99.8511%. The first estimate gives no bound on the frequency of all the other conditions. Four of eight initial draws passed, all eight passed after refining the certificate on those same inputs, and all four further draws passed the frozen method. Two deliberate placements failed this earlier certificate. Both now have separate analyses above. The [verification record](moving/review.md) includes the original failures and 14 Lean lemmas. The 73,231-byte schedule is unchanged.

## Nonzero early opening selectors

The [new calculation](selectors/argument.md) uses fresh nonzero ordinary and tensor points on the 56-entry root. The [four-row estimate](selectors/openings.md#four-extra-active-s2-rows) bounds the joint probability of reaching S2 and missing any of the four newly active rows by less than $2^{-121}$ when the root point and relevant outgoing point are independent uniform draws. The [two-fold calculation](selectors/energy.md) gives at least 99.8727% joint L3 and L4 nonce success with full image rank on histories meeting its sufficient conditions. All eight additional [rank checks](selectors/samples/trials.jsonl) passed. The full test's frequency and the arbitrary-root case remain open. The 73,231-byte catalog size is unchanged. [Replay and limitations](selectors/review.md).

## Live compression under an unedited setup

The [live compression argument](denseb/argument.md) removes the deliberately cleared T1 coefficients and zero B1 products. The [corrections](denseb/rank.md) preserve the full early products on a shared setup, including their high halves. All eight additional setup and challenge draws passed the rank test for the fixed 56-entry root with zero opening selectors. On the resulting observation classes the [conditional bounds](denseb/energy.md) for full image rank, the selected raw score at most 1.3 billion and L3 and L4 nonce success together are at least 99.5183%. That score threshold is analytical. The 73,231-byte profile is unchanged. [Checks and limitations](denseb/review.md) distinguish the eight trials from the probability bounds. The later calculation above removes the zero-selector restriction on a class of histories.

## Image rank and raw energy under the same setup

[Two conditional families](law/argument.md) now have a [simultaneous calculation](law/rank.md) for all 96 L3 images after both compression outputs. One family has a repeated S2 row. On each, full rank and a selected raw score at most 1,122,345,803 have joint probability above 99.5%. The [separate two-fold budget](law/next.md) gives a lower bound above 99.3% for L3 and L4 nonce success together under the stated ideal sampler and covariance assumptions. The early choices are deliberately constrained. No typical-setup frequency or arbitrary-root guarantee follows. [Verification](law/review.md) covers the two setup lifts, a second implementation of the prefix, the sampling controls, ten finite Lean lemmas and the remaining limitations.

## Joint L4 exhaustion without an L4 correlation test

[The new calculation](fullrank/argument.md) uses a [retry bound](fullrank/retries.md) valid at any legal L4 input on this profile under the stated filtered sampler and covariance assumptions. At raw energy through 1.1 billion, the 56-entry family has a joint L4 exhaustion bound below $2^{-174}$ when the common image map has full rank, or below $2^{-170}$ with at most 21 units of omitted weight. These are bounds on paths that meet the new test. The probability of failing it and the arbitrary-root question remain open. [The verification record](fullrank/review.md) covers 285 cumulative tests, 12 new Lean lemmas and a separate [bias criterion](fullrank/directions.md) tested only on synthetic tables. The direct profile stays at 73,231 bytes.

## Raw energy and nonce rejection

The [selection and shared-endpoint analysis](coupling/argument.md) gives an exact rejection correction on a reached 14-entry prefix and a sign-pair identity that isolates simultaneous failure on the larger example. On the 56-entry family all twelve partial openings now enter the estimate with the earlier ten image rows. A second calculation charges a measured rank deficit for the six response-fed rows. At full rank with the L4 correlation test it gives 170 bits through raw energy 405,306,370 and 80 bits at 996 million. The general high-energy and rank questions remain open. The [reproduction record](coupling/review.md) covers 271 cumulative tests and 14 new supporting Lean results. The proof profile stays at 73,231 bytes.

## Raw energy and the joint cost of both digit planes

The [joint response estimate](rawjoint/argument.md) covers a combined 11,850,000 through raw energy 964,638,599 for the 56-entry family, with joint exceptional mass below $2^{-175}$. The [ten-row bound](rawjoint/joint.md) now includes both planes at $21960000+.000989 W$. The [earlier folds](rawjoint/raw.md) give more than 60.66% mass for the six-block example reaching L3 on first draws with the sign-averaged raw energy above 996 million for every support. The split between rejection and high selected energy remains open there. On a separate [reached prefix](rawjoint/selected.md) direct counting bounds the selected probability of exceeding 996 million between $2^{-72}$ and $2^{-35}$. The proof profile stays at 73,231 bytes. Rows 1 and 2, larger raw energies, general inputs and later folds remain open. [Reproduction](rawjoint/review.md).

## The 850,000 high-plane target

The [rounding estimate](high/argument.md) gives a high-plane ceiling of 849,905 on the 56-entry family when the selected raw weighted energy is at most 752,500,000, with joint exceptional mass below $2^{-182}$ in the ideal model. The [reverse implication](high/rounding.md#5-reverse-implication) gives the same bound for raw energy at least 996,000,000 and high energy at most 850,000. The mass of these ranges is unknown. A [separate honest prefix](high/controls.md) exceeds 850,000 with probability above $2^{-74}$ given that history, yet its two planes together fit easily. A broader class of overlapping rows has total L4 energy at most 24,120,960 outside a setup exception. The proof length stays at 73,231 bytes. [Verification and limits](high/review.md).

## Ten rows including the opening commitment

The [row 4 argument](row4/argument.md) now covers the whole low plane, 80 images and ten partials for the same fixed sparse family at 73,231 bytes. The ideal joint mass of L3 selection and exceeding 21,940,000 is below $2^{-175}$ under the stated hypotheses. The [rank proof](row4/rank.md) retains the opening commitment on the shared tape. The [concentration calculation](row4/concentration.md) also lowers the nine-row cutoff by 230,000 and the eight-row cutoff by 60,000. At the earlier high-plane allowance the ten-row estimate leaves 1,660,848 for rows 1 and 2, a deficit of 413,616 against the reference mean. The general honest-witness and full-budget questions remain open. [Reproduction and verification limits](row4/review.md).

## Nine rows including earlier compression bits

The [nine-row result](midrows/argument.md) adds S3 row 3 at the same 73,231 bytes. It bounds the joint ideal probability of selecting and exceeding 21,010,000 for the entire low response, 72 images and nine partials by $2^{-174}$ on the same restricted input family. The [shared setup argument](midrows/rank.md) treats four sliced products. The [carry estimate](midrows/carries.md) helps lower the eight-row cutoff to 19,750,000. The eight-row route leaves a smaller deficit at the reference high plane. Rows 1, 2 and 4, the joint energy target, arbitrary inputs and later folds remain open. [Checks and limits](midrows/review.md).

## Eight rows with a correction to the six-row calculation

The [eight-row proof](zrows/argument.md) covers rows 0 and 5 alongside 6–11 on the same restricted family. The ideal joint mass of selecting an L3 response and exceeding 19,830,000 for its low plane, 64 images and eight partials is below $2^{-174}$. The proof allows [dependence across digit planes and lane pairs](zrows/partials.md). A [correction to the row-8 seed estimate](zrows/energy.md) preserves the earlier six-row bit counts. The larger coverage leaves a tighter budget for the four other rows. Their joint estimate, general witnesses and the full completeness theorem remain open. [Checks](zrows/review.md) and [replay](zrows/replay.log).

## Six rows including two from the earlier response

The [six-row argument](seven/argument.md) covers rows 6–11 under [two placement tests](seven/setup.md) within the sparse family. It gives joint mass below $2^{-174}$ for selecting an L3 response with low-plane energy plus 48 images and six partials above 17,480,000. The two new ingredients are recovery of challenges from low response digits and compensation for overlapping slice observations. The [remaining six rows](seven/energy.md) are the three digit planes of a single earlier response. Their joint bound and coverage of arbitrary roots remain open. [Checks](seven/review.md) and [replay](seven/replay.log).

## Four rows and the compression suffix

The [four-row argument](nine/argument.md) adds row 11. It treats the second F encoding as a function of the first image. The joint event of L3 selection and excess above 15,260,000 for the low response, 32 images and four partials has ideal mass below $2^{-172}$ on the earlier sparse family. A [weaker sufficient input](nine/condition.md) only uses 240 of 256 fresh scalar coordinates in the specified placement. The [other eight rows](nine/eight.md), the exceptional histories for general honest roots and subsequent folds remain open. [Checks](nine/review.md) and [full replay](nine/replay.log).

## Three-row result at the original proof size

On the earlier honest family, the [joint estimate](trio/argument.md) for the selected low response plus 24 images and three partial openings exceeds 14,200,000 with ideal joint mass below $2^{-175}$. A [reference lower bound](trio/residual.md) rules out paying the remaining rows from a separate cutoff by simple uniform comparison. The same note gives a sufficient weighted moment condition for those rows. That condition and coverage of arbitrary honest roots remain open. [Checks](trio/review.md) and [full replay](trio/replay.log).

## Images and partial openings at L4

The [new analysis](images/argument.md) gives deterministic sparse bounds, a [smaller setup disclosure for row 9](images/rank.md), a [mean estimate and a mixing lemma for the shared endpoint](images/partial.md), and a conditional joint energy estimate covering the padded last row. On the stated classes the L4 exhaustion contribution is below $2^{-172}$. The distribution and probability of uncovered histories for general fixed roots remain open. [Checks and limitations](images/review.md) and [full replay](images/replay.log).

## Single-row energy and L4 retries

The [signed-shift argument](single/argument.md) reduces the single-row L3 low-plane threshold to 11,000,000 at ideal joint mass below $2^{-207}$. It also covers a different fresh row at each position. The [L4 calculation](single/admission.md) handles energies up to 24,950,000 under an explicit correlation test. On paths with the stated input law and residual conditions the L4 exhaustion contribution is below $2^{-173}$. The mass of uncovered paths for arbitrary roots remains open. See [proof limits](single/review.md), [bounds](single/bounds.json), [controls](single/fixtures.json) and the [full replay](single/replay.log).

## Row 9 after setup reuse and compression

[Images 162 through 225](placement/argument.md) fill all 512 positions. For the specified sparse roots, including rank-one inputs, the [new rank argument](placement/rank.md) and the two compression windows justify one independent reference input per position with all other rows handled as offsets. The joint event of selecting an L3 response with low-plane energy above 16,000,000 has ideal probability below $2^{-182}$ under the stated model. This leaves arbitrary roots and the complete L4 energy budget open. See [verification](placement/review.md), [counts](placement/bounds.json) and [replay](placement/replay.log).

## Reducing the randomness required by the L3 and L4 proofs

The [new support test](rank/support.md) needs no independent witness digits. It covers L3 and L4 together for any fixed legal input with at most four nonzero rows spanning at most 102 common positions, with exhaustion probability below $2^{-173}$. The L3 part alone covers up to three nonzero entries at every position even when all twelve rows are active. Both saved histories pass that L3 test. Their twelve active rows prevent using the simple L4 budget.

The [dense calculation](rank/argument.md) reduces the earlier sufficient comparison from three complete rows of fresh digits to two, including arbitrary shifts and even effective masks. It also gives a one-input result under [structured repetition](rank/bands.md) and a separate [one- or two-row argument](rank/small.md). The equivalent image counts are 128 and 64, subject to placement and conditional distribution. No proof yet supplies these laws for all honest roots. See the [verification boundary](rank/review.md), [arithmetic](rank/bounds.json), [support table](rank/support_only.json) and [replay log](rank/replay.log).

## Joint concentration across rows at L3 and L4

The [fixed-source admission bound](joint/admission.md) allows arbitrary dependence among all twelve L3 rows. For example, if the squared energy at each position across the rows is at most 46,000, the conditional L3 exhaustion probability is below $2^{-237}$. The same bound covers some [mixed position energies](joint/admission.json).

The [joint argument](joint/argument.md) replaces the earlier support-distance test by summing over the actual truncated challenge distribution. It allows three independent sources of digits per position under a joint comparison, specified copies and combinations in other rows, and up to three groups of T3 images with arbitrary dependence across groups. Given the remaining rank and energy conditions, the joint probability of selecting an L3 response in that class and exhausting L4 is below $2^{-172}$ even without a separate L3 admission estimate. This keeps the 73,231-byte schedule fixed.

The [earlier transition](joint/rows.md) now gives a local joint law for 70 T2 images in a family of honest inputs. Three full rows would require 192 correctly placed T2 images still free after accounting for the other data. There is no proof of the required comparison for arbitrary roots. [What was checked](joint/review.md), [replay](joint/replay.log), [directed bounds](joint/tails.json), [four Lean lemmas](joint/Joint.lean).

## Carrying randomness across folds

The [local observation argument](carry/argument.md) now bounds the response overflows at L0, L1 and L2 for every valid source in the pinned single-group model. The multiplier for passing from one-draw paths to selected challenge values is at most 1.008048 through L2. For any fixed honest root and opening point independent of setup, the analysis bounds the packed digit energy of all 110 T1 images, including a deterministic allowance for the last row.

The [next calculation](carry/next.md) bounds T2 digit energy on 9 of 30 blocks for every such root, 23 for the root that exposes the entire later setup under full disclosure, and 24 under a local tail rank condition. The applicable energy exceptions have joint mass below $2^{-184}$ in the ideal model. These separate block estimates leave open the joint bound on the selected L3 digits and T3. [Lean lemmas](carry/Local.lean), [arithmetic](carry/bounds.json), [covered blocks](carry/blocks.json), [limitations](carry/review.md) and [replay log](carry/replay.log).

## Shared setup and compression

The [new argument](compression/argument.md) handles reuse of the same setup for the L2 outer commitment, its binary compression and the L3 matrix. A [finite Lean proof](compression/Decouple.lean) allows independent resampling of the outer value in a specific joint distribution under a translation condition. The concrete sufficient conditions are proved on paper and checked numerically where indicated. The dense result still needs earlier rank, a challenge support test and a residual energy bound.

[Two replayed histories](compression/examples.md) pass the translation test directly, including a history with repeated rows. Under the additional rank and zero-opening hypotheses the sparse bound covers up to 37 main entries with both F stages free. For each class described there the joint probability of reaching that class and exhausting L4 is below $2^{-170}$ in the ideal setup model. A particular family of $2^{768}$ low-admission setups with both F images nonzero has mass below $2^{-7167}$ in that model. Its small mass cannot settle the full question.

The main obstruction is earlier exposure. A valid root can make the raw first matrix images reveal every later A2 coefficient. The local observation calculation above avoids that disclosure for individual blocks. [Arithmetic](compression/bounds.json), [reconstructions](compression/trace.json), [replay log](compression/replay.log).

## Response digits after selection

The [selection analysis](selection/selection.md) gives the exact one-candidate law for a chosen L3 scalar, a bound on the change after selecting the first passing nonce, and a test for zero selection bias. The test passes on both [reconstructed histories](selection/reached.json). A separate synthetic input shows that packed coefficient bounds alone permit large low-digit energy. Its reachability is open.

The [new conditional L3 to L4 calculation](selection/transition.md) controls the selected low-digit energy and the next matrix images together. It requires enough fresh setup data, a check on the challenge supports and a residual-energy budget. Its applicability to arbitrary honest witnesses remains open. [Checks and research record](selection/review.md).

## Current result at L4

The [independent Rust replay](independent/README.md) reconstructs the [exceptional history](reachability/prefix.md) from one root and one shared ideal setup tape. The per-attempt chance of admission there is below **1.8318%**, compared with the conditional planner target of 2.5%. No actual XOF seed or serialized transcript was found. The uniform target and the average over histories in Theorem 10.9 are different statements.

The [new joint bound](extension/notes.md) removes the right-inverse hypothesis of the [first sparse result](reachability/sparse.md) and covers 26 nonzero ring entries at any rank. It also covers signed monomials in all 5,904 slots at fixed support and shifts. For general dense inputs a separate test depends on how much setup information remains and how much energy the other digit planes use. For the stated classes the joint probability of reaching one of these histories and exhausting L4 is below $2^{-170}$ under the stated assumptions.

A [second replay](extension/occupied.json) produces two identical nonzero rows and 344 fully occupied polynomials among 350 active positions. It exercises the two new arguments for dependent rows. [Research record](extension/review.md), [arithmetic](extension/results.json), [Lean lemmas](extension/Projection.lean) and [replay output](extension/replay.log).

## Earlier findings

1. [Filtered challenge covariance](proof.md). For a successful uniform draw on the specified fixed-point filtered shell, the excess in a one-sided quadratic-form bound is at most **0.187% at degree 64** and **0.091% at degree 128**, relative to the ideal isotropic second moment. The bounds concern the families (31,11) and (31,0), respectively. In particular, the first result does not apply to an unfiltered (31,10) stage. The key step is comparing the accepted set to an exactly symmetric larger set. [Annulus bound](annulus.md), [primary result](results/bounds.json), [second calculation](results/crosscheck.json), [Lean comparison](Covariance.lean), [verification record](notes/verification.md).
2. [A conditional argument for the recursive witness](witness/analysis.md). Given a fixed physical input, one can bound energy variance using its Gram matrix, control the encoding event, account for first-pass selection, and bound the mean energy of the selected low and high digit planes using rotations and characters. We also bound the point mass of a prescribed low plane by a binary matrix rank. The two non-vacuous numerical examples are synthetic physical arrays at published dimensions. No measured witness was substituted for a theorem about all prefixes.
3. [Why caps and digits alone cannot prove the desired induction](witness/obstruction.md). A constructed L4 response is in the image of a local challenge multiplication and fits the schedule. With auxiliary segments set to zero, its packed digits force every next challenge to exceed the L5 energy cap. The local example is checked exactly. The construction leaves out the earlier honest execution and the algebra that constrains the auxiliary segments. It does not refute Akita. [Exact result](witness/prefix.json), [Lean implications](witness/Transfer.lean), [review notes](notes/recursive-review.md).

## What would settle the question

The open question is the probability of the remaining dense histories, especially large response digit energy after selection and the loss of fresh setup coordinates. The proof needs the same accounting at all retry levels and a bound for the terminal payload. The [older L5 example](witness/obstruction.md) remains a conditional obstruction.

## Reproduction

Run from this directory with Python 3, Rust with rustc, Bash, shasum, diff, Lean 4.36.0 and an existing compatible Mathlib build. Replays read the saved public inputs, compare exact generated records and run the tests and Lean files. There is no network fetch. Set MATHLIB_PACKAGES to the Lake packages directory and LEAN_EXE to the Lean executable to override the local defaults in [lean-check.sh](lean-check.sh).

    shasum -a 256 -c manifest.sha256
    bash historymass/replay.sh
    bash reference/replay.sh
    bash reference/recheck.sh
    bash aligned/replay.sh --quick
    bash replay.sh
    bash witness/replay.sh
    bash reachability/replay.sh
    bash carry/replay.sh

[Covariance replay log](results/replay.log), [witness replay log](witness/results/replay.log) and [reachability replay log](reachability/replay.log) record the completed checks. The Lean files check the finite comparison, geometric cancellation and Gram implication. The analytical proof, the concrete enumerations and the relation to the sampler still require review outside Lean. The two covariance implementations share the mathematical argument. The grid correction and the unsuccessful coarse-mesh check are preserved in the verification record.

[Public references](refs.md) include the preprint, IACR search leads, the Graphify result and the pinned Akita source revision. [Additional witness snapshots](witness/input/paths.txt) come from the same revision. The saved source snapshots are read as data. The research archive is preserved on a private local branch. Nothing was pushed or sent to the authors.
