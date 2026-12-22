# Ten at a time after the native products

Fix an admitted input and ordinary query before the [shared ideal experiment](../../historymass/README.md#experiment). Assume every native row is active and deleting the first 640 big columns reduces the two large-field ranks by at most two in sum. This includes any pair of ranks $(1,1)$ with every row active. Keep all labels, digits, attempts, stops, selection rules and the original [73,231 bytes](../../refs/schedule-catalog.tsv#L94).

Each row below bounds the probability of reaching L3, exhausting all 4,096 attempts **and** meeting its conditions by **.004**. The scores are the [centered physical image scores](../bridge/README.md#what-to-measure). Use their signed sum on the listed blocks. The rank d is the [early T1 readout rank](products.md#early-t1-readout-in-block-15) on the selected L0 draw.

| Remaining blocks | Number of images | Sufficient score cutoff | Additional condition |
|---|---:|---:|---|
| 14, 15, 29 | 30 | .297284 | none |
| 15, 29 | 20 | .236146 | none |
| 29 | 10 | .172329 | $d\ge2048$ |

These are upper bounds on intersections. None asserts the probability of passing its score cutoff. The unrestricted exhaustion probability remains open.

## Cost on the retained histories

Use the [two-mean comparison](../eightrows/means.md#integrating-the-line), including its exclusions and its L2 selection charge. For retained weight u with $v=\int u>w$, an image increment at most $.454184779v$ suffices by the same line 5 at scales .765 and .785, using the [all-active response mean](../activity/README.md) at most .000919375. Choose $w_0=.003982<w$. For the positive excess of a group above a nonnegative threshold t, charge $t+1.000421\rho_{1280} f/w_0$ per unit v with the [independent-grid cost f](../eightrows/excess.md#whole-groups-and-split-images) and $\rho_n=q/(q-99n)$. All comparisons use their own observation fibers. Only their inequalities on nonnegative tests are added.

* [The ten-image comparisons](products.md) in blocks 0–5, 10–13 and 16–28 use their actual classes and one threshold per block. These 230 positions cost at most .072939685 per unit v.
* The [four remaining response blocks](../pairgrid/price.md#remaining-response-positions) 6–9 cost at most .083961038 together. No independence of these 40 positions from any other positions is needed.
* For the second and third rows of the table, keep [nine targets in block 14](opening.md) priced jointly at .002383013. For the third row also keep targets 1–9 of block 15 at .005062881. Apply the convex upper quartic at twice each half energy in the latter group. For the whole sum use the mean of the two resulting sums, then convexity of the positive part. Each half has its own nine-target comparison.
* On each new exceptional leaf one group's positive excess is below 1,000 by the tariff maximum. When charging two extra copies of individual partners, the same bound of 1,000 covers the group and the extra copies since the 80 cells have denominator at least $512\cdot4$, the tariff is below 200 and the references are nonnegative. For a split group the actual hinge is bounded before the quartic replacement. The [exact check](address_cost.py) pays all these exceptional terms together by $10^{-9}$ per unit v. It keeps the earlier clipped exclusions as well.

## One or two omissions

Omit a single target in each opening block that is being priced. The target in block 14 is fixed from M. In block 15 omit target 0. Each missing cell has class 3 and four partners, all of class 3. The two blocks use disjoint residues modulo 64. Apply the [column replacement](../overlap/price.md#the-new-column-payments) on the retained comparison before integrating a line. Each omission adds at most .044410246 to the center and two extra copies of the four partner scores. In particular, the unknown score disappears even when the actual energy is near the cap.

Three partners have whole comparisons at the single-image threshold. One is from block 7, 8 or 9. Its width is at most 4,861, so for each of the seven coefficients of [the adaptive price](../pairgrid/price.md#summing-over-the-ten-bands) take the maximum over possible rounded caps. This bound is for the single partner fixed before the tape. Its coefficient of u is multiplied by v. Each of the other coefficients has already paid the transport and $1/w_0$. Summing the extra copies adds at most .014344176 per omission. [The exact table](address_cost.log) checks every placement and the final three sufficient cutoffs.

## Verification

[JointAddress.remove and projected](../pool/modules/JointAddress.lean) check the projection after deleting invisible measurements, given the native rank and ordinary cost hypotheses. The same file checks injectivity of the nonzero map out of a line and the last sum of prices under their separate bounds. [OpenSlope.averaged](../pool/modules/OpenSlope.lean) supplies the finite averaging step under the stated spread and exceptional-set hypotheses. The physical rank arguments, the application of the polynomial zero bound and the tariff calculations are written arguments with executable arithmetic. Run [the checker](../check.sh) with the kernel option from the research root for the pool and the numerical tables.
