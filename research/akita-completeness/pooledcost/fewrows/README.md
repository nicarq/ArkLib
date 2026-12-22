# Up to 23 inactive native labels

Fix an admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Let $H_3$ be the event of reaching L3 and exhausting all 4,096 attempts. Keep the [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), six base-eight response slots, masks, point, addresses, caps, stops, selection rules and shared setup. Assume at most 23 rows of the native digit matrix M are zero and deleting its first 640 columns lowers the sum of its ranks on the two large components by at most two.

Then **$\Pr[H_3]\le .003964768$** for every placement of the zero rows. When every row is active the same calculation gives **.003813963**. Neither result requires an energy test or an early readout rank hypothesis. For example both ranks can be one and all tail columns zero. These are probabilities over setup and honest draws for fixed requests. The bound with no restrictions on M remains open.

## How the missing labels are handled

[The address count](addresses.md) gives the whole groups, opening rows and mask estimates of [the all-active argument](../taper/README.md) with different witnesses to activity. For the last six images we use two uniform half comparisons. [The shortened windows](frequencies.md) give new character estimates for response blocks 6–9 with fewer available masks. The change in their price matters on both the original targets and the partners of omitted images.

## Paying for the responses and the omissions

Use [the joint fourth, second and sixth power comparison](../jointten/response.md#a-polynomial-for-each-plane) with new coefficients. At $x=(e-4816)/400$ the integer tuple $(a,r,c,d)$ in `PLAN` of [few_prices.py](few_prices.py) satisfies
$$
 \frac{1000(b_i(e)-\nu_i)}{512m_i}
 \le \frac{a+rx+cx^2+dx^6}{100\cdot1000\cdot512m_i}.
$$
The script tests every integer $0\le e\le14336$ and checks $r,c,d\ge0$. The resulting polynomial is used at the indicated block b and class i. Keep the factor $3/2$ for images 98 and 99 in the four response sums and unit weight at all other positions there. The 14 other partner increments from the [first four images of block 29](../taper/curve.md) are included by whole groups as before. Take $w_0=.003982$.

Use [the three-omission comparison](../partials/price.md#using-all-three-rank-cases-together) for block 15. Each possible omission at $150+j$ costs at most .044410246 plus twice each of four partner scores. The three whole partners retain the individual thresholds at share $3w_0/10$ and both copies of all thirty possible remainders. The remaining partner, $86+j$, is always class 3 in block 8 or 9. Apply the same joint response method with weight one on just this target and zero elsewhere, using the tuple at (0,3) for every position. The two blocks have identical caps and errors. The code checks that the resulting terms agree over all ten choices.

For a single partner let the threshold be t and the remainder bound be $f$ times the chosen share, in thousandths. At most three selected partners charge t, but the nonnegative price after removing selection includes all ten. Thus in each omission price add $2t/1000$ and to the common remainder coefficient at $w_0$ add $2\cdot10\cdot(3/10) f/1000$. The width calculation [checks](../partials/opening_cases.py) that the resulting bounds for zero early rank also cover positive rank. The residues of these omitted positions are separate from the first four images of block 29.

## Integrating one line

Use [the same retained weight](../eightrows/means.md) $u=Jp$, with $0\le u\le1$, first-success multiplier $J\le200/199$ and $v=\int u$. Keep the [existing exclusions](../taper/README.md#the-aggregate-calculation) of at most .000018364940 including the mask test. With $B=19190611/32000000$ write z for the integral against u of the adjusted upper image sum after replacements less B. [The calculation](few_prices.log) gives
$$
 z\le .336802374 v+.109509149 w_0.
$$
This includes the earlier allowance $4\cdot10^{-9} w_0$ for the hinge exceptions. All coefficients are applied before division by v.

Use [the supporting inequality](../population/prices.md#new-supporting-inequalities) with image coefficient .79548 and response coefficient .64. The script recomputes the five intercepts in units of $10^{-10}$ as 17523349, 17904696, 17848908, 17857122 and 1089517687. The resulting inequality is
$$
 \frac{158746444329}{160000000000}v-.79548(Bv+z)
              \le .64(200/199)m
$$
for the retained response mean bound m. Use [the activity calculation](../activity/README.md#arbitrary-placements-up-to-a-given-count-of-missing-labels) with $m=.000977330$ through 23 missing labels or $.000919375$ when all are active. The net coefficient of v exceeds .247191123. Dividing gives at most .003946403 and .003795598 respectively for v. Add the exclusions to the unrounded bounds to obtain the stated results.

[FewLabels](../pool/modules/FewLabels.lean) checks the live-row count, the last-six rank alternative, the partner count and the final inequality under their given hypotheses. [SparseTaps](../pool/modules/SparseTaps.lean) checks the weighted Cauchy and parity steps. The physical setup arguments, character estimates and transfer to the stated experiment are written proofs with exact numerical checks. Run `bash pooledcost/check.sh --kernel` from the research root to replay.
