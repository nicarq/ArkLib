# All 120 response images at full row ranks

Fix any admitted request and ordinary query before the [shared ideal experiment](../../historymass/README.md#experiment). Use the same setup, labels, six radix-eight slots, real selections, stopping rules, 4,096 attempts and [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94). If both large row ranks of the root digit matrix are 1,024, we now pay for **270 of the 300 images** in the separated L3 bound. There is no condition on ranks after deleting columns. In particular the conclusion applies when the entire tape used by these outputs can be recovered from the initial observations.

Write $H_3$ for reaching L3 and exhausting the proposals. With $B=19190611/32000000$ and the [centered scores and remainder fee](../bridge/README.md#what-to-measure), let $R_{30}$ be the sum of scores for all positions in blocks 14, 15 and 29. Use the reached subprobability for every integral. For example,
$$
 \Pr[H_3]\le 10^{-9}+\frac{200}{199}
 \left(\frac1{65536}+0.001060207+0.001500642+
             \int\min(1,44(B+R_{30}-.600)_+)\right).
$$
A sufficient bound on the last integral is **0.001403891**. The [partial opening argument](../openings/README.md) reduces the remainder further. Neither calculation establishes the unrestricted target.

## The new comparison

Use the [actual eight-class map](shifts.md) and [translated correlations](translation.md). For every block b from 0 to 11, all ten output marginals have absolute bias at most $2^{-166}$ for every nonconstant character on their extended, unselected comparison laws. This requires only that the 128 labels touched by b have both full local ranks. In blocks 6–9 additionally use the stated B0 comparison with $\Delta\le47$ and $\Lambda\le2090$. Global full row ranks suffice for all of these conditions simultaneously. In the eight blocks without that comparison one also gets total variation at most $2^{-81}$ from uniform for the extended marginal.

The [ledger](ledger.log) gives the exponents, including a final column of sufficient **local** two-field deficits for exponents 97 and 14 on two and one small components respectively. Thus the weaker [polynomial comparison](../centered/pricing.md#the-two-fourier-estimates) still applies there to nonnegative tests of the extended image with its corresponding separate mass estimates. The numerical table below uses full local ranks. All estimates on the actual selected law remove unrelated restrictions only from nonnegative tests. No uniformity is claimed conditional on earlier success.

## Adding the new terms

Keep [the 198 assignments](../bridge/README.md) and their choices. In blocks 0–5, 10 and 11 there are four remaining positions per block, chosen from the fixed input. In blocks 6–9 add all ten. Use the same centered quadratic with the $J^2$ correction as in [the earlier tests](../bridge/comparison.md#the-tests) for each new image. No selection of an output by its observed price enters these 72 choices.

For a new image of class i put $s_i=1+\lfloor10^{10}\sqrt{\mathbb E v_i^2}\rfloor$, with $v_i$ the single-image centered quadratic sum including the physical divisor $512m_i$. Compute this second moment on the independent digit grid. Sum the largest four such integers in each block where four positions remain, and sum all ten where ten remain. This gives a weight allowance of 237432374 on top of 438513772 for the earlier groups. Divide all integer weights by the combined allowance. For a given schedule $(u,a,P)$ the earlier costs are exactly the previous [calculation](../bridge/allowance.py) with the **same P** and the smaller share $u\cdot438513772/675946146$, since every old weight has been rescaled by that ratio. The old comparison uses the polynomial only as an upper bound on the lines at center a. The schedule of the **whole** inequality, including its remainder function, still uses u.

For each new group write $w=us_i/675946146$. Use
$$
 wP(20v_i/w)+44e_i
$$
with $e_i$ the nonnegative correction. The [code](expanded.py) evaluates its exact grid mean and bounds the full Fourier norm by $2^{96}$ for all the schedules, using [the earlier absolute coefficients](../bridge/comparison.md#comparison-on-the-original-output-law). Pay the mean times the field density and $2^{-70}$ for nonconstant frequencies, then the same first-success factor 1.000421. As in the earlier proof subtract $wP(0)$ from each upper bound before maximizing the four placements, and pay the whole new allowance times $uP(0)$ divided by the combined allowance. This includes unused weight. Pay $2^{-160}$ for all the B0 failures after clipping, since the raw costs are at most $10\cdot2^{-175}+30\cdot2^{-2700}$.

[The log](expanded.log) lists u and a in thousandths, total image cost in billionths, the new part, the ratio for the window comparison in thousandths, the remaining budget, a sufficient residual threshold in millionths, and the final probability ceiling in billionths when $R_{30}\le0$. A negative budget does not give a usable threshold. Use [the response comparison](../strips/README.md) for the 1,060,207 billionths. The resulting ceiling on $\Pr[H_3,\ R_{30}\le0]$ is **0.002589055** for $(1,.600)$.

The dimension inequalities are checked by [ResidueRank](../pool/modules/ResidueRank.lean) and the translated means by [DigitShear](../pool/modules/DigitShear.lean) and [TiltPivots](../pool/modules/TiltPivots.lean). The application to the setup, digit masks and individual comparisons is a written argument. Run `bash pooledcost/check.sh --kernel` from the research directory to replay the arithmetic and pool checks.
