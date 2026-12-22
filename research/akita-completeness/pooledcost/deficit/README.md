# Up to three missing ranks with no deletion condition

Fix any admitted request and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Keep the [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), including the six radix-eight response slots at L0, setup reuse, rejection tests, stops, first successes and 4,096 attempts. Let $\Delta=2048-r_+-r_-$ count the missing rows in the two ranks of the root digit matrix M over the large fields. Use $H_3$ for the joint event of reaching L3 and exhausting its proposals.

| Deficit at most | Response fee X | Image fee Y | Upper bound on $\Pr[H_3]$ |
|---:|---:|---:|---:|
| [0](../box/README.md) | 0.001060207 | 0.002294036 | 0.003386435 |
| 1 | 0.001060207 | 0.002361741 | 0.003454481 |
| 2 | 0.001060207 | 0.002456280 | 0.003549495 |
| 3 | 0.001060207 | 0.002682259 | 0.003776609 |

There is no condition on the ranks after deleting columns. All estimates are on the original reached measure. They give no conclusion at arbitrary deficits. The proof uses [the response estimate for deficits up to 19](../strips/README.md) and [the separation](../separate/README.md)
$$
 \Pr[H_3]\le 10^{-9}+(200/199)(1/65536+X+Y).
$$
We give the calculation of Y below. It uses the [pair concentration estimate](pairs.md) and [modified comparisons](comparison.md) for the extra 102 images, keeping the previous 198 assignments.

## Which response images to split

In response block b let $\delta_b$ be the two deficits on its 128 touched labels. Use the [translated correlation estimate](../residues/translation.md#counting-independent-adjacent-differences) with its indicated $J,h,a,d$. When both components of the additive character are active, $\delta_b\le3$ guarantees bias at most $2^{-151}$ in all twelve blocks. For a single component use the same calculation whenever it gives bias at most $2^{-14}$. Otherwise refine the intersection estimate as follows.

Let $Z_i$ be the 64-address dual space of physical row i and $z_i=\dim(V_0\cap Z_i)$ in the [notation for a single class](../residues/shifts.md#observations-on-a-single-class). The ten spaces have disjoint supports. Thus
$$
 \sum_{i=0}^9 z_i\le\dim V_0\le128\cdot256=32768.
$$
For each character on one component, [the injective doubled map](../residues/shifts.md#using-both-halves-for-a-single-component) gives some class with intersection at most $\lfloor z_i/16\rfloor$. Use
$$
 t=128J-a-\left\lceil(20h+20(1024\delta_b+d)+720)/44\right\rceil .
$$
If $t\ge0$ and $z_i<16(t+1)$, the exponent in the translated estimate is at least $\lfloor7\cdot720/352\rfloor=14$. This criterion is independent of the character, the setup and all coins. For the remaining targets take a split price. Their number is at most $\min(10,\lfloor32768/(16(t+1))\rfloor)$ for nonnegative t and at most ten otherwise. The [ledger](halves.log) lists the resulting upper counts. We need the split price only for targets outside the previous assignments.

For a simultaneous upper bound choose one row basis in each sign. The local deficit is bounded above by the number of global omissions touching that block, counting a label twice if missed in both signs. Indeed the retained basis labels within the block are independent. Record the twelve incidences of each label using positions $16768+11i+l$ modulo 256, $0\le l<11$, and the 22 positions touched by the block. This gives just 24 patterns among the 1,024 labels. The split bounds are nondecreasing in the local deficit. Pad the list of omissions to the stated cap and take all products of these patterns with repetition. This allows more profiles than the true root may have. The maximum numbers of splits at caps one, two and three are 2, 7 and 15 respectively.

## Two half tests on a single image

Use the [supporting lines and tests](../bridge/comparison.md#the-tests) at $u=1,a=.600$, including the same polynomial P. All 300 images are now covered and the reference is below .600. There is no remaining positive-part term. For a split price use the first and last 64 words separately, each with half the image weight. Use the centered quartic `HALF` on twice the energy in that half for each plane. The average of the two quartics dominates the actual centered score by convexity. Any nonconstant character supported on a single half is active on both components, since activity on a single component would require a fixed nonzero ratio across the two halves. Thus the $2^{-151}$ bound alone suffices. It is a statement on the extended output before selection, including zeros.

For image class i with full weight w let $v_i$ be the normalized sum of eight such centered quartics on a doubled half, using divisor $512m_i$. The test on each half is $(w/2)P(20v_i/w)$. Sum the two equal reference means from [the grid calculation](../bridge/groups.py) and the two Fourier norm bounds. The centered argument of each quartic has the same bound on its Fourier norm as for a whole plane, since the total weight 112 is doubled to 224. Hence the same [absolute-coefficient calculation](../centered/pricing.md#the-two-fourier-estimates), with the quartic coefficients and reference subtracted, gives the norm on a half. With the full weight used for the two halves together this is at most $2^{120}$. No comparison between their joint law and a product law is required.

## Weight and error calculation

Use [the previous rescaling](../residues/README.md#adding-the-new-terms) for all 72 new response positions and 30 other positions, with denominator 779460356 before the reserve. Increase the integer weight of each potential split by $10^5$ times the entry of $(30,14,17,16,48)$ for its class. For a fixed count profile in each block take the largest allowed number of these increments among all ten physical targets. Sum across blocks, then maximize over the enumerated profiles. Add this reserve to the denominator, obtaining 782860356, 790860356 and 806260356 for the three caps. Use this denominator for every group, including the previous 198 images. All weights are determined by the fixed request and the earlier assignments.

For each new position first price the unsplit grid mean with the quadratic and correction, density $\rho_{128}$ and first-success factor 1.000421. [The calculation](halves.py) retains the spare $2^{-70}$ before transport from `extra`. Subtract $wP(0)$ from each bound before maximizing, paying $P(0)$ on the entire weight allowance including unused weight. For every position that could be split, compute the positive part of the increase from this amount to the two half prices with their increased weight, applicable Fourier error and the corresponding subtraction. Bound the extra cost separately by the same maximum-over-profiles rule as for the weight. Both maximizations may charge some positions already covered by the earlier 198. The two upper estimates suffice even if they occur at different profiles.

Also allow the Fourier error on all new positions as though they remained unsplit. With N the full norm and L the single-component bound of [the original comparison](../bridge/comparison.md#comparison-on-the-original-output-law), charge
$$
 1.000421(2^{-b}N+2\cdot 2^{-e}L).
$$
On the 72 response positions use $(b,e)=(151,14)$, taking the largest of five class costs. For blocks 14, 15 and 29 use $b=e$ equal respectively to 96, 89 and 90, reducing 89 to 87 at cap three. These blocks use classes 3, 3 and 0 respectively. Apply the first-success factor to the exclusions of [the comparison](comparison.md), allowing $2^{-160}$ for all forty early B0 losses after transport. The [summed prices](halves.log) round up only after adding the rational quantities. The final probability uses the rounded X and Y.

[MissingRows.eleven](../pool/modules/MissingRows.lean) bounds the hit count given the adjacent-hit inclusion and the carry counts. The same module proves `choose` and `split` under the dimension inequalities, `erasures` given the table bounds and `budget` given the separated probability inequality and its two fee ceilings. The physical comparisons here are written proofs with supporting calculations. Run `bash pooledcost/check.sh --kernel` from the research directory to replay the arithmetic and the checked Lean pool.
