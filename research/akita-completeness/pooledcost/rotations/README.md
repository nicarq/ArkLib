# A smaller retry estimate for every fixed request

Fix any admitted root and ordinary query before the [honest shared setup](../../historymass/README.md#experiment). Keep the single direct fp32 schedule at [73,231 bytes](../../refs/schedule-catalog.tsv#L94). The analysis uses the same six radix-eight slots, masks, points, repeated addresses and first successes. Write $H_3$ for reaching L3 and exhausting the 4,096 attempts. All integrals use the actual L2 prefix subprobability. There is no division by reach.

Use the [response moment $\mu$](../separate/prices.md#two-measured-quantities), the same [functions $\Phi,\Psi$](../separate/split.md#an-additive-comparison) and the **unchanged** sum R of [102 centered image scores](../bridge/README.md#what-to-measure). Set
$$
 B=19190611/32000000,\qquad \sigma=.839,\qquad
 X_\sigma=\int\min(1,\Phi(\sigma\mu)),\qquad
 Z=\int\min\left(1,.161\,\Psi\left(\frac{.839(B+R-.6)}{.161}\right)\right).
$$
Extend $\Psi$ by zero to negative inputs. Without a rank or activity hypothesis,
$$
 \Pr[H_3]\le .000002306+
 \frac{200}{199}\big(1/65536+X_\sigma+.000742297+Z\big).
$$
The integrand of Z vanishes whenever $R\le .088565$. **The unrestricted bound remains open.** A sufficient estimate for the 0.004 target is $X_\sigma+Z\le .003220149$. The [previous comparison](../bridge/README.md) used the larger response $\Phi(\mu)$ and a different residual that is already positive when R is zero.

## Why the improvement applies to all ranks

Each of the 512 columns contains a plane from one of the seven blocks 16–22. On a good observation of a live source, the field image is uniform for every rank deficit of the root. Its digit plane satisfies the [grid density bound](grid.md#the-marginal-law). A structural zero receives extra energy for the comparison only. The [support estimate](support.md) keeps the exact colex endpoints and uses the whole designated row to suppress contributions from frequencies away from zero. The [finite grid](grid.md) handles the two actual integer thresholds and all rotations together. At column energy 50,000, the upper price on live good planes drops from 0.548110723 to 0.463610883 in units before division by 512.

The numerical comparison alone is insufficient for large energies and for the two point-dependent blocks. [The retry argument](retry.md) checks the large energies against the sixth moment and retains all eight contributions in each point comparison. It gives a bound in terms of $X_\sigma$ and
$$
 Y_\sigma=\int\min(1,\Psi(\sigma A^*)),
$$
where $A^*$ uses energy 4,816 at designated structural zeros in row 9. The two fees together have a sufficient budget of .003962446.

## Removing the 198 covered images

Let $C^*=A^*-B-R$. Compared with [the earlier estimate](../bridge/comparison.md), the only changes inside this covered sum are on whole groups from blocks 16–22. At a structural zero each enlarged price $b_i(4816)$ is still bounded by its reference $\nu_i$, as [checked here](discount.log). Keep zero as the upper estimate of the centered group. The original tests and placements on live groups therefore also cover $C^*$.

Use an [earlier pair](../bridge/allowance.log) $(u,a)$ with its pointwise group tests. On an active line $l+mx$ of $\Psi$ at $\sigma A^*$, take $\sigma$ times the old comparisons covering $u(l+ma)+m C^*$. This uses the same nonnegative tests, including the corrections at slope bound 44. The rest of the line is
$$
 (1-\sigma u)l +m\sigma(B+R-ua)
 \le (1-\sigma u)\Psi\left(\frac{\sigma(B+R-ua)}{1-\sigma u}\right).
$$
Integrate the right side clipped at one for $Z_{u,a}$. The preceding Z is $Z_{1,.600}$.

For the other terms scale the unclipped test means on retained histories by $\sigma$. Count the **full** previous loss column L to allow clipping on exceptions. Concretely, if K and L denote the rounded total and loss columns respectively of [the earlier table](../bridge/allowance.log), use $\sigma K+(1-\sigma)L$. Write T for the unrounded first four terms, F for the Fourier allowance and J for the omitted mass allowance. On retained histories the integral x of the group tests satisfies $x\le T+F$. The excluded mass e satisfies $e\le J$. Thus $x+e\le T+F+J\le K$ and $e\le J\le L$, so $\sigma x+e\le\sigma K+(1-\sigma)L$ by [RotationScale.mass](../pool/modules/RotationScale.lean). This keeps the required Fourier bound on retained histories and pays the full excluded mass.

[The rational check](discount.py) gives the following upper payments and sufficient joint budgets on the same scale.

| u | a | Payment besides $Z_{u,a}$ | $Z_{u,a}$ integrand zero through R | Sufficient $X_\sigma+Z_{u,a}$ |
|---:|---:|---:|---:|---:|
| 1 | .600 | .000742297 | .088565 | .003220149 |
| .75 | .600 | .000706463 | .053565 | .003255983 |
| 1 | .700 | .002124719 | .188565 | .001837727 |
| 1 | .720 | .002665671 | .208565 | .001296775 |

The zero thresholds use $\Psi(x)=0$ for $x\le.46$. The inequalities also hold on a joint event restricted by any prefix test, with the fees integrated on that event and the same absolute payments.

## Checks

The executable calculations use only integer comparisons or rational arithmetic. Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md) to reproduce the [colex and mode table](columns.log), [large-energy payment](discount.log) and shared pool. [CyclicPrices](../pool/modules/CyclicPrices.lean) verifies the tilted finite Fourier inequality for a nonnegative finite measure, with the root and geometric hypotheses. [RotationScale](../pool/modules/RotationScale.lean) checks the algebraic discount, the combination of the group test with the remaining line and the budget implication given the stated fee inequalities. The comparison with the physical sampling law, the applications of the symmetric mean inequality and the finite price computations remain outside these Lean theorems.
