# Choosing response and image bounds at the same history

Fix any admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Use the same [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94). No rank, activity, placement or independence test is imposed on the input. Keep every mask law, point, shared address, cap, stop and first success. Write $H_3$ for reaching the L3 search and exhausting its 4,096 attempts. All integrals below are with the original subprobability of reaching each L2 prefix, including its setup.

The [correction for sampling without replacement](sampling.md) drops the upper price at energy 50,000 from [0.463610883](../rotations/README.md) to **0.396396521**, in units before division by 512. The [new price comparison](prices.md) gives fifteen simultaneous pairs of coefficients. For example we can keep .839 on images and lower the coefficient on the response from .839 to **.543**. This costs one extra billionth in the exception allowance.

## A sufficient expectation on every input

Use the unchanged [response moment $\mu$](../separate/prices.md#two-measured-quantities), [functions $\Phi,\Psi$](../separate/split.md#an-additive-comparison), and [residual score R](../bridge/README.md#what-to-measure) on 102 images. Put $B=19190611/32000000$ and extend $\Psi$ by zero on negative arguments. For each pair $(\alpha,\ell)$ of image and response factors in [the table](coefficients.log), take
$$
 Z_{\alpha,a}(R)=
 \begin{cases}
 (1-\alpha)\Psi\left(\alpha(B+R-a)/(1-\alpha)\right),&\alpha<1,\\
 44(B+R-a)_+,&\alpha=1.
 \end{cases}
$$
Use only pairs with $\alpha\le\kappa$ for the following fee. The minimum is taken **at each prefix**.
$$
 T_{\kappa,a}=\min\left(1,\min_{\alpha\le\kappa}
               \{\Phi(\ell\mu)+Z_{\alpha,a}(R)\}\right).
$$
With $\kappa=.839$ and $a=.600$ we obtain
$$
 \Pr[H_3]\le .000002307+\frac{200}{199}
 \left(1/65536+.000742297+\int T_{.839,.600}\right).
$$
Thus **$\int T_{.839,.600}\le.003220148$ suffices for .004**. This expectation remains open.

There is also an unconditional bound of **.004 on the joint probability** of $H_3$ and the union of the following ten tests. Each row requires both upper bounds. The union can mix rows at different histories. Outside it, neither the mass of those histories nor their contribution to the expectation has been bounded by this table.

| R at most | $\mu$ at most | $\alpha$ | $\ell$ |
|---:|---:|---:|---:|
| .149564 | .001955628 | .755 | .850 |
| .141600 | .002117559 | .765 | .785 |
| .133841 | .002261610 | .775 | .735 |
| .126280 | .002409107 | .785 | .690 |
| .118909 | .002537838 | .795 | .655 |
| .111721 | .002659654 | .805 | .625 |
| .106099 | .002761269 | .813 | .602 |
| .101269 | .002841511 | .820 | .585 |
| .094510 | .002952547 | .830 | .563 |
| .088565 | .003061296 | .839 | .543 |

## Why there is only one payment for the covered images

Keep the enlarged image sum $A^*=B+C^*+R$ of [the rotation estimate](../rotations/README.md#removing-the-198-covered-images). Its 198 covered images contribute $C^*$. On the retained prefixes [the supporting inequalities](prices.md#new-supporting-inequalities) and [the separation argument](../separate/split.md) bound the same retained proposal mean p by
$$
 p\le \min(1,\Phi(\ell\mu)+\Psi(\alpha A^*))
$$
for every listed pair. This follows also from $p\le1$ and the earlier bound by the sum of two clipped costs.

Use [the nonnegative group tests](../bridge/comparison.md#one-supporting-line-for-the-full-sum) at $u=1$ and center a. Let K be their sum including the unused weight and corrections, before clipping. For **each** supporting line $l+mx$ of $\Psi$ they give $l+ma+mC^*\le K$. The group tests are the same for all these lines and all fifteen pairs. The enlargement on structural zeros remains below the original reference. At $x=\alpha A^*$ the remainder of the line after charging $\alpha K$ is bounded by
$$
 (1-\alpha)l + m\alpha(B+R-a)\le Z_{\alpha,a}(R)
$$
using $0\le m\le44$ at $\alpha=1$. Since $K\ge0$, this proves
$$
 p\le\min(1,\kappa K)+T_{\kappa,a}.
$$
No choice is made inside a conditional point average, and the analysis makes no change to the sampled prefix. Pay the [same discarded mass in full](../rotations/README.md#removing-the-198-covered-images) when scaling the group tests by $\kappa$. With $K_0,L_0$ the old rounded total and loss columns at $(1,a)$, this costs $\kappa K_0+(1-\kappa)L_0$. The [calculation](choices.log) rounds it to .000742297 at the stated pair, leaving the displayed sufficient expectation. Taking $\kappa=1$ instead permits all fifteen rows at cost .000884671 and leaves .003077774.

To restrict to a union of tests at the prefix, insert its indicator on both sides of the retained pointwise comparison. Continue to count the full discarded mass. Each row in the table has $Z_{\alpha,.600}=0$ because $\Psi$ vanishes through .46. The [rational calculation](choices.py) checks $\ell\mu\le.001662284$ and $\Phi(.001662284)\le.003220148$ throughout the union using the appropriate row. The total reached mass is at most one.

## Checks and scope

With the [earlier rank condition](../strips/README.md), the clipped response integral $\int\min(1,\Phi(.543\mu))$ is at most **.000430308** through 19 missing ranks and **.000539438** through 47. With factor .340 these are .000248559 and .000298114. The latter choice requires the image factor 1. Each number includes the earlier response losses. These estimates concern the response part alone.

Run `bash pooledcost/check.sh --kernel` from [the research directory](../../README.md). It regenerates [the finite prices](finite.log), the [135 margin tests](coefficients.log) and [both menus](choices.log) with integer and rational arithmetic. [FinitePopulation.penalty](../pool/modules/FinitePopulation.lean) proves the variance correction in a single step between symmetric sums, under the cardinality, entry and mean bounds. [PriceScale.transfer, merge, select, scale and sufficient](../pool/modules/PriceScale.lean) verify the scaling, finite minimum, loss accounting and sufficient bound under their displayed hypotheses. The connection to the physical sampling law, probability comparisons and numerical checks uses written proofs and the executable calculations. There is no Lean theorem asserting the outstanding expectation.
