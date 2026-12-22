# Six missing ranks with the original proof size

Fix any admitted input and ordinary query in the [shared honest experiment](../../historymass/README.md#experiment), with the same [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), first successes, masks, point, setup reuse, stops and six radix-eight slots. Write $H_3$ for reaching L3 and exhausting the 4,096 attempts. Put $\Delta=2048-r_+-r_-$ for the sum of the two row deficits of the root digit matrix. Use $\delta_b$ for the corresponding deficit of the 128 labels meeting response block b.

| Condition | Response fee | Image fee | Upper bound on $\Pr[H_3]$ |
|---|---:|---:|---:|
| $\Delta\le5$ | .000788861 | .002022503 | **.002843133** |
| $\Delta\le6$ and $\delta_9\le5$ | .000788861 | .002771649 | **.003596044** |
| $\Delta\le6$ and $\delta_9=6$ | .000788861 | .002696001 | **.003520016** |

Thus **.003596044 holds whenever $\Delta\le6$**. No condition after deleting columns enters. The unrestricted .004 claim remains open. The table bounds a joint probability with the original earlier reached mass. It gives no estimate conditional on reaching L3 or on fixing a particular setup.

## Charges used in the table

The [rotation comparison](../rotations/README.md) reduces both the response and image arguments by $\sigma=.839$, with an additional exception charge. We use the same response argument in all three rows. The [earlier decreasing list comparison](../strips/README.md#pricing-on-the-actual-law) still applies to $x\mapsto\Phi(\sigma x)$ because the map is increasing and convex. Multiply each profile value by $\sigma$ before applying $\Phi$. Retain the original loss $631\cdot10^{-12}+2^{-32}$ at full price. [The calculation](partners.log) gives .000788861 through $\Delta=19$ using no weak sides and .001064440 through $\Delta=47$ maximizing over the seven weight pairs. These last two bounds are **only on the response fee**.

For the image argument we change how a column is paid for when one of its images lacks an adequate comparison. We allow *every possible energy* on that image. To cover it we triple the coefficients of the other images in the same columns and include a fixed cost. [The column proof](partners.md) derives this directly from the original price comparison. Its fee uses the modified argument throughout. No claim about the previous single-image prices at the missing locations is necessary. The [weighted erasure estimate](last.md) also lowers the exceptional mass for block 29.

Write $Y'$ for this new image fee. The [retry calculation](../rotations/retry.md) with the new supporting bounds gives
$$
 \Pr[H_3]\le 2306\cdot10^{-9}
       +\frac{200}{199}(1/65536+X_\sigma+Y').
$$
The three entries in the last column round this expression upwards to billionths.

## Verification

Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md). [partners.py](partners.py) checks the energy tables, placements, bias requirements and arithmetic. [erased.py](erased.py) checks the revised block 29 exponents. [ColumnPartners](../pool/modules/ColumnPartners.lean) proves the linear payment for one omitted cell from the stated supporting bounds, the centered identity, the scaled inequality for a family of prices, the two cases and the numerical implications under the stated fee hypotheses. The identification with the physical slots, probability comparisons and numerical tables rely on written arguments and executable checks outside those Lean proofs.
