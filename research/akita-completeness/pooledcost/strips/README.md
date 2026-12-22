# One output at a time

In the [original ideal experiment](../../historymass/README.md#experiment), fix the admitted request and ordinary query before setup. Keep one shared setup, the original early stops and selections, all 4,096 attempts and **73,231 proof bytes**. Let $H_3$ be reaching L3 and exhausting its coefficient proposals. Use the [separate fees X and Y](../separate/README.md) on the original reached L2 prefixes.

| Sum of the two root rank deficits | Upper bound on X | Sufficient Y for 0.004 | Upper bound on $\Pr[H_3]$ with the image conditions below |
|---|---:|---:|---:|
| $\Delta\le47$ | 0.001463949 | 0.002500791 | **0.003006020** |
| $\Delta\le19$ | 0.001060207 | 0.002904533 | **0.002600250** |

The first two numerical columns use only the deficit. The last uses **additional conditions on the fixed input** to prove $Y\le0.001511781$. The unrestricted 0.004 bound remains open. In particular, a deficit of zero by itself does not guarantee the deletions below.

## Conditions for the image bound

Let M be the $1024\times2560$ root digit matrix over $\mathbb F_q[X]/(X^{2048}+1)$, with $q=2^{32}-99$. Take its ranks $r_+,r_-$ over the two degree-1,024 field factors. Put $\Delta=2048-r_+-r_-$. Let e be the sum of the two rank losses upon restricting M to columns $[1408,2560)$ and set $\Lambda=e+22\Delta$.

Assume $\Delta\le47$. For **each** $0\le a<10$, deleting the columns
$$
 H_a=[0,256)\cup[64a,64a+64)
$$
must preserve both ranks. Use either of the following conditions in addition.

* $\Lambda\le1900$.
* $\Lambda\le2090$ and either $\Delta\le2$ or some column in $[0,213)$ is nonzero.

For $\Delta\le2$ the $\Lambda$ limit is automatic since $e\le2048-\Delta$. For the [earlier class](../../repairclass/comparison.md) with $\Delta\le47$ and $e=0$, all the conditions hold. The new class also includes inputs with **zero rank in the last 1,152 columns**. For example take a constant 1 at $(i,384+i)$ for all 1,024 rows and also at $(i,256+(i\bmod64))$ for $0\le i<256$, with zeros elsewhere. The two digits in any such row are in different groups of five, so this is an admissible root by the [input layout](../../maskrank/README.md). Both ranks are 1,024. The deletion removes at most 64 identity columns, all with distinct residues modulo 64. When any are removed the corresponding sums at columns 256–319 survive. Subtract the surviving unit columns to recover the missing ones.

## Pricing on the actual law

For each fixed root the set of weak rows in [the response calculation](../separate/response.md#counting-the-late-blocks-once) is fixed before the setup. At most two rows have gain below 25. Intersect with the 41 rows 68–108 relevant to the five late blocks, then enlarge to a pair in that set. For each pair take the union of affected sides w separately in the two price classes. [The enumeration](weights.py) gives 22 different weight pairs, seven maximal under coordinatewise order. For either class use
$$
 (F-b)x+bz\le Fx+B(z-x)_+
$$
with full weight F, actual weak weight b and B from one dominating pair. Use the **same** pair throughout all masses and both classes, then maximize the seven integrated costs. This preserves more information than maximizing the two weights separately. With $\Delta\le19$ use no weak sides. The profiles, integration of $\Phi$ and loss $631\cdot10^{-12}+2^{-32}$ follow [the response comparison](../separate/response.md#integrating-the-two-types-of-side).

For Y the [linear repair](repair.md) and [individual output comparisons](outputs.md) provide the eight-plane upper tails on a common submeasure, with lost selected mass below $2^{-59}$. For any fractional event, sum the separate upper integrals of its images. The sum is dominated by aligning the decreasing [enlarged image lists](../separate/images.md) with weights $n_i/512$. Increasing convexity of $\Psi$ bounds its integral by the same transform of this sum. This uses the unclipped comparison only on the retained mass. Integrate at **all** 74,001 intervals from the union of the five lists of rounded cuts, then add $2^{-48}$ to cover the deleted mass at cost one on the actual clipped fee. [The results](weights.log) round upwards to parts per billion.

Use these numbers in the all-input bound
$$
 \Pr[H_3]\le 10^{-9}+\frac{200}{199}\left(\frac1{65536}+X+Y\right).
$$
Neither a conditional law for the selected outputs nor independence across columns enters this step.

## Verification

[MarginalRepair](../pool/modules/MarginalRepair.lean) proves the lift, common retention and summed loss implications. [MarginalCost](../pool/modules/MarginalCost.lean) proves the weight inequality, restoration of the clipped cost and the two numerical conclusions given their stated hypotheses. It uses [SeparateRetry](../pool/modules/SeparateRetry.lean). The correspondence to the sampler, the rank arguments and the application of the analytic bounds are written proofs. [The layout and loss check](repair.log) and [the pricing check](weights.log) use exact integers and rationals. Run `bash pooledcost/check.sh --kernel` from the research directory for the replay.
