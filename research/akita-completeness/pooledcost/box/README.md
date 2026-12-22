# An L3 bound using only the two full row ranks

Fix an admitted request and an ordinary query before the [shared ideal setup](../../historymass/README.md#experiment). Keep the [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), including the corrected six radix-eight slots at L0, all labels, rejection tests, stops, first successes and 4,096 attempts. Assume that the root digit matrix M has rank 1,024 over each of the two large field factors. **There is no assumption about ranks after deleting columns.**

In this case the probability of reaching L3 and exhausting the proposals satisfies
$$
 \Pr[H_3]\le 0.003386435.
$$
This is an upper bound on a joint probability over the original experiment. It is not a conditional bound given a particular reached prefix. [The next calculation](../deficit/README.md) covers up to three missing ranks in total. The case of arbitrary deficient ranks remains open.

## The new step

The [opening argument](../openings/README.md) left ten images in block 29. Each contains both quotient digits from a mask-dependent calculation and chain data from a point-dependent calculation. [Two applications of Cauchy–Schwarz](comparison.md) leave only the digits where the two draws interact. We compare their effect on one image at a time. The key estimates are a [count for random rows with variable coefficients](masks.md) and [a multiplier bound for nine common point coordinates](cubes.md).

The result is an absolute character bound $2^{-90}$ for each nonconstant character, on the restricted one-proposal measure described in [the proof](comparison.md). Its mass is at most one. Charge the discarded histories on the clipped test. No independence among the 300 images is assumed.

## Repricing all 300 images

Use the [separated fees](../separate/README.md) and [supporting-line inequality](../bridge/comparison.md#one-supporting-line-for-the-full-sum) with $u=1$ and $a=.600$. Now all the centered scores are covered. The reference $B=19190611/32000000$ is below .600, so the remaining positive part vanishes identically. Use the [same rescaling](../residues/README.md#adding-the-new-terms) for the full list of additional groups from blocks 0 through 11, 14, 15 and 29. The denominator is 779460356. The ten last images are all class zero.

[complete.py](complete.py) calls [the earlier calculation](../openings/pricing.py) on this enlarged list. Its allowance of 2,281,616 billionths includes the ten new grid means and a spare $2^{-70}$ per additional image before transport. It already pays the two preceding opening estimates at the new weights. Add, per new image, the full Fourier norm times $2^{-90}$ and the whole allowance $2^{-20}+2^{-190}+2^{-120}$ for excluded mass. Apply the earlier first-success factor to both costs. These are at most 12,420 billionths together for the ten images.

| Quantity | Upper bound in billionths |
|---|---:|
| [Response fee X](../strips/README.md) | 1,060,207 |
| Image fee Y | 2,294,036 |
| Sum | 3,354,243 |
| Joint L3 exhaustion | 3,386,435 |

For the last line round up $10^{-9}+(200/199)(1/65536+X+Y)$. The [log](complete.log) also lists higher choices of a. Lean verifies [PointBox.fourth and PointBox.budget](../pool/modules/PointBox.lean). The former requires separate normalized nonnegative weights and the two unmixed factors of squared modulus one. The latter assumes the separated probability estimate and caps on its three fees. This written comparison and its [row](rows.log), [cube](cubes.log) and [layout](layout.log) checks are separate from the formal audit. Run `bash pooledcost/check.sh --kernel` from the research directory for both.
