# Twenty-two more image comparisons for every input

For a request and ordinary query fixed before the [ideal setup and draws](../../historymass/README.md#experiment), keep the original [73,231-byte plan](../../refs/schedule-catalog.tsv#L94). We use the same repeated reads, original stops, six radix-eight slots, opening point and first successes. All integrals retain the mass of reaching L2. With $H_3$ denoting arrival at L3 and exhaustion of its 4,096 attempts, the [refined estimate](refined.md) is
$$
 \Pr[H_3]\le0.003867508+\mathcal L_{20}+\Delta_{82}+\int D .
$$
This leaves **0.000132492** for the three remaining terms. That estimate on the sum is open. The [twenty misses](../../interiors/price.md) are still charged on blocks 15 and 29. The other 82 positions retain their original positive excesses above the reference offers. The [response cost D](../../residualrank/response.md) is unchanged, with its positive part outside the raw mean. In particular the sufficient raw cutoff of 10,604 billionths when the two image terms vanish is conditional.

## How the additional comparisons work

The [local observations](rows.md) give six output rows per block in eight response blocks. Remove the previously designated whole and split rows. Use two further rows each in blocks 0 and 3 and three each in 1, 2, 4, 5, 10 and 11. They are chosen using the root alone. For these 22 images [mixed moments](pricing.md) and [the early selection bound](selection.md) control the entire price within the earlier reference. The 22 corresponding excesses therefore vanish. This requires no rank restriction.

For the remaining reference cost use [the common comparison](reduction.md), [a cubic bound](cubic.md) and [the final refinement](refined.md). The degree-fourteen comparison applies on the whole and split groups with a full grid law. The corrected cubic uses at most twelve field words per monomial. The intermediate constants in the individual notes track the successive changes and must not be added.

## Which probabilities are controlled

Let X here denote the normalized centered contribution of the 198 covered images to $x_D$, with $r=x_D-X$. This is the four-band cost. The [separate retry estimate](../bridge/README.md) uses the same positions and different scores.

| Actual joint quantity | Upper bound |
|---|---:|
| [Integral of $X^2$](second.md) | 0.005871250 |
| [Integral of $\min(1,X^2)$](second.md) | 0.005613370 |
| [Mass reaching L2 with $X\ge.60$](covered_tail.md) | 0.000020523 |
| [Mass reaching L2 with $X\ge.99$](covered_tail.md) | 0.000001680 |

The [shifted estimate](shifted.md) and [positive part of a sum](hinge.md) give bounds on the multiplier in D with an explicit remaining integral in r. The [upper tail calculation](covered_tail.md) applies these estimates to a raw response with a unit cap in the probability comparison. The joint law of the remaining 102 images and the raw response is still needed.

[Block 9](suffix.md), [replacement in one marginal](repair.md) and [a 44th moment](seven.md) give additional comparisons under their stated **input conditions**. No such improvements enter the first inequality here.

## Checks

Run `bash pooledcost/check.sh --kernel` from the research root. [The driver](../../leanpool/experiment.py) rebuilds the arithmetic and [controls](controls.py), including the reverse layout, singleton counts, grid moments and linked Fourier calculation. The independent group laws enter as written hypotheses. [MaskDifference.two_hits](../pool/modules/MaskDifference.lean) and [MaskClasses.two_classes](../pool/modules/MaskClasses.lean) prove the counting implications under the stated grid and decoding hypotheses. [GridSupport.combine](../pool/modules/GridSupport.lean), [TiltedResidual.comparison](../pool/modules/TiltedResidual.lean), [CoveredTail.cover](../pool/modules/CoveredTail.lean) and [HingeCharge.clipped](../pool/modules/HingeCharge.lean) prove algebraic steps. The full probability result also uses written arguments and exact computations outside Lean. The [literature note](sources.md) identifies the local search lead.
