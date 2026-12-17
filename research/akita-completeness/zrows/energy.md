# Integration order and numerical implications

[Eight-row theorem](argument.md) · [partial openings](partials.md) · [outward code](eight.py)

## A correction to the six-row proof

The original [row-8 cap](../trio/images.md) used an error averaged over the A3 seed. This works when row 8 is integrated last with no remaining factor. The [six-row order](../seven/energy.md) leaves the factors for rows 6 and 7, which can depend on that seed. An averaged error alone does not bound their weighted integral. The following uniform estimate supersedes that step in both the six-row and eight-row calculations.

For each of four A3 pairs and each $j\le92$, let the error be the average projection error over the index lists used for the normalized $j$th moment. This dominates the moment discrepancy uniformly over translations. The [collision estimate](../trio/images.md#small-projections-suffice-for-a-moment) bounds the seed mean by $2^{16j-2048}$ using one raw T2 polynomial. At $j=0$ the error is zero. Require all 368 errors at most $\delta=2^{-362}$. The union bound and Markov charge at most
$$
 4\cdot92\cdot2^{16\cdot92-2048}/\delta<2^{-205}
$$
before taking any weighted expectation. Each test depends only on the seed and the reference digit law. On passing seeds use the [even Taylor estimate](../nine/arithmetic.md) with $R=459648$, order 92, $v=0.0018$ and cap $g=156000$. The four cap costs together with density are below $2^{-202}$. This is now uniform on passing seeds, even if the remaining factors depend on the seed. Cap events use the actual translated outputs under the raw uniform-tape comparison, prior to weighting.

[Recalculation](repaired.json) at the original six-row cutoffs gives 39,546 and 77,269 millionths of $2^{-170}$, preserving the stated 174 and 173 bits. All six conditional bit counts also survive. Earlier tables are preserved to make the change checkable. The [repair code](repair.py) and the new calculation divide the old rounded expression by the **same** old rounded cap factor raised to its multiplicity, then insert the new one. The old expression bounded a positive algebraic expression containing that exact constant, so cancellation preserves outward rounding. The old exception allowance is kept in full and both new costs are added.

## Combining the image and partial estimates

Use the original [observable replacements](../trio/argument.md#the-order-of-integration) for the raw B2 output and the first four A3 images of row 9. They preserve the joint S3 inputs and remaining images. The partial openings are functions of S3 and a fresh endpoint. All subsequent tests apply on the resulting auxiliary measure, using the original uniform tape and independent replacement variables. Charge the union of pre-candidate failures there, including the [new affine rank exception](argument.md) and corrected row-8 seed and cap charges. In any nonnegative expectation drop constraints as soon as they are unnecessary. Retain the rank indicator wherever a new image is integrated.

Work at one fixed endpoint and a single proposed L3 candidate, with earlier one-draw coins. Use the [six-row Hölder weights](../seven/energy.md#weights-and-arithmetic) in percent $4x+y+w=100$.

* Insert the centered exponential for $P_0+P_5$ at tilt $t$ in **every** comparison, including all four reserved partial-9 views. The weights sum to one.
* In the comparison of a specific A3 pair insert its two images of each of the two new rows at $u=100t/x$. Each of the sixteen images occurs just once in this allocation.
* With the relevant A3 taps fixed, integrate the older T2 sources in the earlier order for rows 9, 11, 10 and 8. These integrations keep S2 and the L2 coins fixed. The new inputs are therefore fixed, as are their partials. The new images being compared use just the retained taps. The shorter rank test uses only S1 and the needed T1 data, also fixed. The new row-8 estimate is uniform at this step.
* For rows 6 and 7 the setup directions used by the [deletion or compensation proof](../seven/setup.md) all have big address at least 256. They fix A3, S2 and the short-tree answers. All old image and partial estimates therefore apply with the new factors in place. The same fixed-input reasoning applies to the comparisons that involve only partials. After the older factors are bounded, discard other indicators and return to the marginal of the new factors.
* Now use the short tree of [the rank calculation](argument.md). On each good leaf the four new images in this comparison are uniform, with the new partials fixed. Bound the centered image moment by $M_4(u)$, and drop the rank indicator in the remaining nonnegative integral. In comparisons without images the indicator can simply be dropped. The common factor left at this endpoint is the original uniform-tape moment for the two new partials. Do **not** fix the leaf when estimating that moment. It involves a separate variation across leaves.

The image multiplier in the combined bound is $M_4(u)^{4x/100}$. The partial multiplier is the [integrated estimate](partials.md) divided by the class allowance $m$. The additional centering is $18\cdot115248$. Fresh endpoint and candidate values are integrated against their one-draw product laws before applying the ideal likelihood and nonce bounds. The class upper masses hold at every setup and the challenge band upper masses hold at each endpoint. The endpoint score is integrated only once, with no independence assumption between endpoint tests. The scalar likelihood bound is then applied separately to each joint band and class.

## Refining the regular classes

Keep the [six-row classes](../seven/energy.md) and refine classes 3 and 1, which previously charged the maximum for partial 8. On its 16-position face use the four coordinate functionals in a lane. One fixed high axis supplies the common scale. By [the scalar projection argument](../trio/images.md#weak-partials-at-one-common-endpoint) the mass that some scalar chi-square exceeds $1/8$ is bounded by
$$
 4\cdot8\,(q-1)\left(\frac{Q-1}{Q-2}\right)^4 N_{4,1}^{(16)} < 2^{-154}
$$
where the superscript denotes 16 initial collision bits. The independent lanes of that reference face have identical translated laws. A physical output is a scalar or the sum or difference of two independent scalars from different lanes, which can only reduce the score. Within each of the sixteen independent lane pairs take eight equal Hölder weights and use scalar Cauchy–Schwarz. At $s=100t/w$ the extra factor inside the side comparison is $(9/8)^8 M_1(16s)^{1/16}$. On failure use one extra branch each for classes 3 and 1 of mass at most $2^{-154}$, charging both partials 8 and 11 at the maximum. All other exceptions and reserved faces are as in the earlier argument. This yields ten endpoint cases and nineteen bands per case.

The [rational certificate](bounds.json) rounds upward. The two pre-candidate allowances are below $2^{-182}$ after the likelihood transfer and $2^{-178}$ for the endpoint charge. Their probabilities are added. The [first-success bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) and [candidate comparison](../nine/arithmetic.md#selection-and-change-of-measure) give the final joint bounds without assuming a uniform selected nonce. No independence between those events is required.

## What is still needed

At high plane $H\le1,300,000$ and binary charge $C\le49,152$ the selected cutoff leaves
$$
 24,950,000-19,830,000-1,300,000-49,152=3,770,848
$$
for the remaining 32 images and four partials. Their independent grid mean is 4,148,928. This is an accounting warning, not a lower bound on actual failure. Compared with [six rows](../seven/energy.md) the deficit against this reference grew from 102,544 to 378,080. Covering more terms does not by itself close the target. Both calculations remain available.

For the [earlier sufficient weighted comparison](../nine/eight.md#an-explicit-sufficient-condition) use the eight-row $X$, the 36 remaining terms $V$, $v_0=4,148,928$ and $M_{36}$. For every recorded band and class with its event $\mathcal A$, the needed inequality is
$$
 \mathbb E[1_{\mathcal A} e^{tX+t(V-v_0)}]
 \le 2^\ell M_{36}(ct)^{1/c}\mathbb E[1_{\mathcal A} e^{tX}].
$$
It is **unproved**. Assuming it together with the given high plane ceiling, correlation condition $F_4\le20,500,000$ and earlier admission hypotheses gives the following separate implications.

| Candidate factor | High plane ceiling | $c$ | $2^\ell$ | Bits with the earlier exhaustion allowances |
|---:|---:|---:|---:|---:|
| 26 | 1,100,000 | 1 | 1 | 152 |
| 26 | 1,000,000 | 1 | 1 | 167 |
| 26 | 950,000 | 1 | 1 | 173 |
| 26 | 950,000 | 2 | 1 | 169 |
| 26 | 900,000 | 2 | 8 | 173 |
| 4,096 | 950,000 | 1 | 1 | 166 |
| 4,096 | 900,000 | 1 | 1 | 172 |
| 4,096 | 850,000 | 2 | 1 | 173 |

Factor 26 requires the histogram class. Factor 4,096 covers L3 selection followed by L4 exhaustion, with no claim about L3 exhaustion. The next useful step is to reduce the cost in rare endpoint classes and to handle the tail columns inside rows 1 through 4. The later quotient and compression terms there depend on the same T1 words as the response. Holding them fixed while freely varying block 20 requires an additional argument.
