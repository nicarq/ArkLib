# Which raw energies survive selection?

[Nonce and energy law](joint.md) · [Rows 1 and 2](rows.md) · [Sources and verification](review.md)

The [73,231-byte profile](../refs.md) is unchanged. The new estimates cover an honest example with genuine rejection and both partial openings on a larger sparse family. The general completeness question in [Akita, Appendix K](https://eprint.iacr.org/2026/1983.pdf#page=171) remains open.

The experiment has one group, one chunk, direct folds, a fixed root before setup, zero initial ordinary point, shared ideal scalar setup and fresh ideal labels. Use coefficient admission through L3, the scheduled support distribution and at most 4,096 nonce attempts. Energies are weighted as in the [preceding analysis](../rawjoint/argument.md). $W$ denotes the unwrapped L3 response energy, $U,H$ its low and high base-32 planes entering L4. Row $i$ contributes eight image energies totaling $T_i$ and one partial opening energy $P_i$. All row indices start at zero.

## What rejection changes

On a [reconstructed 14-entry prefix](joint.md#a-reachable-prefix-with-positive-rejection), exactly 96 of $2^{129}$ masks for the decisive row fail. The same masks fail at 70 repeated positions. Adding the marginal probabilities overcounts the failure rate by a factor of 70. Every rejected proposal has $W\ge1397414900$. Put $r=3/2^{124}$. For any $t$ below that cutoff,
$$
 \Pr(W_{\rm selected}>t\mid\text{a response was obtained})=
 \frac{\Pr(W>t)-r}{1-r}.
$$
Even after selection the chance of exceeding 1.1 billion is between $2^{-62}$ and $2^{-25}$ given that prefix. This forces $H>915000$, yet the **entire** L4 input has energy at most 13,805,888 for every passing response. Under the [filtered sampler assumptions](../single/admission.md) the probability of exhaustion at either L3 or L4 given the earlier prefix is below $2^{-3494}$. This particular setup prescription has mass below $2^{-57390}$. No deployed seed was constructed.

For general S3 inputs [opposite sign pairing](joint.md#pairing-opposite-signs) separates outright rejection from cases where one orientation passes at the same energy. On the [six-block example](../rawjoint/layout.json), twice the first-pass mass with $H>850000$ plus the mass with $W>996000000$ where both orientations fail exceeds 1.8762%. The split remains unknown. [Scalar-restricted quadratic moments](joint.md#computing-restricted-moments-without-independent-output-assumptions) give a way to compute the interaction for fixed supports. The implementation is checked on small systems.

## What the last two partial openings cost

On the [56-entry family](../placement/argument.md#honest-inputs) under [either placement condition](../seven/setup.md), 53 and 80 low digits at complete triples suffice for separate affine spans. The two tests together fail on joint mass below $2^{-223}$ after setup transfer. At any fixed passing source, the [new harmonic estimate](rows.md#a-trigonometric-majorant-on-the-prime-field) controls the shared fresh endpoint. No independence between rows is assumed.

| Threshold for $P_1+P_2$ | Group projection alone | New upper probability |
|---:|---:|---:|
| 400,000 | $2^{-16}$ | $2^{-25}$ |
| 500,000 | $2^{-37}$ | $2^{-57}$ |

The [integrated calculation](rows.md#keeping-the-earlier-images-while-charging-the-two-partials) includes the new partials with the old ten image rows. Its joint exceptional mass with L3 selection is below $2^{-171}$. It gives
$$
 U+H+\sum_{i\ne1,2}T_i+\sum_iP_i\le22630000+.000989W.
$$
Only sixteen images remain in this estimate. The shared endpoint, earlier selection effects and candidate count are included.

## Charging image dependence

For a second calculation, let $D$ be the [sum of omitted coordinate weights](rows.md#a-second-calculation-charging-the-actual-image-rank) when taking independent scalar outputs for the six Z2-fed image rows on the pre-A2 setup fibers, one output pair at a time. This is a quantity in the analysis. No rank data enters the proof. The joint exceptional mass with L3 selection is below $2^{-173}$ for
$$
 U+H+\sum_i(T_i+P_i)\le24520000+.000989W+1025.5D.
$$
At $D=0$ that pays the binary suffix through $W=385083923$. Under the stated L4 conditions including the correlation ceiling $F_4\le20500000$, the retry charge leaves 172 bits. A smaller intercept of 24,500,000 still leaves **170 bits through $W=405306370$**. These statements bound joint masses of paths satisfying the tests, selecting a response and exhausting at L4. They give no estimate on the probability of failing the tests.

| Raw-energy ceiling at $D=0$ | Certified bits including L4 retries | Available intercept |
|---:|---:|---:|
| 385,083,923 | 172 | 24,520,000 |
| 405,306,370 | 170 | 24,500,000 |
| 500,000,000 | 155 | 24,406,348 |
| 752,500,000 | 117 | 24,156,625 |
| 860,311,425 | 101 | 24,050,000 |
| 996,000,000 | 80 | 23,915,804 |
| 1,100,000,000 | 65 | 23,812,948 |

The earlier 860,311,425 cutoff used a [stronger unproved moment comparison](../rawjoint/joint.md#integrating-the-two-planes-alongside-ten-rows). Even exact image rank in the new argument would leave **584,196** to save at $W=996000000$ relative to the 170-bit intercept, or **604,196** relative to the 172-bit intercept. Those gaps measure this certificate's losses. They give no lower bound on actual failure.

## Next calculation

Prioritize the mass of simultaneous opposite excursions on the six-block example. Compute the sign-reversed two-sided rejection contribution using the joint moments for directions $u_i-u_j$, grouping identical and antipodal columns before summing. For the L4 budget, the next useful gain would come from integrating partials against fewer exposed formal-product coordinates or from a sharper L4 admission bound at the observed correlations. A proof of full image rank alone would leave the large-$W$ deficit. The distribution of $D$, uncovered setup histories, arbitrary honest roots, other schedules and later folds remain open.
