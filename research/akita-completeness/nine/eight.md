# The eight remaining rows

The [four-row bound](argument.md) leaves the energy $V$ of 64 inner images and eight partials from S3 rows 0 through 7. Let $H$ be the selected high plane, $C$ the binary and alignment energy, and $F_4$ the [L4 correlation statistic](../single/admission.md). The pointwise L4 test needs
$$
 X+H+C+V\le 24,950,000,\qquad F_4\le20,500,000 .
$$
At $H\le1,300,000$ and $C\le49,152$ the separate unconditional-selection cutoff for $X$ leaves $8,340,848$ for $V$. The exact uniform reference mean for 72 rings rounds up to 8,297,857.

## A failed shortcut

Even for 72 independent uniform ring outputs,
$$
 \Pr[V>8,340,848]>2^{-12}.
$$
This concerns a comparison distribution. It gives no lower bound on actual prover failure.

Use the [tilted-grid argument](../trio/residual.md) with 72 rings, $t=74/10^6$ and upper endpoint 8,420,000. Mean under the tilt is between 8,376,365 and 8,376,366, and variance at most 1,064,686,573. Subtract the two one-sided Chebyshev bounds and the removed-grid cost $72\cdot128\cdot99\cdot2^{-32}e^{3080t}$. At least 0.183393 tilted mass remains. Multiplying by the lower inverse density $Z e^{-8420000t}$, with $Z$ the full grid normalizer, yields more than 0.00039629. See [directed calculation](reference.py) and [outputs](reference.json). Thus one cannot simply reserve 8,340,848 for a separately analyzed uniform remainder at a target of $2^{-170}$.

## An explicit sufficient condition

This is a target for a future proof. In the auxiliary uniform experiment after both observable replacements, take the event $\mathcal A$ of the pre-candidate passing tests and a fixed endpoint class and challenge band in [the arithmetic](arithmetic.md). For every recorded tilt $t$ require
$$
 \mathbb E[1_{\mathcal A}\exp(tX+t(V-v_0))]
 \le 2^\ell M_{72}(ct)^{1/c}\mathbb E[1_{\mathcal A}\exp(tX)],
 \qquad v_0=72\cdot115248=8297856.
$$
One may drop further restrictions on the right if the earlier bound still applies. The condition must hold on the same weighted measure. Marginal bounds without the factor $\exp(tX)$ do not suffice. A sufficient approach for $c=2$ is to split the outputs into two groups with the indicated uniform moment comparison at $2t$ under that measure and apply Cauchy–Schwarz. The groups need not be mutually independent.

Multiply the earlier exponential bound before rounding by $2^\ell M_{72}(ct)^{1/c}$ and use $24,950,000-H_{\max}-49,152-v_0$ as the threshold. Keep the exceptional mass separate. Add the conservative retry term $(971/1000)^{4096}$ and the [high-plane test allowances](../images/argument.md) $2^{-200}+2^{-204}$. The code includes $2^{-237}$ in all rows. This covers L3 exhaustion **only on the histogram class**. In rows labeled 4,096 it is an unused allowance, and those rows concern reaching L4 and exhausting there. A high-plane test can be imposed directly instead of deduced from an earlier support condition.

| Candidate factor | High plane maximum | $c$ | Allowed factor $2^\ell$ | Covered bits | Millionths of $2^{-170}$ |
|---:|---:|---:|---:|---:|---:|
| 26 | 1,300,000 | 1 | 1 | 173 | 116,289 |
| 26 | 1,300,000 | 1 | 16 | 170 | 693,913 |
| 26 | 1,300,000 | 1 | 32 | 169 | 1,250,529 |
| 26 | 1,200,000 | 2 | 1 | 173 | 72,280 |
| 26 | 1,200,000 | 2 | 64 | 171 | 309,645 |
| 4,096 | 1,300,000 | 1 | 1 | 167 | 7,845,051 |
| 4,096 | 1,200,000 | 2 | 1 | 170 | 911,890 |

Each row is a separate implication. The [rational output](bounds.json) does not establish the hypotheses for the actual remaining rows. The probabilities of unhandled histories, of failing the high-plane or correlation conditions and of exhausting later folds still need analysis.

## Next experiment

S3 row 7 consists exactly of T2 outputs 34–97. Their sources are S2 blocks 3–9 since the image order is ten outputs per block. They precede the T1 digit segment beginning at S2 position 15,808, unlike the [earlier 70-output construction](../placement/rank.md). Reusing that rank argument verbatim would count the wrong random variables. The next task is to identify which source columns are forced by the earlier sparse placement and which carry reusable randomness from the first response. A useful answer would be either a source of random coordinates that survives the shared setup or a quantitative bound for the low-rank cases that does not need that randomness.
