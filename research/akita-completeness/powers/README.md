# Fourth moments for the L3 coefficient check

On the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94) the largest upper bound across the same 13 earlier inputs fell from **9.7111% to 2.6439%**. Every input improved. The proof format, parameters, nonce limits and prover are unchanged. The calculation is entirely offline.

## What the bound means

Fix an honest root and ordinary query independently of the ideal setup and coins. At a reached prefix just before the L2 nonce search, let $S_2$ be the physical witness and $T_2$ its actual inner images under the reused setup. The [calculation](argument.md) bounds the conditional probability of **reaching L3 and exhausting all 4,096 L3 coefficient attempts**. It integrates over the L2 mask supports, the same signs across rows, first passing selection, the shared opening point and the L3 attempts. It imposes no rank or independence condition on the witness entries.

For any prefix the certificate gives an upper bound $\Lambda_4(S_2,T_2)$, which can be 1. An earlier bound can also be retained when it is stronger. Writing $I$ for reaching the L2 search, the unresolved quantity for each admitted root is
$$
 \mathbb E[1_I\min(\Lambda_4(S_2,T_2),\Lambda(S_2,T_2))].
$$
Here $\Lambda$ is the [earlier bound](../residue/README.md). Both bounds use the same downstream experiment. A uniform estimate of this expectation and bounds on other stopping events and subsequent folds are still needed for completeness.

## Comparison

These are upper bounds at fixed earlier prefixes on a shared reference tape. They are rounded upward in parts per million and shown here as percentages. Neither the maximum nor an average of these values estimates failure across all honest roots.

| Saved input | [Earlier bound](../residue/results.tsv) | [New bound](results.tsv) |
|---|---:|---:|
| signed | 1.6496% | 0.3448% |
| dense | 3.8288% | 1.1351% |
| single | 0.8988% | 0.0933% |
| left | 1.3321% | 0.2292% |
| right | 1.1265% | 0.1732% |
| zero | 1.1283% | 0.1944% |
| scatter6 | 9.7111% | 2.6439% |
| scatter56 | 3.8462% | 2.2945% |
| constant | 3.8956% | 2.4075% |
| alternating | 3.9979% | 2.4759% |
| field | 4.0078% | 2.4896% |
| scatterRankOne | 3.6505% | 1.1361% |
| scatterEdge | 1.1052% | 0.1640% |

## Why it improved

* The raw response energy is quadratic in the signs. Only three kinds of even edge patterns survive its fourth-moment expansion. Exact inclusion probabilities for up to four selected shifts suffice.
* For the low digits, a parity calculation counts how often combinations of up to four rows have weak cancellation. It retains coincidences and shifts shared by the two cells.
* For the middle digits, two Fourier contributions have a useful sign. Keeping that sign and treating the third harmonic separately reduces the largest losses on the six-block input.
* A separate second and fourth power in each column bound allows the proof to use all three improvements together. The shared opening is included through its moments before selection.

The [verification record](checks.md) lists the 14 Lean lemmas, independent arithmetic checks, limitations and Graphify sources. The [replay](replay.sh) rebuilds the certificates. The full probability statement still uses a written derivation.

## Next target

The five inputs with the largest bounds rely on the middle-digit second moment in most columns. The main remaining opportunity in this calculation is a fourth moment for that plane. Its lowest frequencies are much less attenuated than those of the low digit. A useful bound needs to preserve the signed first harmonic through products of four rows. Separately, the earlier setup calculation must control the distribution of prefix costs without treating reused setup observations as fresh.
