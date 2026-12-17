# L3 coefficient exhaustion before the L2 nonce search

For this [73,231-byte schedule](../refs/schedule-catalog.tsv#L94), a conditional bound on L3 coefficient exhaustion can now be computed from the **physical L2 input and its actual inner images**. Call these $S_2$ and $T_2$. The calculation averages over the supports, signs, first passing L2 draw, shared partial-opening point and fresh L3 attempts. It keeps the shared setup fixed. No prover message, challenge, parameter or retry budget changes.

The [earlier test](../upper/README.md) had a small additive cost and an unknown event depending on the response residues. The [new argument](argument.md) takes a different route through the same column table. It gives a numerical upper bound $\Lambda(S_2,T_2)$ for every prefix, possibly 1. It uses the actual fixed image energies. It does not require a rank assumption, uniform response digits or independent columns.

Let $I$ mean reaching the L2 nonce search, $J$ reaching L3 and $F$ exhausting all 4,096 L3 coefficient attempts. For each admitted root and ordinary query fixed independently of the ideal setup and prover randomness,
$$
 \Pr[J\land F]\le \mathbb E[1_I\Lambda(S_2,T_2)].
$$
The indicator extends the integrand by zero on earlier stops. This probability excludes stopping at earlier levels. The expectation on the right is **still open** for arbitrary honest roots. Later folds and other reasons the prover can stop also need separate bounds.

## What the numbers cover

The [replay](replay.sh) starts from 13 earlier prefixes on a shared reference tape. Each entry below bounds the joint event $J\land F$ at one fixed prefix. The middle column fixes the archived opening point. The last column integrates over the actual common point and covers the full downstream experiment for that prefix. Values are percentages rounded up, computed from [integer prices](results.tsv).

| Input | Given point | Fresh shared point |
|---|---:|---:|
| signed | 1.5781% | 1.6496% |
| dense | 3.6764% | 3.8288% |
| single | 0.7959% | 0.8988% |
| left | 1.1892% | 1.3321% |
| right | 1.0282% | 1.1265% |
| zero | 1.0822% | 1.1283% |
| scatter6 | 9.3034% | 9.7111% |
| scatter56 | 3.3538% | 3.8462% |
| constant | 3.3180% | 3.8956% |
| alternating | 3.3952% | 3.9979% |
| field | 3.4205% | 4.0078% |
| scatterRankOne | 3.5041% | 3.6505% |
| scatterEdge | 0.9729% | 1.1052% |

These are conservative upper bounds. The cases are diagnostic inputs with dependent early randomness. Their maximum does not bound other prefixes and their average has no population interpretation. A large upper bound alone says little about the actual failure probability.

## Where to go next

The full support calculation removes an earlier loss of about 0.069 percentage points. The second-moment estimate for column costs is now the main loss in these examples. The next step is to bound higher moments of weighted column excess while retaining the common signs. The [earlier setup calculation](../shifts/argument.md) gives a way to price selected image rows when integrating over the prefix. That step has to preserve correlations with $S_2$.

The [verification record](checks.md) separates the 21 Lean lemmas, the mathematical argument and the integer calculations.
