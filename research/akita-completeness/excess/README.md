# L2 partial openings at one shared point

[Weighted progress](progress.md) · [Separate image and response budgets](separation.md) · [Proof and scope](argument.md) · [Exact bounds](bounds.tsv) · [Replayed examples](results.tsv) · [Lean audit](axioms.log) · [Graphify search](graph.json) · [Reproduction log](replay.log)

The [direct fp32 schedule](../witness/input/fp32_dense.aks) remains at [**73,231 bytes**](../refs/schedule-catalog.tsv#L94). No messages, challenges, nonces or parameters change. The analysis removes the realized energies of all 240 L2 partial-opening cells from the [general L3 column test](../columns/README.md). This is a bound on one failure event. The full recursive completeness question is open.

## Result

Use the [ideal experiment](../exterior/argument.md#experiment) for a fixed honest root and ordinary query chosen independently of setup and prover coins. The 30 blocks use **one** fresh uniform ten-coordinate position point in $\mathbb F_{q^4}$, $q=2^{32}-99$. Earlier setup words may be reused. No full-rank condition is imposed on the root or the blocks. Let $J$ mean reaching L3.

Before seeing that point, classify each block's coordinates into an independent projection, coordinates that cannot change, and the remaining coordinates. Price the first at the uniform digit mean square, the second exactly and the third at the maximum. The [rule](argument.md#charges-before-the-point) gives 240 numbers computed from the L2 input. Replacing just the corresponding cells in the earlier general test gives column totals $B'_j$. Set $y_j=(B'_j-b_j)_+$ with $b_j=49000$ for $j<80$ and $44500$ otherwise. Define
$$
 W'=\sum_{j<512}y_j^2,\qquad
 V=5\sum_{j<240}y_j^2+2\sum_{240\le j<512}y_j^2 .
$$
Then
$$
 \Pr[J\land\text{L3 coefficient exhaustion}]
 \le \Pr[J\land V>980000000]+2^{-20}.
$$
One can also [intersect the residual event](argument.md#return-to-the-l3-test) with failure of the earlier general column test at the same additive cost.

The simpler test $W'\le196000000$ implies $V\le980000000$. The weighted test allows more excess in the 272 columns with no partial openings. The earlier result still applies on its own. Its cutoff of one billion refers to a different score.

The new ingredient is a uniform bound on the excess from the shared point. For each fixed input, the probability that the 240 centered, projected digit energies have sum of squares above $21000^2$ is below $2^{-21}$. A [character estimate](argument.md#the-shared-point) controls moment tests on each block. A convexity argument then permits arbitrary dependence across blocks and with the rest of the witness. The point itself has only ten extension-field coordinates, so full independent sampling of all 30 openings would be unjustified.

## Checks and next question

| History | Projected coordinates | Constant | Capped | $W'$ | $V$ |
|---|---:|---:|---:|---:|---:|
| Single | 1,400 | 2,280 | 160 | 0 | 0 |
| Left | 1,544 | 2,122 | 174 | 4,611,401 | 23,057,005 |
| Scatter 6 | 3,168 | 672 | 0 | 3,958,989 | 17,965,485 |
| Constant | 3,840 | 0 | 0 | 71,510,785 | 243,868,331 |
| Alternating | 3,840 | 0 | 0 | 71,340,652 | 268,006,418 |

All [eleven histories](results.tsv) pass both tests. The largest $V$ uses 27.35% of its budget. The left history shows a cost of conservatively pricing dependent coordinates. Its previous score was zero. These are algebraic checks on saved histories, with no statistical claim about other witnesses.

The unresolved term is the probability of reaching a large $V$. It still includes the actual middle and high response digits, uncovered low digits, 210 setup images and the structural charges determined by the L2 input. In particular those charges can grow when many coordinates vary together. The [two-budget test](separation.md) permits separate probability bounds for image energy and the remaining response terms under the original setup and first-passing nonce selection. Neither tail probability has been bounded for all roots.

Run `bash research/akita-completeness/excess/replay.sh` from the local ArkLib checkout with a populated Lake cache. It builds [sixteen Lean lemmas](Openings.lean), checks their axiom lists, recomputes the spectral and moment bounds, and verifies projection certificates and energies on the saved histories. The proof connecting these pieces is written mathematics. The entire result has yet to be checked in Lean.
