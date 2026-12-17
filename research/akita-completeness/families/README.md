# Averaging all 300 images on three dense inputs

The largest conditional upper bound for **reaching L3 and exhausting all 4,096 coefficient attempts there** is **0.9047%** on three saved observations. The [73,231-byte schedule](../refs/schedule-catalog.tsv#L94) is unchanged. The calculation includes the L2 proposal search, first-passing selection, shared opening point and L3 retries. It treats the repeated setup addresses as the same random variables throughout.

The [previous calculation](../variance/README.md) kept 120 of the 300 T2 images fixed in each of these cases. The [new setup calculation](setup.md) integrates all 300. In particular, the final price table can be computed from the earlier input without knowing any T2 image value. The result is conditional on the specified earlier observations and the ideal sampling model.

| Saved input | [Earlier, 180 images averaged](../variance/results.tsv) | [All images, second moments](prices.tsv) | [Fourth moments](marginals.tsv) | [Eighth moments](marginals.tsv) |
|---|---:|---:|---:|---:|
| field | 0.9106% | 0.9194% | 0.9622% | **0.9047%** |
| constant | 0.8987% | 0.9130% | 0.9521% | **0.8987%** |
| alternating | 0.8909% | 0.9161% | 0.9566% | **0.9017%** |

The first column uses a finer observation and different price choices. The last three columns share the new observation. The fourth- and eighth-moment calculations permit arbitrary dependence between the 64 groups of eight digit columns. All entries round upward to one part per million. These cases share a reference tape and helped shape the calculation.

## What changed

* **The setup can vary in many ways without changing the earlier folds.** After fixing the earlier products, 289 representative images can vary independently on the tested solution sets. The other 11 have opposite increments to a representative in a different group. This preserves uniformity within each group. The earlier products and all 300 changes were checked by replay.
* **Only one group at a time needs a distribution estimate.** The [new moment inequality](argument.md#proof-of-the-inequality) controls a random ratio even when its denominator approaches or crosses zero. It applies to arbitrary dependence between groups. It permits a different center for each earlier history.
* **Approximate group laws also suffice.** A [coupling argument](argument.md#allowing-imperfect-group-laws) adds the sum of the 64 marginal total variation distances to the probability bound. With the same reference costs as these cases, 953 parts per million of total discrepancy would still fit the 1% diagnostic. The discrepancy on the tested fibers is zero.

## Where the proof stands

For each arbitrary honest root and query, it remains to control the distribution of the earlier input and the quality of its group laws after earlier selection. The [two routes](argument.md#what-would-suffice-across-all-earlier-folds) are a bound on six normalized statistics under the reached law or an average of the conditional estimates including any failed tests. In particular, these three cases give no frequency estimate for the cancellation identities on other inputs. A group with a deterministic zero image may need that image priced separately.

The 1% target is an analysis diagnostic. The full completeness premise in [Akita, Appendix K](https://opencryptology.org/2026/1983/text) remains open, including L4 and the other stopping conditions. [Verification and sources](checks.md) describe which steps are proved in Lean and how to reproduce the calculations.
