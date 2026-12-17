# L3 energy with shared setup and overlapping columns

For each honest root and query fixed before ideal setup, the [first bound](argument.md) gives
$$
 \Pr[\text{reach L3 and exhaust its coefficient proposals}]
 \le \Pr[\text{reach L3 and }V>3{,}000{,}000{,}000]+0.000000796605.
$$
The [previous full test](../foldlaw/README.md) used 150,000,000. The new test also keeps the cheaper of the actual energy and 4,816 for each of the 1,008 designated image cells. For the same offers this only lowers the score. A twentyfold increase in the allowed score says nothing by itself about the ratio of failure probabilities.

The [second bound](marginals.md) removes T2 energies from the response score and assigns the 174 unpriced images to 21 bounded losses. It suffices to control their expectations separately. This avoids a simultaneous independence assumption across the 30 blocks.

| Root class | Images covered by the comparison | Images kept in response score | Blocks still needing a loss estimate |
|---|---:|---:|---:|
| Every fixed honest root | 126 | 0 | 21 |
| Tail spans the full image in both large CRT factors | 240 | 0 | 6 |
| Rank at most one in both factors with two active bands of 64 columns | 240 | 0 | 6 |
| Rank at most one, only one band active and no spanning tail | 231 | 9 | 6 |

The six blocks common to these cases are 6–9, 15 and 29. They touch the earlier nonlinear compression outputs. The [rank-one argument](marginals.md#six-unresolved-blocks-for-restricted-roots) can price a singleton and the other nine rows separately even if the complete ten-row tuple does not have a uniform law. Budget and weights vary between cases.

These are probability reductions for [the 73,231-byte direct profile](../refs/schedule-catalog.tsv#L94). Neither the protocol nor its parameters changed. They leave the honest frequency of large residual scores, the missing expectations, L4 selection and terminal costs open. There is no guarantee here for a fixed setup seed.

## What the numerical checks establish

* The low-plane comparison respects the common shift in each lane. Its second-moment upper bound drops from 266,240 to 199,680. The [independent checker](controls.py) recomputes all 969 histograms through order 38 and all 14,337 packed digit masses, then checks the exponential estimates at every allowed width.
* The [column bound](argument.md#overlapping-image-columns) permits four perfectly correlated contributions at one physical column. For their positive deviations $Z_j$ the probability of reaching L3 with $\sum_j Z_j^2>2133000000$ is below $52839/10^{12}$. The [price checks](controls.log) cover 203,445 possible integer energies for the four-slot proof and 175,342 for the five-slot proof.
* [Sixteen Lean lemmas](Prices.lean) cover the centering inequalities, group choice, overlapping charges, scalar envelope, fresh attempts, conditional exhaustion bound and separate expected losses. [The audit](axioms.log) reports only standard axioms. The lane comparison, rank and geometry applications, integer certificates, probability transfer and full application to the protocol remain a combination of written reasoning and executable tests. The ArkLib build omits this private research directory.
* In [thirteen reconstructed histories](cases.tsv), the largest score with 126 fixed replacements was 219,462,982. With the minimum rule it was 150,618,740. The largest response-only score was 101,226,755. All 21 remaining losses were zero on each replay. These are selected examples with previously inspected data. Their outcome supplies no estimate of a rare probability.

The [probe](probe.py) uses the first eligible rows by index under the earlier sufficient support rules on these particular roots. It checks the witness, input and opening-basis hashes, verifies the basis minors, and uses only the universal numbers of offered images. The no-images column retains all actual image energies. The mean126 and min126 columns compare the two substitutions on identical offers. The response column uses the 4,816 replacement on all 300 images. The low_positive column is a conservative diagnostic on the actual positive low deviations. The theorem uses the signed clipped low charges. The split loss columns use the general 44-part partition even on rank-one examples.

## Reproduction

With Lean 4.36.0 and the ArkLib Mathlib cache available, run this from the local checkout root.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
cd research/akita-completeness
bash overlap/replay.sh
~~~

The [replay](replay.sh) builds the local proofs with warnings treated as errors, regenerates the signed table, compares all [scalar prices](steps.txt), [four-slot budgets](budget.log), [marginal budgets](marginals.log) and [special partitions](partitions.log), and reconstructs the histories in a temporary directory. The earlier [rank](../foldlaw/replay.sh) and [shared-point](../excess/replay.sh) checks remain separate.

## Literature

The [Graphify record](graph.json) contains the queries, frozen snapshot, claim IDs, PDF hashes and pages. The PDFs were read and checked against their digests. Indexed links require the private service.

* [LEASH: When LaBRADOR’s Guarantees Go Astray](https://eprint.iacr.org/2026/2898), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). The discussion of filtered challenges uses conditional moments. It suggested averaging each common shift only after multiplying the site moment sequences. The Akita law and all constants here are different.
* [A Primer on Dependency in Polynomial Product: Identify, Exploit, and Trim](https://eprint.iacr.org/2026/802), [indexed page 10](http://192.168.1.112:8765/v1/papers/2026/802/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10). The polynomial product example shows how matching coordinate marginals can miss a joint norm tail. This motivated checking the limiting case where all four excesses are identical and charging their joint square deterministically.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 4](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). Its projection argument depends on the chosen tensor distribution. We found no justification for transferring that law to recycled setup entries.
* [Optimal Proximity Gaps for Subspace-Design Codes and (Random) Reed-Solomon Codes](https://eprint.iacr.org/2025/2054), [indexed page 20](http://192.168.1.112:8765/v1/papers/2025/2054/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=20). The dimension estimate uses a subspace-design hypothesis. Arbitrary honest roots have no such premise. We use the earlier rank condition on each complement instead.

## Weighted assessment

My estimate is **63/100**, up from [62/100](../foldlaw/README.md#weighted-assessment). I added one point to recursive distribution, now 14/25, for the overlap bound and the reduction to separate losses. Target and schedule remain 8/10, one fold 14/15, setup reuse 21/30, overall abort 4/15 and end-to-end verification 2/5. This is a judgment of remaining proof difficulty.

The next calculation should bound a single remaining loss with its actual local observations, starting with block 15. Its ten rows avoid the type-one columns, the test is common to all partitions, and it lies at the junction of partial openings and the T1 digits. The hard part is keeping the nonlinear contribution tied to the same setup. Any proposed bound should be checked against the two one-band and repeated-input cases before assuming that another block has the same law.
