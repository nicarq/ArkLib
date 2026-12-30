# L3 research run on the original completeness target

The run starts at `154b85ee33dbb494a305676b00c39b29a08f4ff5` on `akita-offset-completeness`. See the [decision log](l3-fifty.tsv) and [research ledger](../research/akita-completeness/original/diagnostics/explorations/README.md).

## Work record

The user requested 50 distinct research assignments, the original law including rank deficiency, independent experiments and a committed record. Only honest response completeness was investigated. Three workers at a time received numbered methods from `a116b9aa7`, a common mathematical target and exclusive note paths. The 17 ledger batches group consecutive triples and the final pair. I filled open worker slots as they became available. Reviewers are separate from the research count.

The parent used Denseon for “concentration reduced dependent sign sums rounding completeness exact sampling” and Graphify for “exact finite probabilistic correctness by counting sign distributions under linear constraints”. Each numbered note records its own searches. Retrieval suggested vocabulary. No retrieved statement is a mathematical premise. I replayed the executable examples and checked their applicability before recording them. Similar methods are grouped in the ledger and their budgets are not added separately.

Four concurrent commits informed this comparison. They are `28de2ca5c` on the packed-array obstruction, `e59242a92` on starting means, `15e2bebf5` on sign scores and `9946ebb88` on edge-specific scores. They are separate work. I used those results in the comparison, keeping them out of my commits. My scoped changes are the numbered notes and synthesis under `diagnostics/explorations`, three standalone Python diagnostics, additions to `SignCarryScope.lean.in`, the results index and this audit. All names here refer to [the original directory](../research/akita-completeness/original). No prover, verifier, sampler, frozen definition, schedule or public API is modified.

## Evidence and boundaries

* `ca9cb0c6b` gives the incidence argument. I checked the new private declarations in a minimal import first, then in the full scope. The first miniatures needed a concrete fiberwise sum rewrite and more recursion depth. The final checks do not use a placeholder.
* `014b819da` and `2cdbbcb1f` give the projection obstruction. The signed sums in the actual rank-zero replay allow a common scalar choice of large low and middle digits within each letter. Those choices are independent across letters only in the relaxation. The trace was regenerated twice. At depth 234 the minimum energy certificate is 29253. At 235 it is 29143.
* `6588fee56` checks both sides of the polynomial degree thresholds. The numerical search is followed by exact moment and positivity checks. It gives an obstruction to a class of certificates. The actual assignment need not be expensive.
* `7c87a6064` and `de4d597d0` combine 06, 12, 30 and 31 with an ordered deletion argument. The core calculation gives a 4938/1000 cost in units of 2⁻¹⁵⁰. I changed from aggregate levels to counted edges after checking the identity of surviving alternatives. The proof uses the same charge cap in either decomposition. It does not pay for both. The numerical tests check the coefficients and reduced iteration. They do not enumerate the original core.
* The strongest combined sufficient premise uses the score and grid exclusions of `9946ebb88` **before** edge deletion. The earlier `15e2bebf5` used aggregate levels. The refinement in `de4d597d0` keeps an edge fixed across alternatives. The score and grid payment is below 47/1000 in those same units. Bounding the surviving average by 4056/2¹⁵⁰ is still open. The sign-score experiment reproduced the large discrepancy between individual and joint allowances on the dense lift. There is no estimate here of the probability of that discrepancy on surviving assignments.

## Lean verification

The verification used the fork's [original checker](../research/akita-completeness/original/check.py), reusing cached compiled prerequisites after byte comparison of all prepared local sources. I rebuilt OverflowLaw and EntropyLaw, ran the original comparator and its negative controls, checked the concatenated diagnostic scope with warnings as errors, and reran the axiom sweep. The six SHA-256 digests in `comparator.json` match. The comparator reports that the target is open. The sweep found 2854 declarations in 125 modules with zero sorry-tainted and zero nonstandard-axiom-tainted declarations. Separately, all 147 printed scope reports use only propext, Classical.choice and Quot.sound. Seven new private reports concern this run.

| Private declaration | What is checked | Inputs still needed |
|---|---|---|
| sign_list_excess | Mean excess over a nonnegative cutoff | Equal volume, bounded cost, local count and price |
| sign_list_price | Three strict numerical volume comparisons | Choice of sphere and label count |
| sign_list_budget | Integrating strict leaf payments | Remaining truncated mean |
| sign_projection_limit | Cost lower bound for finite leaf classes | Good mass and per-leaf bound on cheap labels |
| sign_moment_floor | Lower bound for a finite majorant | Matching nonnegative moments and expansion |
| sign_ordered_count | Bound on ordered deletions | Symmetry, no loops, later-neighbor bound and density |
| sign_core_budget | Strict implication into the existing sign budget | Previous payments, score bound, removed mean per edge and remaining mean |

A full fresh reproduction from the original directory uses `python3 -B check.py OUT --jobs 2` with an unused output directory and the fork's built axiom checker. The [score note](../research/akita-completeness/original/diagnostics/sign_score.md) documents the separate SignScore check. The scoring results here refer to the named revision. The Lean implications leave the stock counting, numerical projections and expected survivor estimate outside the kernel.

## Final replay and review

The task names were `l3_01` through `l3_50`, one per numbered assignment. The launch and completion messages in the conversation record the workers. The ledger records the submitted work. I used the same prescribed review model for the independent trail review and the no-comments review. The latter checked 50 Python blocks and all new source files, with zero comments removed or restored, no holds, no suppression changes and no refactoring flags. The trail reviewer flagged an attribution to the aggregate score note which I corrected to the edge revision. The earlier and revised scoring files were replayed separately from their pinned Git blobs as this checkout is shared. The two versions have four and seven private Lean reports respectively. In the revised dense replay there are 116544 raw hits and 172 disjoint high-mean pairs. These are upstream of graph selection and give no estimate of the remaining probability.

The numbered driver ran 50 checks. The new Lean scope integrates the optional score debit and sums the deletion bounds per ordered edge. Its premise for the dropped mean is separate from the Python calculation of that mean's numerical coefficient. The stock estimate remains a written deduction. The remaining mean is an open hypothesis.
