# Exact counts for one L3 support

Every method in [d.py](d.py) returns 256, 169, 132, 84, 157, 0, 4 and
12 passes in [panel order](design.md). Run `python -B d.py` with NumPy.
The script checks the answers against direct enumeration. Each counter
gets only the matrix and the interval. No method assumes independent
sites, full rank or a positive admission probability.

**The useful distinction is when a search can stop.** On sparse,
splitting disconnected signs after retiring safe rows cuts recursive
calls from 139 to 27. On dense both traversals take 143 calls. The
relative sign search takes all 511 nodes of the full binary tree on
dense. Even the zero answer can require substantial work. On regular,
dense and edge every sign choice has a different joint image. Any
method retaining each image separately loses all compression there.

The last number series on each output line measures one operation or
one table size per case. Peaks count entries in a single named table
or layer. They exclude temporary copies, auxiliary caches and entry
widths. Calls include leaves. Counts in different units cannot rank
runtime or memory. The implementations target only the small panel.

## What gets combined

| ID | Counting rule and cost |
| --- | --- |
| d01 | Convolve point masses at the two column increments. Add multiplicities on equal images. Translating by either increment preserves distinctness, so the last layer has peak size. |
| d02 | For m equal columns up to sign, k positives give the multiplier 2k−m with multiplicity choose(m,k). Use d04 on the remaining groups. This sums every orbit of the type used in a06. |
| d03 | Tabulate each row's suffix sums. Keep only allowed sums and pull them back through each next sign. Equal tuples at the same depth accept exactly the same suffixes, even if their prefixes differ. The metric counts cached tuples and includes empty tests. |
| d04 | The sum of absolute remaining coefficients gives each row's radius. A disjoint interval rejects the whole branch. Containment for all rows accepts it. Otherwise branch on one sign. |
| d05 | Split first by the number k of positives. Twice the sum of the k smallest or largest remaining coefficients minus the row sum gives the extrema. A contained layer contributes choose(n,k) for n remaining signs. |
| d06 | Split on the product of two signs. Replace the columns by their sum or difference times one free sign. This bijection allows early acceptance when cancellation reduces the remaining radii. |
| d07 | Safe rows can never reconnect signs. Multiply counts on separate components of the remaining incidence graph. This extends a12 by recursing inside large components. |
| d08 | Split signs in half. For each left sum, intersect right assignment masks obtained by differencing two sorted prefixes per site. Each intersection touches a bitmap of half-cube length. |
| d09 | Check Cartesian products of half clouds by adding coordinate extrema. Accept or reject entire rectangles as in d04. Otherwise split the larger cloud at the median along its widest coordinate. This refines the product test in a13. |
| d10 | Sum outer products indexed by each distinct right value at a site. Multiply site indicators entrywise by pairing factors. Eliminate dependent columns and rows over the field of 257 elements after each product. The final count lies in [0,256], so its residue suffices. Width before reduction reaches 225 on dense despite only 16 choices per half. |
| d11 | Subtract each forbidden cube from a disjoint list. Split a surviving piece by the first literal that disagrees with the forbidden pattern. |
| d12 | Multiply by one minus each forbidden cube indicator. Combine signed coefficients on equal intersections and drop conflicts. The dense case peaks at 1,133 terms despite having only 256 assignments. |
| d13 | Cache simplified sets of forbidden patterns with the remaining sign count. A forbidden singleton forces its opposite. Otherwise split on a literal and delete impossible patterns. |
| d14 | Compile each row into a binary decision diagram by partial sum. Merge equal children and intern equal branching nodes. Conjoin row roots by matching their earliest variables. Skipped variables contribute powers of two. The metric counts all nonterminal nodes ever interned. |
| d15 | Start each row at minus its radius. Add twice each magnitude on its favorable sign plane. Binary carries and comparisons operate on all assignments at once. Each plane addition still acts on 256 bits. |
| d16 | Expand a row indicator in sign products by recursively taking sums and differences of cofactors. Multiply by symmetric difference of supports. Coefficients carry a factor of 256, removed once per multiplication. The scaled constant term counts passes. |
| d17 | Expand in positive sign indicators by taking the negative cofactor and the cofactor difference. Products use union of supports. Each term contributes its coefficient times the number of free assignments. As in d16 the metric counts coefficient pairs multiplied. |
| d18 | Concatenate the two cofactor lists of passing intervals in lexicographic order. Merge touching runs and intersect lists across rows. Count runs in each full row or running intersection. |
| d19 | Collect all forbidden-pattern factors incident to one sign. Multiply and sum over that sign, leaving a weighted factor on its neighbors. Output tables reach 128 entries in every case after sparse. |
| d20 | Form the Boolean admission polynomial over the two-element field. Split high degree terms by fixing a sign. For a quadratic remainder xy + xu + yv + w, summing its sign character over x,y gives twice the character of uv + w. Subtract the final character sum from 256 and halve. A single call on dense follows expansion of the zero polynomial. |
| d21 | Remove safe oriented inequalities. Reflect and sort remaining columns by their coefficient and gap profiles. Sort and deduplicate constraints. Equal resulting systems have equal counts by a signed permutation. Tied profiles can miss equivalences. The metric counts cached keys, including terminal keys. |
| d22 | With row gcd g, the sum equals the all-negative baseline plus 2g times a weighted bit sum. A single allowed residue modulo 4g forces a parity equation. Eliminate these equations and reject contradictions. Count by rank only if every lift of each allowed residue within the row extrema passes. Otherwise split a sign and repeat. |

For d11, d12, d13, d19 and d20, orient each side as a one-sided
violation. Start from the worst contribution of every free sign.
Fixing a favorable sign adds twice its magnitude. Stop at the first
strict excess in decreasing magnitude order. Removing even the smallest
fixed contribution loses the excess, so each recorded pattern is
minimal for that side. Every violation contains one such pattern.
Generating this common input can already cost exponentially many steps.
The five counters measure their work after generation.

The abstracts of [PBCount](https://arxiv.org/abs/2312.12341) and
[the top-down study](https://arxiv.org/abs/2506.05232) suggested testing
row compilation separately from residual search. On edge d14 interns
606 nodes across its intermediate diagrams and d21 caches 71 systems.
One system can store many rows. This comparison gives no speed claim.
The local ePrint searches supplied no needed premise.

## What to try at full size

Measure d21 at shallow depths on a real fixed support. Count distinct
surviving keys and active constraints per key. Compare with d04 on the
same prefixes. If every prefix survives and has a different key, the
quotient saves no nodes at that depth. Full column rank alone can
rule out image merging in d01, but it cannot rule out equal residual
acceptance predicates. All 22 algorithms retain exponential worst cases.

[Stock.three and Stock.response](../../StockSource.lean) and
[Stock.masks, Stock.laterMask and Stock.admits](../../StockSampler.lean)
give 12 blocks, 31 sign bits each, and 65,536 tests in [−528,495].
Condition on the actual upper bits of every draw. At level three the
sampler skips the later filter. Preserve unused sign bits as free
choices if the support has fewer distinct positions. Average the
conditional fractions over the true support law before applying the
shortfall to [Stock.admission](../../Challenge.lean).
[Retained.third_bound](../../RetainedBudget.lean) still needs
`firstThree f r shortfall ≤ 2.5792 / 2^136` on original histories.
This experiment establishes neither that inequality nor the other
hypotheses of `Retained.challenge_of_estimates`.
