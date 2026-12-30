# Evaluating the remaining count at any rank

Fix the original direct tables in [the certificate](residual.md#how-much-of-the-joint-mask-law-is-needed)
with s = 1167, T = 499200000000. Keep the coverage predicate
and q₀ unchanged. On the required histories D of [(50)](band_fit.md#which-histories-need-a-graph)
the cost can be expressed using just ten column sums per row.
Both the observation time and which histories are counted
matter. This calculation permits choices on the completed
history, as in `equation_eighteen_of_joint_count`.

## Why ten tests suffice

For each row i write vⱼ(x) = Wⱼ(x) on omitted columns, including
i itself, and vⱼ(x) = Wⱼ(min(x,1167−x)) on neighbors. Use the
following ten values of x.

    X = {584,…,588} ∪ {1163,…,1167}.

For a graph with no self edges, requiring (25) for all i on X
is equivalent to the original full set of inequalities.
Nonempty neighbor sets are still required.

First, each j is omitted from its own row. Testing that row at
1167 implies Wⱼ(1167) ≤ T by nonnegativity. Thus the offset
z = ceil(gⱼ/50) in Wⱼ is at most 1697 in direct12 and 1698
in direct11. The bound uses the actual saturation convention.
For x through 583, every summand is bounded by its value at
584 by monotonicity.

For each remaining x from 589 to 1162 let c = T/512 = 975000000.
There are common nonnegative A and B depending only on x with

    vⱼ(x)−c ≤ A(vⱼ(584)−c) + B(vⱼ(1167)−c).

The [integer calculation](band_rows.py) covers both tables,
each allowed offset and both choices of neighbor status.
At scale 58300 take the numerator of B to be 100(x−584)
plus the following adjustment, zero when unlisted.

| x | 589 | 590 | 1158 | 1159 | 1160 | 1161 | 1162 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Adjustment | 40 | 10 | 35 | 74 | 113 | 143 | 175 |

For the numerator of A intersect [0,58300] with the integer
half lines given by each displayed inequality, using ceiling
division for a positive coefficient and floor division for
a negative one. None is zero. All 574 intersections are
nonempty. This checks 3899756 inequalities with no numerical
tolerance. Summation proves the assertion because 512 c = T.
[Lean](BandScope.lean.in) checks this implication in
`ten_tests`. The instantiation by integer tables is external.
No minimality of ten is asserted.

## An explicit count between two computable bounds

Use y = 1167−x for x in X. Set

    Δⱼ(x) = Wⱼ(x)−Wⱼ(y),
    C(x) = T−∑ⱼ Wⱼ(y),
    Sᵢ = {j ≠ i | Rᵢ + Rⱼ ≥ 58302}.

All Δⱼ are nonnegative. Enabling a non-hit can only improve
a row test and costs zero in the infimum. Include all of
them. Starting with all hits omitted, the remaining cost mᵢ
is the minimum size of a subset F of Sᵢ to enable, satisfying

    ∑_{j∈F} Δⱼ(x) ≥ Δᵢ(x) + ∑_{j∈Sᵢ} Δⱼ(x) − C(x)    for x in X.

If |Sᵢ| = 511 also require |F| ≥ 1. There is always a feasible
choice on D because the old complete graph is feasible there
whenever any graph is. Thus the following is exactly the least
possible strict-budget test for these W, T, D and the original
band layout, allowing the graph to depend on the history.

    E [1_D ∑ᵢ mᵢ] < 2⁻¹³⁸.                                      (51)

In particular, `counted_rows` and `equation_eighteen_of_joint_count`
show how an upper bound on the count suffices with the original
(33) and certificate hypotheses. [The boundary case of (49)](band_fit.md#proof-and-endpoint)
still applies to a non-strict bound. No mean for another
choice of D may be substituted without proving domination.

For one x, the smallest size kᵢ(x) is the length of the shortest
prefix of hits in decreasing Δⱼ(x) that meets the inequality.
An exchange of a smaller increment for a larger one proves
this. Take the maximum of those sizes and the nonemptiness
requirement as a lower bound Lᵢ. For an upper bound Uᵢ take
the union of the prefixes, skipping tests already met by the
current union. Add one hit if necessary for nonemptiness.
This gives

    Lᵢ ≤ mᵢ ≤ Uᵢ ≤ 10 Lᵢ.

In fact, each prefix has length ≤ Lᵢ, and the extra hit is
needed only when the union was empty. If lower and upper
coincide the minimum is certified without searching subsets.
Even without coincidence this loses at most log₂(10) bits.
There is no independence or rank condition.

## Tests on the physical layout

The [replay](band_rows.py) computes both bounds and verifies
each constructed row against **all 1168** original x values,
independently of the ten-test shortcut. The middle columns
give the number of raw hits if a certificate is required on
that history. A complete graph counts both directions.

| Trace | ∑ Wⱼ(rⱼ) | Complete | Lower | Upper |
|---|---:|---:|---:|---:|
| [Counted pair](band_pair.md) | 2442494287 | 2 | 0 | 0 |
| [Rank zero](residual_tape.py) | 74456903317 | 0 | 0 | 0 |
| [Dense](dense.py) | 290099463690 | 245708 | 108335 | 108335 |
| [Shift](shift_replay.py) | 170127810 | 0 | 0 | 0 |

All four pass the price test. They therefore contribute zero
to (51) by the original implication D ⇒ direct miss. The
dense example illustrates why adapting only the graph can
still leave a large charge if the gate is dropped. There is
no probability lower bound from these individual replays.

As a control take the offsets 507 for j < 237 and 506 elsewhere,
and energies 29151 on the first three columns and 29150 on
the rest. This is a table test with no assertion of stock
attainability. Omitting all three in one of their rows costs
89000093324 at x = 1167 but 499213585299 at x = 584. The
complete graph passes (25). All six hits are necessary.
Testing only the last endpoint would incorrectly return zero.

## Remaining statistical problem

The graph and moment minimizations no longer require a choice
of fitted rates or a presumed source rank. The hard estimate
is the **simultaneous** occurrence of a residual bill and large
row counts under the actual prior. Use the deterministic upper
count on price misses and retain the actual gate wherever
the miss alone overestimates its mass. In particular, separate
by dyadic ranges of the upper count, then bound the joint
mass of the gate and each range using the same earlier
observation and fresh L₂ proposal. Charge the sum once.
The [enabled-pair example](band_edges.md) rules out dropping
the price condition for the usual graph. It leaves (51)
open. No unrestricted L3 or downstream estimate is claimed.
