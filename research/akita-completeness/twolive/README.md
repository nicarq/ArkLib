# Two surviving signs in the six windows

Keep the [fixed honest request and shared setup](../reverse/README.md#tests-before-observing-the-target). Each of the 36 positions in blocks 23–28 has earlier interior ranks $f,g$ after observing the local T0 labels z. Write $a=\max(f,g)$. After the active multiplier entries K are also observed, denote the two whole-product ranks by $(s,t)$. Match f with s, and g with t. For each sign let P span L, the T0 observation space, and the product rows. Write m for the largest number of live interiors whose addresses have full projection from $P\cap Z_K$ on **both** signs. We have $m\ge a$ by [the sibling comparison](../projections/groups.md#every-basis-and-every-extension).

**All two-sign cases now have a comparison** outside the exceptions in [the joint charge](../interiors/price.md). A low rank can occur. What the argument excludes is a missed comparison on the indicated observations after all tests have been applied.

## Counting through the final column

[Starting rank at least five](../interiors/starting.md) and [high bands](../lateone/circuits.md) have earlier comparisons. Every other two-sign case has a sign of rank one or two. This includes $(3,1)$ up to exchange. If a line on this sign moves fewer than three whole products use the [one-sign line comparisons](../interiors/quotients.md#nonmonomial-triples-on-one-sign). Otherwise use two sweeps.

1. [The exterior sweep](../lateone/exterior.md) counts T0 labels with at least one slot outside the 64-column band. Their rank exceeds the exterior column rank by at most the surviving sign rank minus one.
2. [The interior sweep](../lateone/dense.md) counts all labels left. For a row that can vary alone, [two changes](sibling.md) give a known space containing it, or a comparison. Modulo these spaces each remaining row depends on the others. A new independent label forces distinct column pivots, including extra pivots where several earlier labels still overlap. A miss needs more independent labels than its pivots allow. The proof works even at $m=a$.

[Thirteen Lean checks](../lateone/dense_axioms.log) cover the integer argument under the stated component and run hypotheses. Two independent calculations check the physical grid and the bound for every phase. No observation is made on a new setup. Tests requiring the raw law omit subsequent selection conditions before averaging.

## Earlier reductions

Before the two sweeps, the following restrictions held up to exchanging signs.

| Ranks $(s,t)$ | What remains necessary | Main comparisons |
|---|---|---|
| $(1,1)$ | $f,g\ge2$, $a<m\le6$ and at least three interior movers on each sign | [Minimum projections](minimum.md), [marked rows](marked.md), [two moving interiors](twoedge.md), [earlier rank one](doubles.md) |
| $(2,1)$ | $f\ge3$, $g\ge2$ | [The retained rank](../lateone/retained.md) and [the smaller sign](../lateone/smaller.md) |
| $(2,2)$ | $f,g\ge3$ | [The retained rank](../lateone/retained.md) |

The [high-band argument](../lateone/circuits.md) works even when the multiplier of one varying row relative to another depends on z. The [three-pair count](../lateone/threepair.md) covers $(3,1)$ in the low bands. All starting ranks of at least five have the [earlier comparison](../interiors/starting.md). [Zero rank](../projections/README.md) and [a single surviving sign](../lateone/README.md) are covered separately.

## When only a basis projects fully

First take $(1,1)$ and $m=a$. Each sign needs at least three interior movers, or two with both endpoints. If both move the same two, use [the joint endpoint estimate](../interiors/two.md). The remaining sets have at least three distinct movers in their union.

1. [The basis and endpoint argument](minimum.md) excludes $a=1$ and requires a four-position endpoint extension. [The anchor count](positive.md) excludes a positive endpoint increment on a sign of rank a.
2. At zero increment on the chosen sign, [the same count](shallow.md) forces at least three marked coloops. The low-mark cases use [three common interiors](cohort.md) or [two interior movers](twoedge.md). The latter uses the smaller observation only when there are no duplicate interior classes.
3. With three or more marked coloops, duplicate interior classes are stationary on both signs. [The opposite-sign test](marked.md) and its [two-mover extension](twoedge.md#three-or-more-marked-coloops) exclude the remaining cases. Each uses the rank on the sign being tested. The final layouts fail because of the cuts of the eleven-slot labels.
4. For $m>a$ with an earlier rank one, use [the pair count](doubles.md) at $m=2$ and [the count for three or more](../lateone/smaller.md#three-or-more-projected-interiors) otherwise.

The proofs use [the weighted path for a pair](projective.md). A separate [two-lift calculation](sibling.md) shows why an interior with no companions must stop moving even when only one earlier sign can vary it. Its fourth-power inequality is proved in [Lean](TwoChanges.lean). The geometric arguments and scalar estimates use written proofs and executable checks.

## Additional projected interiors

For $(1,1)$ and $m>a$ the following tests reduce the count further.

* If either sign moves just two interiors, use [the joint endpoint comparison](../interiors/two.md) when both move the same two. In every other case [the two different sets](fourmoves.md) lead to an impossible count. The count checks both maximal sets and smaller sets through the same moving row.
* [Seven projected interiors](extra_cases/seven.md) fail on a single tested rank-one sign with at least three interior movers and earlier rank below seven. The two calculations agree on 7,389,360 profiles.
* With [six projected interiors](extra_cases/six.md) the earlier ranks must both be at least three. [Earlier rank five](extra_cases/five/rankfive.md) fails by the [rank growth test](extra_cases/five/growth.md) and the [opposite sign](extra_cases/five/opposite.md). Thus each earlier rank is three or four. When there is an endpoint gain, both earlier ranks must be four and the endpoint-only intersections have dimension eight on both signs. With no gain both supported dimensions are below 56.

These tests alone still permit $m=3,4,5$ and some $m=6$ configurations. The two sweeps above cover all of them. Their [additional charges](../interiors/price.md) concern exceptions to the comparisons.

## Reproduction

Run from the research directory with Python 3.10 or later, C++17, Lean 4.36.0 and the ArkLib Mathlib packages. The scripts build temporary executables and compare both the main and control outputs with the recorded counts.

~~~sh
bash lateone/check_dense.sh
bash lateone/check_higher.sh
bash lateone/check_threepair.sh
bash lateone/check_retained.sh
bash twolive/check.sh
bash twolive/check_fourmoves.sh
bash twolive/extra_cases/check.sh
~~~

The $s=t=1$ counts include 52,297,056 trials with two moving interiors on the tested sign, plus 517,378,512 using at least three. The retained-rank check covers 8,552 class patterns and expands 184,296 live masks after its initial tests. The setup law, selection rule and [73,231-byte plan](../refs/schedule-catalog.tsv#L94) are unchanged.
