# Two earlier products control the low digits

Keep the stock prior, payment event D, minimum directed count M
and price test [(56)](joint_masks.md#the-price-test). Use the cap
A below in (56) and call the passing set C₂. For every request,

    E[1_D M] ≤ 2⁻¹⁴⁸ + E[1_{D outside C₂} M].                   (57)

This removes the C₂ contribution to [(51)](band_rows.md),
hence to the strict form of [(45)](band_fit.md). It needs no
rank of the image given the earlier observations. It can be
combined with (54) and (55) by paying the sum of their charges.
For (55) one can take the smaller bound in each group before
maximizing over independent sets. The cap outside the union
of exceptions must then hold for every such set as in (55).

## Selecting two sources

Use the nine groups G from (56). Fix the input, ordinary query
and passing root proposal before setup. The root response test
does not read the tape. A T₁ product v < 109 starting at address
15808 + 128v in X₂ supplies one mask row on an incident group.
Use any two such products on distinct rows in that group for
which one of the following holds.

* Both v are in [65,109) and each corresponding X₁ row contains
  a whole active packet of T₀. On this group the indices differ
  by 8, 16, 24, 32 or 40, all nonzero modulo eleven. Apply the
  [two late products comparison](../universal/dualpair.md).
* One v is as above. The other v < 65 has a nonzero fixed X₁
  row. Apply the [early and late comparison](../universal/orbits.md).
* Both v are below 65, with fixed X₁ rows linearly independent
  on each of the two big signs. Uniformity follows by the two
  surjective linear maps on the shared setup.

All choices here are made before setup. There is a common
exception of mass at most 2⁻¹⁶⁸ + 2 · 65 · 44 · 2⁻⁴⁰⁹⁵⁹
by the two cited estimates. For a nonnegative test of just
one pair on the surviving submeasure, discard other restrictions
and integrate two independent uniform large products. This is
a marginal domination. It gives no independence across groups,
with the rest of X₂, or after conditioning on passage.

For n = |G| set a = 122/1000 for n = 128 and 160/1000 for n = 64
if a pair is available. Use a = 1 otherwise. Take A = ∑_G n a.
The two half groups may use the same products and masks.

## Charging the shared masks

Use the factored kernel F of [(55)](joint_masks.md), including
the shift by 8 on actual responses. Fix both packed inputs X.
Draw the two fresh L₂ masks together as m and write mX for the
sum of their two contributions across the n positions. Given
the prior and all other masks, the actual response modulo 16
is a translate. Allow any translate h, including dependence
on X. On good earlier data put

    q(X) = max_h Pr_m[F(mX − h) > a].

Take w to be the indicator for a maximizing h. Off the good set
put w and q equal to zero. The factored kernel calculation of
(55) applies to this joint draw. Now the removed part consists
of matching **both** supports between m and its independent copy
m′, at conditional cost κ = 2⁻¹⁹⁶. Write c for F((m−m′)X) on
the good set when the supports differ in at least one row, and
zero otherwise. Take p = 2⁻¹⁷⁰, s = a²−κ/p = a²−2⁻²⁶ > 0.
If E q² ≥ p² the tangent inequality of (55) at degree 270 gives

    E c²⁷⁰ ≥ p² s²⁷⁰.

For fixed masks retained in c, one difference has valuation
below 128. After the pair comparison and enlargement to complete
grids, its subgroup contains π²²⁴ in every position, independently
across the positions. The other grid adds an independent
translation. The subgroup inequality for F²⁷⁰ therefore gives

    E c²⁷⁰ ≤ (2³²/q_field)⁴⁰⁹⁶ law(n,2)[270] / (n 9408²)²⁷⁰
           < 2⁻³⁴⁰ s²⁷⁰.

The [integer calculation](joint_sources.py) builds the moment
sequence to order 540 by binomial convolution on the parity
classes of π²²⁴. It compares the first 97 even terms to
[geom.py](../universal/geom.py). Thus E q² < p² and E q < p.
An unpaired group has the deterministic bound dₜ² ≤ 1.
On the remaining histories ∑ dₜ² ≤ A, so (56) excludes D
there. Charging the maximum possible M gives (57), since

    2¹⁸ (2⁻¹⁶⁸ + 2⁻¹⁸⁰ + 9 · 2⁻¹⁷⁰) < 2⁻¹⁴⁸.

The argument uses one fresh proposal per level in the original
integral. Retained first-passing weights, the challenge filter
and the subsequent distribution of histories are unchanged.

## A rank-independent count

A whole active packet requires one active native block i with
[16768+11i,16768+11(i+1)) inside the X₁ row. Count just the
first rule above. To lose all but one product in a cohort costs
at least the total number of its whole packets less the largest
single row count. Distinct cohorts use disjoint whole packets.
Counting the wrapping cohort once, these costs in position order
are 111, 89, 89, 89, 89, 100, 111, 111. Each lost cohort adds
at most 112384 to 1000 A. In particular **936 active blocks
suffice for every pair comparison**, even with native rank one.

The table gives sufficient tests when every separately rounded
offset zⱼ is at most z. Monotonicity allows unequal smaller
values. The integer test checks the ceiling at z and a miss at
z + 50 with the displayed rate. The full sum in (56) can handle
individual offsets above the listed values.

| Minimum active | Upper bound on 1000 A | z | u / 10⁶ | Ceiling |
|---:|---:|---:|---:|---:|
| 936 | 129792 | 37500 | 5082 | 497576400255 |
| 847 | 242176 | 34350 | 3459 | 496842491103 |
| 758 | 354560 | 32050 | 2545 | 496005916493 |
| 669 | 466944 | 30350 | 1992 | 495496864221 |
| 569 | 579328 | 29050 | 1636 | 496649874839 |
| 458 | 691712 | 28000 | 1388 | 497867462214 |
| 347 | 804096 | 27100 | 1197 | 495873897560 |
| 236 | 916480 | 26350 | 1057 | 496739062044 |

## Testing the improvement on stock folds

The [replay](joint_sources.cpp) uses one shared tape and the
original masks generated by [the driver](joint_sources.py).
For block 315r mod 1024 give the native row one monomial X
in slot s. This is a field coefficient 128^(s mod 5) at offset
1 in word group floor(s/5), by [Stock.native](../StockSource.lean).
At the all-zero ordinary query the root opening is zero because
the nonzero coefficient has h = 1 in Stock.openingEarly. Slot
choices cycle over [0,1), [0,640), or all s whose six root
response slots fit in [256·20,256·44), respectively. The last
set has size 1023. Since the multipliers are unit coordinate
vectors, the number of distinct slots is the native rank on
both signs. In the middle case T₀ already determines the first
640 large tape entries and hence the entire L₂ image tape.
The rank of that residual image law is zero.

All three traces pass the first three response filters. The
table compares the direct sum U, the same sum with separate
ceilings on the low and upper energies, a **lower** bound on
(56) at every rate using just the graph cap in (55), and an
**upper** bound using (57) at the displayed rate. A pass
requires at most 499200000000.

| Native rank | U | Separate | Graph 1000 A | Graph lower | u / 10⁶ | Pair upper |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 18129037574 | 18228451764 | 629248 | 638761679396 | 2114 | 214013698216 |
| 640 | 36094654345 | 36281449712 | 516096 | 848469497311 | 3660 | 402912776039 |
| 1023 | 46055986473 | 46309328638 | 742400 | 1280117498146 | 3779 | 355411133060 |

For the graph lower bound use l = 28672 at the floor(A/2)
largest offsets, and l = 9856 elsewhere. The sum of the
penalties before multiplying by u is at most A/2. Thus each
displayed lower bound holds at every nonnegative rate. These
l values are probes of the maximization. They need not be
realizable on the given prefix. This is a loss of the graph
certificate. All three actual prices are far below the limit.
This experiment gives no prior probability estimate.

## Verification boundary

Run `python3 -B replay.py NEW_DIR --section adjacent_products
--section band_pair` from the original directory. The
[private Lean checks](JointMaskScope.lean.in) give
`paired_masks` from the kernel, event, support and moment
hypotheses, `source_test_limit` from a feasible list of probes,
and `source_debit` from the forcing implication and probability
bounds. The stock comparisons and layout applications are
written arguments with executable arithmetic.

The unpriced quantity in (57) still involves **both** the
actual price miss and the count. Even with all groups paired,
a bound on the frequency of large image, opening and upper
digit prices is missing. For groups without two sources one
must also accommodate the larger low allowance. Equation (33)
and all four fields of `Retained.Estimates` are unchanged.
