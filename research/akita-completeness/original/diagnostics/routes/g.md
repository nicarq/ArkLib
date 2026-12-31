# Both halves can pass and every legal shift can fail

There exists a fixed locally packed X₃ satisfying all seven separate
fresh price ceilings in [b](b.md) and [e](e.md) with the following
upper bounds. Draw the twelve original L3 masks. A shift multiplies
every mask in one half by the same power of X modulo X¹²⁸+1. It is
legal if all shifted supports still belong to the colex prefix.

| Permitted choices after the draw | Probability some choice passes |
| --- | ---: |
| Original proposal only | < .00000015 |
| Any legal shift of the first six rows | < .000015 |
| Independent legal shifts of both halves | < .00015 |

For this array the [original one-output exhaustion](../../Challenge.lean)
exceeds .99938 by Bernoulli's inequality. Each half alone passes with
probability above .67 and .87 respectively. Both therefore pass together
with probability above .58 by independence of their masks. The shifts
are a diagnostic only.

This rules out combining the separate numerical ceilings and the local
layout alone to save even .01 uniformly. The obstruction uses the actual
joint sign law. It persists for a point mass on local arrays, with no
residual randomness. **Reachability by the earlier folds is unknown.**
In particular a point mass here is not a claim about a rank-zero tape
observation. No lower bound on honest exhaustion follows.

## Array distribution

Generate the following 512 columns independently to prove existence.
Use physical rows 0 through 5 for R and 6 through 10 for B. Within
each cell use positions 16 through 63 in ascending order. In row
order fill the first 249 such positions in R and the first 227 in B
with independent fair ±14. All other entries are zero.

In [pack](../../StockSource.lean) take both logical inputs of each
active pair to be the same ±7. The difference vanishes. Singles are
zero. Any three such logical digits represent a passing L2 integer
in [−1911,1911]. Any eight give a legal field representative since
7(16⁸−1)/15 ≤ 4294967197/2. The [layout](../../StockFold.lean)
has 5712 response, opening and image cells before compression.
All chosen positions lie within these cells. Bits and padding vanish.
Only local constraints have been imposed on the raw inputs.

The two energies per column are 48804 and 44492. The checker reads
the [rotation tables](../../l3/rotation.md) at these energies rounded
up after adding the indicated offset. Each half alone has a zero row.

| Half | Direct table | Offset | Price |
| --- | ---: | ---: | ---: |
| R | 11 | 0 | .329705905 |
| R | 12 | 0 | .333371902 |
| R | 12 | 5000 | .880530108 |
| R | 12 | 5500 | .962069239 |
| B | 11 | 0 | .126574931 |
| B | 12 | 4000 | .309670145 |
| B | 12 | [tile schedule](b.md) | .918274846875 |

## Honest mass of this family

For every request the reached mass of the whole displayed family is
below 2·10⁻¹⁰. Physical cell 2 is the high plane of the first raw L2
response cell. Its positions 16 and 48 and the zero paired differences
force high digits of magnitude seven at logical positions 1 and 65.
On L2 passage both raw magnitudes therefore exceed or equal 1656.
Some signed sum of the two raw letters reaches 3312.

Before drawing L2, [second_digits](../../EarlyCells.lean) gives
packed cells of energy at most 14336. The two full tap vectors are
orthogonal by the [half-turn identity](e.md). Each of four signed
combinations has squared norm at most 2·30·14336. Apply
[support_transform](../../Prefix.lean) with the [colex inclusion
counts](../../l3/shape.md#the-truncated-support) independently to
each mask and optimize exponential Markov. The fresh cost is at most

    4 exp(−3312²/(2 · .2625 · 2 · 30 · 14336)) < 4 exp(−24).

By [second_admission](../../EarlyAdmission.lean) and
[outputMean_step](../../OutputLaw.lean) selection costs at most
1/.995. This accounts only for the constructed family.

## Keeping shared taps in the pair calculation

Fix arbitrary supports of size 31, even outside the prefix. For a
rotation k of a single column, divide the response by 14. This gives
a signed sum of nₖ independent column bits, with nₖ ≤ 11·31 = 341.
Each active entry occurs at 31 rotations, so Σ nₖ = 476·31.
A hit means the sum is at least 36 or at most −38.

Write fₖ(x) for the hit indicator using the nₖ locations with all
positive coefficients. Here x is the full vector of random column
signs. For fixed mask signs the actual test is fₖ(sₖ x), with entrywise
multiplication. Each active coefficient of sₖ is the appropriate
mask sign times its wrap sign. Each conditional hit probability is
pₙ, the ordinary n-sign tail at these thresholds for n = nₖ.

For k ≠ l the conditional joint hit probability as a random variable
over the mask signs has the law of

    cₖₗ(t) = Eₓ fₖ(x) fₗ(t x),

where t is a vector of independent fair signs. Indeed, change variables
by sₖ. Only shared active locations need random relative signs.
Within a row, a shared location j uses the two taps k−j and l−j
modulo 128. These edges follow the permutation adding l−k. Their
starts lie in an interval of length 48 on the circle. A nontrivial
orbit contains antipodal points, so no orbit is complete, including
a possible two-cycle. The edges form paths. On each path the products
of adjacent independent signs are independent fair signs, by choosing
the initial sign and then recovering the others. Deterministic wrap
signs preserve that law. This argument concerns each pair separately.

Define Hₙ as the L⁹ norm over t of cₖₖ(t) with nₖ = n. Then

    ‖cₖₗ‖₉ ≤ √(H_{nₖ} H_{nₗ}).

To see this take nine independent columns xᵣ of signs and set
Aₖ = Eₛ ∏ᵣ fₖ(s xᵣ) with one fresh uniform vector s shared across
the nine copies. Expanding E Aₖ Aₗ gives Eₜ cₖₗ(t)⁹ since the product
of the two independent sign vectors is uniform. Apply Cauchy to
Aₖ and Aₗ. This also explains why the diagonal calculation uses
a random relative sign vector.

## A bound uniform in the supports

Put wₙ = pₙ/(pₙ + 128 Hₙ), using zero for 0/0. At fixed mask signs
let W count hits in one random column with weights w_{nₖ}. Write
S = Eₓ W and V = Eₓ W². Only V depends on the mask signs. By the
triangle inequality in L⁹ over these signs and the pair bound,

    ‖V‖₉ ≤ Σ wₙ² pₙ + (Σ wₙ √Hₙ)²
          ≤ Σ wₙ² (pₙ + 128 Hₙ) = S.

All sums here run over the 128 rotations. [g.py](g.py) checks

    pₙ²/(pₙ + 128 Hₙ) ≥ 16 (n−96)/10⁶,      97 ≤ n ≤ 341.

For smaller n use nonnegativity. Thus S ≥ 617/15625. At fixed signs
Cauchy gives Prₓ[W > 0] ≥ S²/V. The 512 columns are independent
in this existence argument conditional on all masks. Therefore the
mean probability that all pass is at most

    E exp(−512 S²/V) ≤ (9/(512 e S²))⁹ E V⁹
                      ≤ (9/(512 e S))⁹ < 85/10⁹,

using the maximum of y⁹ exp(−y). The expectation includes the original
mask signs at every fixed support tuple.

For the integer check of Hₙ, condition on d negative components of t
among the n used. The two sums become A+B and A−B for independent
sums of n−d and d signs. At v = |B|, both hit on A ≥ 36+v or
A ≤ −38−v, and also on 36−v ≤ A ≤ v−38 when v ≥ 37. Count these
intervals with binomial sums. Average over B before taking the ninth
power, then average over d. The checker raises the required comparison
to the ninth power with exact fractions.

## Legal shifts and a single witness

For d modulo 128 let r_d be the chance a support remains legal
after moving by d. Decompose the [prefix](../../l3/shape.md#the-truncated-support)
into disjoint pieces, each specifying mandatory and free positions.
Intersect each shifted piece with each original piece. The union
of mandatory positions must be allowed on both sides. Complete it
to 31 from the intersection of the free positions. Summing gives
the exact numerator over 2⁹⁸. There are two negacyclic signs per
support shift. The mean number of legal choices for a half is
2 Σ r_d⁶ < 20.944. The halves are independent.

For each legal choice conditional on supports, shifting permutes and
flips the fair mask signs. The same uniform estimate applies.
Let P₀, P₁, P₂ denote the three probabilities in the first table
for a fixed array. By a union bound and the support count,

    E[P₀ + P₁/100 + P₂/1000]
      < (85/10⁹) (1 + 21/100 + 441/1000) < .00000015.

Some fixed array satisfies this inequality, giving all three claims.
Run `python3 -I -B g.py` here. The local arXiv search found a
[random circulant estimate](https://arxiv.org/abs/1610.05589)
for singular values. Neither that abstract nor the local IACR
Denseon and Graphify results supplied the joint range estimate.
All calculations above use finite counting and moment inequalities.
