# Why the two-copy difference alone cannot pay (73)

Consider the [two-copy calculation](offset_structure.md) at fixed
earlier data. Change just two of the 30 mask words between the copies.
In both outputs the contribution of the other rows is the same.
Eliminating that contribution retains the entire integer difference
of the two response arrays. What if we test whether **any** common
translation allows both copies to be expensive?

For the direct price U and the graph cost of [the count test](band_rows.md)
this loses essential information. At rounded offset 506 in every
column, **every possible difference** admits simultaneous completions
with U > T, a feasible graph, minimum count 253440 if payment is
required, and full four-window ranks. This holds even with each low
energy at most 4592. The count applies on D. We do not infer the
coverage predicate, D or the original price P from these data.

## Exact obstruction to this relaxation

Every integer difference d at a letter lies in [−1984,1984], by
two changed rows, two masks per row, 31 taps and packed magnitude
at most 16. We allow all arrays of these differences. In each cell
assign the first 64 letters to copy one and the rest to copy two.
Orient d as assigned minus other. Set a = 4 on sites i mod 8 below
four, a = 5 elsewhere. At the assigned site put

    l = a if d mod 16 ≤ 8, otherwise −a,
    h = 7−s for d ≥ 0, otherwise −8+s,
    y = l−128+256h,        z = y−d.

The step s is 0, 1 or 2. Both integers are in [−2184,1911], the
assigned middle digit is −8 and the other low digit has magnitude
at most a. The balanced carry at −8 is included. Use s = 0 except
at up to two sites per cell. Each assigned half has weight 112
and contributes low energy 2296. Its middle energy is 7168 and its
high energy is at least 5488−112, allowing a loss of 28 per weight
unit at the two altered sites. Both copies therefore have

    Rⱼ ≥ 2(2296 + 7168 + 5488 − 112) = 29680.

The integer tables give B = 497230568112 and U ≥ 546526221536.
Every ordered pair hits. [The row computation](band_rows.py) checks
the graph and matching minimum against all 1168 arguments. The count
is unchanged when any R increases because the graph uses the same
offsets and the hit set is already full.

The two spare sites force the ranks. Work over the field of order
257 and add windows in order of their final position. In each copy
choose a coordinate unit vector outside the span of its previous
windows, possible until rank 128. Using the union of these sites,
vary the two steps independently, using just one if they coincide.
In each copy each chosen coordinate has increment ±256, nonzero in
the field. With other choices fixed at most one of the three values
at its own site puts the new window in its previous span. Together
the two failures cover at most two thirds of the choices. This
extends both bases simultaneously. Restart in each of the nine
groups for all windows internal to that group. Extend the 125
windows starting at 64 by three crossing windows before restarting
at 192. Those use only the first three letters in position order
of the next group as new cells. This proves full rank in every
group and rank 128 globally, also over the rationals.

This proves that dropping the common translation and checking the
displayed conditions by existential compatibility gives the trivial
bound one even on the off-diagonal of the comparison. This construction
uses large high digits. The following control keeps the actual ones.

## Retain both low and high planes on stock data

Run `python3 -B diagnostics/sign_difference.py` from original. The
checker exhausts all 3969 differences, both a values and three
steps. It constructs both ranks for the zero array and for a genuine
difference on [the rank-zero image replay](residual.md). There use
30 successive Random(69) words, then change rows 16 and 17 to the
next two words. Their largest absolute difference is 278.

On that same replay keep the actual opening, images and bit caps.
Write m,n for the two original middle digits and h,k for the high
digits. Add 16 times the same shift to each original integer, with

    shift = −8−min(m,n) if h+k ≥ 0, otherwise 7−max(m,n).

Revert a whole cell in both copies if either weighted raw squared
norm increases. Exactly two of 1024 cells revert. The checker verifies
all low digits, high digits, per-cell norm ceilings and integer
differences. Both changed arrays have window rank 128 modulo 257.

| Array | U | Primary lower bound | H | Minimum if required |
|---|---:|---:|---:|---:|
| Original one | 75208853047 | 120830564923 | 0 | 0 |
| Original two | 74213842521 | 120405997460 | 0 | 0 |
| Changed one | 547272231672 | 682299407621 | 206990 | 196921 |
| Changed two | 536541257831 | 668661602433 | 194122 | 184081 |

The original arrays come from the folds. The changed ones are
solutions of a relaxation only. Their common shift depends on
**both** mask tuples. There is no reason for the other 28 rows to
produce that shift. This finding eliminates a proof strategy and
pays no positive part of (73). It gives no evidence of protocol
failure. Keep the compatibility of the individual signed digits
with the earlier rows when testing joint price misses.
