# Removing covered low energies from the joint price event

Use the actual fresh prior, the direct W and T in [(25)](residual.md#how-much-of-the-joint-mask-law-is-needed)
and the event D and minimum count M in [(51)](band_rows.md).
This estimate controls a part of the required expectation.
It does not condition the experiment on the event being bounded.

Let zⱼ = 50(ceil(gⱼ/50) + ceil(Bⱼ/50)) with the **four**
upper response cells in Bⱼ as in [(52)](joint_blocks.md).
The rounding accounts for the separate ceilings of g and R.
Partition the 512 columns into groups. Choose one or both
of the two low cells of each column for a comparison. Within
a group of n columns use a common number m of selected cells.
Each cell can have its own donor. Use this test on histories
where every zⱼ in the group is at most z. Any groups in one
application may use different lines of the table.

| m | n | z | u | Grid bits | Missing whole words allowed |
|---:|---:|---:|---:|---:|---:|
| 1 | 32 | 30000 | 4700000 | 2888 | 84 |
| 1 | 32 | 32000 | 8000000 | 1061 | 27 |
| 1 | 32 | 33000 | 11300000 | 476 | 9 |
| 1 | 64 | 34000 | 21000000 | 195 | 0 |
| 2 | 1 | 33000 | 4100000 | 209 | 1 |
| 2 | 16 | 35000 | 5300000 | 2314 | 66 |
| 2 | 16 | 38000 | 7800000 | 1163 | 30 |
| 2 | 16 | 40000 | 10600000 | 569 | 12 |
| 2 | 32 | 42000 | 18000000 | 328 | 4 |
| 2 | 64 | 42500 | 22000000 | 381 | 6 |
| 2 | 128 | 43000 | 28000000 | 324 | 4 |

The grid bits b mean an upper bound strictly below 2⁻ᵇ before
the rank and density corrections. The last column allows for
eight missing digits per word. With partial packets one can
instead lose up to floor((b−177)/4) logical digits in total.

## What is required of the exposure?

Choose the partition before the comparisons. The following
requirements are separate for each group. One may fix earlier
observations, including all proposals, and work on each leaf
of an affine exposure of the single shared tape. On each such
leaf used for this group, make the following choices before
reading the remaining free coordinates.

1. At each selected position keep one packed raw T₁ input.
   The contribution of the other inputs to that low cell
   modulo 16 must be fixed on this leaf. In particular a
   nonlinear suffix cannot simply be declared fixed without
   including its exposure in the rank calculation.
2. Use distinct logical digits before packing. Different planes
   of one word count as distinct digits. Choose independent
   word coordinates on the affine image, maximizing retained
   digits if helpful. Count the other selected digits against
   the allowance in the table. The masks need no further
   condition beyond the original odd support size.
3. If these choices fail, keep that history in the remainder.
   On successful leaves include only histories satisfying the
   corresponding z bounds in the part being removed. Those
   bounds may be checked **after** the response. Never assert
   uniformity after making this restriction.

The affine hypotheses can be replaced directly by domination
of the tuple of logical digits by the grid at the density below,
with the other contributions fixed. Do not use a grid comparison
for a marginal in place of the required joint law.

Let C require all the chosen comparisons and offset bounds.
Then the following holds for every input and every such design.

    E[1_D M] ≤ 2⁻¹⁴⁹ + E[1_{D outside C} M].                      (54)

Rank zero is allowed. A fixed favorable profile can be checked
directly. Otherwise the table typically removes nothing at
that rank. Formula (54) eliminates the low-energy tail estimate
on C, without a separate hypothesis about the frequency of C.
It does not prove that the remaining integral fits within
2⁻¹³⁸ − 2⁻¹⁴⁹. The original (33) is separate as before.

## Proof and numerical certificate

On one leaf write a for the number of independent word readings
and d for the number of selected digits belonging to omitted
readings. Their joint law on the selected positions is dominated
by the independent radix-16 grid times

    (2³²/q)ᵃ 16ᵈ < 2 · 16ᵈ.

Indeed the independent field readings have the uniform law by
equal fiber sizes. Enlarge their representatives to full words.
Forget all constraints on the other d digits, paying for each
choice. The checker verifies the density for a ≤ 32768. No
independence of the omitted readings is needed.

On the grid, condition on the output parities as in
[the swapped half](joint_blocks.md#upper-bound-with-odd-parity).
The selected low letters are independent uniform letters of the
given parities, even if different positions use the same mask.
The digit squares on even and odd letters, sorted in decreasing
order, are

    even    64  36  36  16  16   4   4   0
    odd     49  49  25  25   9   9   1   1.

Every prefix sum of the first list dominates the corresponding
sum of the second list. Thus for every threshold t the sum of
the positive parts (x−t)₊ is larger for the even list. It is
the maximum over prefix sums minus the prefix length times t.
This proof also works with a fixed additive shift and a positive
weight on x. Replace letters one at a time, conditioning on all
the other independent letters. Consequently for the sum Y of
the m low energies in a column and its all-even analogue A,

    Pr[Y ≥ k] ≤ E[(A−k+j)₊] / j,     j > 0.

This is a convex comparison. A direct comparison of the two
tails would fail even for a single letter at threshold one.

[The checker](joint_grid.py) convolves the integer counts for A
with denominator 2^(384m). Use only the lookup changes of

    P(Y) = max over types V(ceil((z+14336(2−m)+Y)/50)).

Use 1 at threshold 0. At every subsequent change k take the
least of the previous bound and the hinge bounds with integer
j from 1 through min(160,k), rounding numerators up. Take zero
above the maximum. Successive differences of these tails
give a dominating probability law on the lookup bins. This
covers both table types with one calculation.

For the positive u in the table compute the grid upper bound
H on E[2^ceil(P(Y)/u)] by this finite law. The original total
price on D exceeds 512 · 975000000. Thus some group must
exceed n · 975000000. On C its charge is bounded above by
the sum of P(Y) in that group, keeping the true joint law.
The sum of the integer exponents then reaches at least

    h = floor(n · 975000000/u) + 1.

Drop all restrictions after this implication and apply the
grid comparison on the chosen leaf. The independent grid
columns conditional on parities give Hⁿ 2⁻ʰ < 2⁻ᵇ by Markov.
The checker uses integers even for the final power. The
rank and density corrections cost at most b−176 bits. Sum
on the original leaves, then use a union over at most 512
groups and M ≤ 512 · 511. This proves (54) with no joint
rank requirement across groups.

## How much does the representation matter?

For the offset ceiling z = 25950 consider a block of 64
positions whose low cells are in different columns. Use two
halves of 32 as in the odd model of (52). Apply the same
hypotheses as above to each half separately. The budget for
each half before counting is 2⁻¹⁷⁶.

| Comparison | Certified grid bits per half | Allowed missing words |
|---|---:|---:|
| Global linear inequality (53) | 635 | 14 |
| Linear inequality using the selected addresses | 3738 | 111 |
| Full table and conditional grid | 7156 | 218 |

For the second line set the other low cell of each selected
column to 14336. With the notation v of (53), the checker
verifies for x = 0,…,14336 that

    v(14336+x) ≤ v(28672) − 66621 (14336 − 21 − x).

Elsewhere use v(28672) directly. This leaves deficit at most
233646 on the selected block. Hence one half has mean above
10685. Use the moment of (53) with β = 36/35.

For the last line subtract each type's own v(28672) before
taking the maximum over types. The resulting P is nonpositive.
The price miss implies that the two halves together have
this adjusted sum above −15476253616. At least one half is
above half this value. Use u = 2050000 and
h = floor(−15476253616/(2u)) + 1 in the same integer test.
The checker shifts all exponents by a common integer to
handle negative powers exactly. This gives the last line.

The three bounds use the same gate, density correction and
failure allocation. The differences measure improvements in
the upper certificate. They say nothing about the true
frequency of an adverse pre-mask observation.

## Verification boundary

The [private Lean checks](JointBlockScope.lean.in) verify
`parity_hidden` for tests unchanged by a bit flip,
`price_deficit` from the global chord, `swapped_half` and
the two budget calculations `even_charge` and `odd_charge`
of (52). They check `hinge_tail` given the positive-part
comparison, `rank_discount` given the grid bound and the
digit allowance, and `grid_debit` for (54) given detection,
at most 512 tests of mass at most 2⁻¹⁷⁶ and the count cap.
The Fourier and field comparisons, exposure design, physical
layout and exact integer calculations are outside those
Lean implications. The original comparison to (18) has the
same hypotheses as before.
