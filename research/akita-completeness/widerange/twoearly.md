# Block 29 with at most two active early rows

Fix the input, ordinary query, honest ideal setup and 73,231-byte
schedule of [signedcopies/body.md](../signedcopies/body.md). Let every root row be a signed
copy of a fixed nonzero admitted row V. Suppose the signs repeat after
eight rows. On a prospective L0 pass, require at most two nonzero
rows among rows 0 through 59 of S1. If this test is not automatic,
add 251/250 times the raw mass of a pass and a failed test. This
test concerns only the input and prospective coins.

Outputs 4 through 9 retain the whole comparisons of
[signedcopies/wide29.md](../signedcopies/wide29.md). Each of outputs 0 through 3 admits both
half comparisons of that argument. Their added selected loss
together is below 2^(-248) before any extra test failure. The
remaining whole comparisons keep their earlier allowance.

In particular a common row supported within **43 consecutive digit
columns** satisfies the test. Its occupied response slots lie in an
interval of length 258 with even starting address. The largest
within-row start is 254 and 254+258=512. Thus at most two rows occur.
Their adjacency plays no role in the proof.

## Two preliminary reductions

Write q=2^32−99, x=VU and Y=T1[109], in the notation of
[signedcopies/tail29.md](../signedcopies/tail29.md). The eight B0 ordinary products agree, and
their common reduction B is uniform at fixed x except on an x event
of mass below 2^(-20000), by the first compression reduction there.
Use the actual schedule and signed digit argument, without assuming
the negative digitization of x is the negative of its digitization.

Every variation of a big setup entry with index c<256 is accompanied
by its negative at c+704. This is inside the first 1,408 entries and
outside all small observation addresses. It preserves B0 and D0
exactly, since their big-entry multipliers have period dividing 88.
The resulting multiplier for x is V[c]−V[c+704]. The ordinary A0
response product is also taken with the resulting difference of
multipliers. Both are fixed by input and coins. The ordinary A0 high
part costs at most c₀=2047 scalar dimensions, as in
[signedcopies/wide29.md](../signedcopies/wide29.md). No assumption on V at the extra addresses
is necessary. The L0 binary chains see only indices below 32.

## Two ways of exposing Y

Use the full K=[153,184) and opposite changes on k and k−88 for
k in K, together with the preceding extensions by 704. For outputs
1 through 3 retain all 31 such pairs. For output 0 we will also
expose the first two ordinary B1 products before Y. Each product
uses T1 rows in its band, respectively [0,27) and [27,55). A nonzero
row r contributes just the eight big setup addresses starting at
8(r−s), with s the band start, by [law/prefix.hpp](../law/prefix.hpp) and
[moving/history.hpp](../moving/history.hpp). At most sixteen addresses can be active.
Omit any pair containing one of these addresses. The pairs are
disjoint, leaving at least 15 of them. No selected T1 value needs
to be known to make this deletion.

For either choice, the pair directions preserve all 88-periodic
rows, including the full E0 and T0 rows. In each big field impose
at most four equations to preserve x, the two early rows and row 65.
Call the resulting space of directions N. It contains d field lines
in each factor with independent projections on K, with d=27 for
positive outputs and d=11 for zero. For the next calculation take
exactly d independent lines in each field. Choose them by elimination
at fixed x and coins, ordered by strictly decreasing **first** nonzero
index on K. For each line let h be its evaluation against row 109
in that field.

The ordinary B0 bit argument of [signedcopies/tail29.md](../signedcopies/tail29.md) gives a
prediction bound for every such h. If the first nonzero index is
153+t, its entry contains the contribution

    −(1+Z^256+⋯+Z^1280) p_t − (Z^1536+Z^1792) p_(t+1),

where p_t is the polynomial formed from the 256 canonical bits of
plane t in −B. The coefficient on p_t is nonzero in each big field.
Earlier evaluations in the chosen order do not read p_t, since they
begin at larger indices. On k−88 all entries of row 109 are fixed by
x. Thus guessing h from the earlier evaluations, x and coins costs
at most (2^31/q)^256 on the uniform B comparison. Indeed fix all
other bit planes and the proposed equality determines p_t. This is
an integrated counting bound before the other observations.

Let W be the scalar row space of the ordinary A0 high part on N,
and t its dimension, at most 2047. The dimension argument in
[signedcopies/wide29.md](../signedcopies/wide29.md), section “Cost of preserving the ordinary
observations”, now gives

    Y maps N onto the big ring,
    codim Y(N ∩ ker W) = ℓ ≤ floor(t/d).

For clarity, in the dual of each field project W to the first factor
and use the kernel projection on the second. Let e_i be the scalar
dimension increments of the corresponding projected space on the
first i lines. Let k_i be the dimension of the multipliers λ with
(λ h_1,…,λ h_i) in this restricted space. A nonzero h_1 gives
k_1≤e_1. At each further step at most one prediction for h_i can
give 2k_i>k_(i−1)+e_i. Otherwise the two candidate spaces intersect
in dimension greater than e_i and subtraction gives too many elements
supported on the last line alone. Summing yields d k_d≤Σe_i, and
the two factors give the stated inequality. The prediction loss
for both choices of N and both fields is bounded by
4·27·(2^31/q)^256.

Expose all L0 observations in their affine order and then T1 through
row 108. For output 0 expose the first two B1 ordinary products
now. They are affine at this time since their T1 inputs have been
observed. N preserves those inputs and misses every possibly nonzero
multiplier address in the two products. Consequently on the actual
fiber any specified Y has mass at most q^(−2048+ℓ). The prediction
test used only x, the earlier coins and B and is already determined.

## Projecting the eight test entries

Use H_a=64a+[4,12) and C_a=[32,256) minus [216,224) and
64a+[0,53), as in [signedcopies/wide29.md](../signedcopies/wide29.md). Within the first 256
positions impose the 88 residue sums as constraints. They suffice
for all periodic T1 rows. Each residue seen on H_a has a representative
on C_a. Add the amended x row and at most two early rows. We claim
that adding row 65 costs no further rank increment from C_a to
C_a ∪ H_a, except on an x event below 2^(-500).

To verify this, restrict to C_a. Take differences on pairs c,c+88
there with c<128≤c+88. The periodic rows vanish. The 11 choices
of T0 slot u on the right all occur. For slot u, choose a plane
11f+e in [8u,8u+8) with e≤3. Vary the 256 words of native group f
as in the one-plane proof of [signedcopies/sixteen.md](../signedcopies/sixteen.md). For both
signs simultaneously keep all other planes fixed and the chosen
plane affine in a common polynomial parameter, with slopes ±1 and
a common invertible monomial. In row 65 the left part consists of
fixed E0 data. In these differences the eleven possible slope vectors
have disjoint nonempty supports, hence are independent in either
field. The amended x row and early rows span at most three dimensions.
In each field choose a slope outside their span. This choice uses no x.

On a product of the one-word pieces, a minor extending the three
or fewer fixed independent rows by row 65 has degree one and nonzero
leading coefficient. The parameter distinguishes all choices on the
piece. The number of pieces per word is at most
M_e=2·8^e(ceil(q/8^(e+1))+2), using the two signs. The union cost
over the two fields and four bands is at most 8 max_e(M_e/q)^256.
Thus row 65 already contributes its dimension on C_a. It cannot
increase the rank increment. The increment is at most three in
each field. Variations on H_a can therefore extend onto C_a preserving
all the stated equations through row 108 at scalar codimension at
most 3·2048.

## Counting the two halves

Use the last-block observation count of [signedcopies/wide29.md](../signedcopies/wide29.md).
On the tested strip the source is the complete eight-plane
representation of Y. Compensators on C_a meet zero target entries.
The A1 high part and its five B1 and D1 companions cost at most
2047+5·511=4602 scalar dimensions. Their multipliers are known
before Y on the permitted entries, because [216,224) is excluded.
No L1 response digits occur in this block. All extensions may use
fixed linear right inverses at the time the list is formed.

For a=1,2,3 pay 2048 more to preserve Y and 2047 for A0. There are
no binary costs. The list dimension is at most

    D = 3·2048 + 2047 + 6650 = 14841,    ℓ ≤ 75.

For a=0 all N directions used above are on C_0 with their
extensions. Thus one can correct Y freely by N. The remaining
corrections in N preserving Y supply exactly t−ℓ dimensions of
ordinary A0 high observations, by rank-nullity. This leaves a cost
at most 2047−t+ℓ. Keep both first ordinary binary products at cost
2·255 and keep all five B1,D1 observations in the count, including
the two exposed earlier. Of the first F1 bit entries on H_0, only
the bits of the last two bands need be guessed. The plane-first
order places two complete 1,024-word planes in each big entry.
Thus b=8·2·512=8192 bits suffice. We obtain

    D ≤ 13303−t+ℓ,    ℓ ≤ floor(t/11).

For either coefficient half any nonzero functional is active in
both small factors by [partialrank/PartialRank.lean](../partialrank/PartialRank.lean). For each
of at most q^64 choices invert multiplication and undo packing.
Pivoting on the logical digit grid gives at most 16^D arrays, each
fixing Y. The two-half failure cost is at most
2·2^b·q^64·16^D·q^(−2048+ℓ). At zero use
q^ℓ≤16^(t−ℓ) so the worst upper bound occurs at t=0. At positive
outputs take ℓ=75. These costs are below 2^(-2000) and 2^(-1200)
respectively.

The exact arithmetic, the crossing pairs and the first two B1
address sets are checked by `python3 -B rank.py`. Adding the
compression reduction, bit and one-plane losses and multiplying
by 251/250 gives the stated selected allowance.
