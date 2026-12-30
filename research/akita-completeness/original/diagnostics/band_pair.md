# A lower bound for the pair in (45)

The first test of [the proposed comparison](mask_bands.md) is
whether its **event** is small enough. Write Rᵢ for all six
response energies and rᵢ = ceil(Rᵢ/50). For every allowed choice
of increasing functions and parts in (45), the charge of (i,j)
is at least

    Pr[edge(i,j), rᵢ + rⱼ > 1167].

This is [band_charge](EntropyScope.lean.in). Here is an input
on which charging (6,9) on every passing history would exceed
the entire allowance. On the original fresh prior,

    Pr[all three pass, r₆ + r₉ > 1167] > 2⁻⁹¹ / 24.              (47)

Only a subset of that probability may actually be charged.
The edges and coverage predicate matter. There is no lower
bound here on failure of any stage of the protocol.

## Request and deterministic identities

Use query zero. Use the following native input in root block 6
and zero elsewhere. For u in {6,9,15,21} take three big slots

    s = (256u+j)/6,     j in {0,6,96}.

Put amplitude 4 for j = 0,96 and 32 for j = 6 at offsets i
divisible by four when u = 6,9 and at the complementary offsets
when u = 15,21. At all other offsets put zero. Combine the
letters d at index 2048(512·6 + floor(s/5))+i by adding
d·128^(s mod 5). [The checker](band_pair.py) verifies that the
word values are below q/2 and that the five original [native
digits](../StockSource.lean) recover every letter. This is a
single active native row. Its opening vanishes by eqWeight at
query zero since every s is at least five.

Use [response and digit](../StockSource.lean),
[the two original folds](../StockFold.lean) and
[the original proposals](../StockSampler.lean). Each L₀
coefficient has magnitude at most 51·32. The root mask has
31 odd and ten even nonzero entries, at stride 32, so each
active coefficient is the indicated amplitude times an odd
number. After radix-eight decomposition the low letter of
an amplitude-four slot is −4 and the next letter of an
amplitude-32 slot is −4. The latter slot has zero in plane
four as its magnitude is at most 1632, within the four-plane
range [−2340,1755]. Therefore X₁ columns 0,7,96 in rows u above
are exactly −4 on the designated offsets and zero elsewhere.
Column 10 vanishes. No other rows contribute to those columns.

The only possibly active X₁ rows are 6,9,15,21,65,109.
The magnitude at L₁ is at most 6·31·4. Both early stages thus
pass every proposal.

## Locating the four low inputs

The root image occupies big cells 16834 through 16844 in X₁,
columns 194 through 204 of row 65. The root suffix starts at
big cell 28032, column 128 of row 109. The following intervals
in coefficients from that start enclose every possible
nonzero. D₀ and the consistency terms vanish. Only slice zero
has any image input.

| Root term | Half-open offsets |
|---|---|
| aQuotient | [2816,25344) |
| Upper outer product | [25344,28160) |
| First bits for k from 0 to 31 | [50688+2048k,50944+2048k) |
| First upper compression product | [124416,125824) |
| Second bits | [127232,131328) |
| Second upper compression product | [135424,136128) |

In X₂ choose positions t = 2,3,514,515. These are precisely the
two low inputs for each of columns 6 and 9 since 3t is reduced
modulo 512. None is an active opening or T₁ image position.
For example the openings have 32 cells per active row starting
at 12288 and images have 128 starting at 15808. The only suffix
overlap is at 514,515 in the outer bit cells starting at 432
in row 29. These two positions modulo eight relative to 432
are 2,3 and come from slice one, with input rows 27 through 54,
all zero.

For X₂ response row b the X₁ column is floor((1024b+t)/48)
and the plane is floor((1024b+t)/16) modulo three. The checker
enumerates all 48 locations. Apart from 0 or 96 and the zero
column 10 just proved, only the following require attention.

* At columns 160,181,192 only row 109 is possible. In groups
  of 16 input sites, potential nonzeros are in [96,112) at
  columns 160,181 and [0,16) at 192. Use a row 109 support
  contained in {0} ∪ [64,126). Its contributions to groups
  16 through 31 vanish. This also follows by enumerating all
  permitted taps with negacyclic wrap.
* At columns 138,170,202 the high plane is used. There is at
  most one contributing row per column, 109 or 65. At each of
  groups 16 through 31 require at most 26 negative signs after
  wrap on each of these two masks. This makes the largest
  response 26·4 + 5·3 = 119, and the smallest at least −124,
  giving high digit zero.

## A counted event on the original L₁ proposal

For a row m let Sₘ(k) be twice the sum of its signs at taps
≤ k minus their total. Within group k the active L₁ output in
columns 0,7,96 is −4 times a sum of two such walks, using
rows 6,9 at offsets divisible by four and rows 15,21 at
other offsets. We require on groups [16,32) and [56,64)

    S₆ + S₉ ≡ 2,    S₁₅ + S₂₁ ≡ 2·1{k mod 8 ≥ 4}   modulo 4.

A single tap flips the residue of the pair sum between zero
and two. In the interior sites [17,32) ∪ [57,64) prescribe no
taps on rows 6,9,15 and exactly 20,24,28,60 on row 21. Require
an even number of taps in [32,57) on the first three rows and
an odd number on row 21. This restores the desired residues
at 56 from those at 16. At 16 exactly half the sign choices
give each starting residue for each pair, since flipping just
one sign interchanges them.

Restrict supports to [0,126). All are allowed since
binom(126,31) < 2⁹⁸. With n prescribed taps and parity e the
number of available supports is

    C(n,e) = ∑_{k ≡ e mod 2} binom(25,k) binom(79,31−n−k).

The four-row cost is therefore C(0,0)³ C(4,1) / 2³⁹⁴.
For row 109 the support fraction is binom(63,31)/2⁹⁸.
Conditional on any such supports, the probability of violating
the negative sign cap on rows 65 or 109 is at most
32·2⁻³¹ ∑_{k=27}^{31} binom(31,k) by a union bound. The checker
verifies the combined lower bound above 2⁻⁹¹. This event depends
only on the L₁ proposal and never restricts the original tape,
the points or the root mask.

In each 128-site cell this places −8 at every fourth logical
coordinate in the first half and at every logical coordinate
in the second half, with the rest zero. Thus pack gives the
physical constant −8. At t = 2,3 it is in row zero only.
At 514,515 it is in row four only. At t = 343 the same constant
occurs in row zero from column 7 and groups [56,64). Here
**other rows are allowed**.

## A fresh passing hit

Every L₂ mask has an odd number of taps, so each of the four
low cells has all low digits −8. Their combined energy is
4·224·64 = 57344. The middle plane of t = 343 lands at column
6 since 3·343+1 ≡ 6 modulo 512. Fix all the other masks and
the row zero support. At each scalar position the row zero
contribution has the distribution 8(2N−31) with N binomial
of parameters 31 and 1/2. Negacyclic signs preserve this law.
After adding an arbitrary fixed integer shift, the middle digit
is N plus some integer modulo 16, in balanced representation.
Its mean square exceeds seven for all 16 shifts by direct
summation. Low and middle digits may be extended periodically
on failure. On a pass they equal the stock digits.

The weighted middle energy Z in this one cell has mean above
7·224 and lies in [0,14336]. Hence

    Pr[Z ≥ 1007] > (7·224−1006)/(14336−1006).

No independence between rotations is used. The checker projects
all possible X₁ columns through the 48-cell response, includes
all active openings, images and the whole X₂ suffix, and counts
at most eight input rows per position. The L₂ packed magnitude
is at most 16. By the signed sum bound conditional on supports
and a union bound, the probability of failure is at most

    2¹⁸ exp(−1912²/(2·8·31·16²)) < 2⁻²⁰.

The checker uses 64 positive Taylor terms for the reciprocal.
Subtracting gives probability above 1/24 of a passing hit
because 57344+1007 > 1167·50. This proves (47) on the fresh
prior. It also holds as a lower bound under first passing by
considering only first proposals. No downstream conditioning
is changed.

[The physical replay](band_pair.cpp) regenerates the first two
folds and a third proposal. It records R₆ = 32833 and R₉ = 32478.
This single trace checks the layout. The probability lower
bound uses the counts above, not the frequency in a simulation.
These stock applications are written mathematics with integer
checks outside Lean.
