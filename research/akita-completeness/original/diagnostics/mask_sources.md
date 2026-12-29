# Where the upper comparison stops

The two prerequisites for the [single upper mean](mask_weight.md#a-single-capped-upper-mean-suffices)
have different problems. Here are an obstruction under the **whole
prior** for one of them and a **conditional** obstruction for the
other. Neither bounds honest exhaustion from below.

## Missing sources can have probability one

For a given input let hᵢ bound the number of possibly nonzero
logical X₂ cells among the 30 rows at positions 171i modulo 512
and that position plus 512. Count cells **before** packing. For
any b distinct rows the four low positions of the pair i,j have
at least (4b−hᵢ−hⱼ)₊ identically zero cells among the selected
ones, provided the support bounds count fixed possible locations.
For an observation using those rows the source bound in (36)
therefore implies

    g ≤ ρ^(512b) 16^(d − 128(4b−hᵢ−hⱼ)₊).                      (42)

Sum the atom bounds over tuples zero on the specified cells.
The argument also applies on a partition where the locations
are fixed separately on each part. It is independent of the
choice of basis, revealing order and dependence of all the other
cells. Adaptive choice of rows in each observation does not
remove these forced zeros.

Take **any** native input supported on a single degree-2048 slot
s of a single root block B, at any query. For example a single
coefficient one at offset one in block zero works. Every setup
and all earlier proposals have hᵢ ≤ 17 for every i. Consequently
for every comparison in (38) one has g < 2⁻³⁰⁷¹. Averaging on a
partition with its true masses retains the same upper bound.
Since the two first stages always pass and L₂ passes with
probability above 799/800 here, there is no general way to pay
for the lack of such a source by declaring its probability
negligible. Whether these histories even incur a positive bill
in (18) is a distinct question.

### Proof from the original folds

Use [native, response, openingEarly and images](../StockSource.lean)
and [foldParts, next and raw_lengths](../StockFold.lean).
The native magnitude is at most 64. At L₀ the absolute response
is at most 41·2·64. Write cell indices at X₁ in units of 2048
coefficients. Round supports outwards to whole cells. The
possible cells lie in four half-open intervals.

| Source | Start | Stop |
|---|---:|---:|
| Response | 6s | 6s+6 |
| Opening | 15360+floor(11B/8) | 15360+ceil(11(B+1)/8) |
| Images | 16768+11B | 16768+11(B+1) |
| All remaining terms | 28032 | 28099 |

Each of the first three intervals meets at most two blocks
of 256 cells. The last lies in block 109. The X₁ letters have
magnitude at most four, so at L₁ the magnitude is at most
7·31·4. These bounds prove both earlier passes by
[admits](../StockSampler.lean).

Measure X₂ in units of 128 coefficients. For each interval [a,b)
above put r = floor(a/256), l = ceil(b/256)−r. Include

* [48a,48b) for the response, with wrapping modulo 12288,
* [12288+32r,12288+32(r+l)) for the opening,
* [15808+128r,15808+128(r+l)) for images.

Include [29888,30536) once for the entire suffix. These follow
from the three response planes, eight ordinary planes and the
512-coefficient opening width. Packing stays within each cell.
Wrapping does not affect residues modulo 512 or 1024. Counting
overlaps repeatedly yields upper bounds.

[The exact check](mask_sources.py) maximizes the first interval's
contributions over all 2560 choices of s and the next two together
over all 1024 choices of B, independently for each residue.
Modulo 512 the bounded counts 13 through 17 occur on
16,168,184,112,32 residues respectively. Modulo 1024 the values
8 through 12 occur on 56,232,544,176,16 residues. In particular
one response coefficient at L₂ uses at most 12 rows. Conditional
on the support choices it is a sum of at most 12·31 independent
signed numbers of magnitude at most 16. The usual cosh bound
and a union over coefficients give a failure probability at most

    2¹⁸ exp(−1912²/(2·12·31·16²)) < 1/800.

The checker uses 48 nonnegative Taylor terms for the reciprocal
exponential. No assumption on the distribution of ranks enters
this calculation.

## Scalar low bias does not settle the upper mean

An independent diagnostic changes an earlier **fixture tape**
only. In [dense.fixture](dense.py) replace every one of the
10080 field entries equal to −8 times the sum of 16ʲ over
0 ≤ j < 8 other than 2 by −7 times the same sum. The checker
replays the same original folds with the same request, proposals
and earlier points. The first two ranges are [−1,2] and [−36,36].
The sum over rows of the largest 31 absolute letters per row is
at most 292 at every position. Every fresh L₂ mask passes.

At 601 input positions only row 25 is active and all its physical
letters are −7. For every rotation the modulus of the scalar
character at frequency h modulo 16, averaged over signs, is
|cos(7πh/8)|³¹. For the six frequencies in [(35)](mask_bias.md#an-unrestricted-prior-bound-for-the-observed-bias)
this is at most cos(π/8)³¹ < 1/10. Thus the scalar test succeeds
on these positions. They supply **both middle cells** for each
of 240 physical columns.

Choose any distinct pair of these columns. Take the row 25
support entirely in [40,88) with 25 positive signs. Its colex
rank is allowed since binom(88,31) < 2⁹⁸. Its probability is

    binom(48,31) binom(31,25) / 2¹²⁹ > 2⁻⁶⁸.

All other masks are unrestricted. At each of the first and last
40 rotations the response has magnitude 7·19, so the middle
digit is −8 on both signs. The 80 sites have weight 140 and a
deletion removes at most 14. Thus on the **same event** for
every deletion, Mₖ ≥ 4·126·64. Even with zero high energy this
gives U > 2¹⁶². In particular for each such pair

    E[min(2¹⁷²,U) | this earlier prefix] > 2⁹⁴.                (43)

The 256 target cannot follow from a uniform conditional
upper-mean estimate based only on those scalar tests. This
calculation does not include G, coverage or the prefix's actual
prior mass. It does not refute (39). No uniformity claim for
images on the modified fixture is used.

## Excluding this dependence under the prior

For every eligible raw T₁ cell x after packing, simultaneously
for every 1 ≤ j < 128 and every odd c modulo 16, except on
prior probability below 2⁻¹⁶⁰,

    x and c Xʲ x modulo 16 differ at ≥ 31 sites.                 (44)

Here X acts by negacyclic shift. Apply the [marginal bound](../universal/marginal.md)
to the 128 logical digits and retain the common bad mass below
2⁻³²⁰. Each packed vector has at most 2⁴⁸ logical preimages
modulo 16 from the 48 pairs. Thus on the good leaves each
packed vector costs at most ρ¹²⁸ 2⁻⁴⁶⁴. For n = gcd(128,j)
there are n cycles of length 128/n in the shift. The sign
product around each is negative since j/n is odd. For prescribed
difference x−c Xʲ x the initial letter on each cycle solves a
linear equation with multiplier 1+c^(128/n), which is two
modulo four. At most two choices per cycle give at most 2⁶⁴
preimages. Consequently the total exceptional probability is
at most

    2⁻³²⁰ + 30·1024·127·8·2⁶⁴ ρ¹²⁸ 2⁻⁴⁶⁴
                 · ∑_{h=0}^{30} binom(128,h)15ʰ < 2⁻¹⁶⁰.

This is a joint union bound on the original law with no assumption
on the later rank. The modified fixture's constant row has distance
one at j = c = 1 and is supplied by a nonzero raw product in
76 through 84. If excluding this event charge it explicitly in
(33). The exclusion handles approximate rotational copies of a
single source. It does not bound general correlations among
sources or prove (39).

The formulas and stock applications here are written deductions
with integer and replay checks, outside Lean. In particular (42)
rules out making the high-rank comparison universal. It gives no
lower bound on a missing price in (18).
