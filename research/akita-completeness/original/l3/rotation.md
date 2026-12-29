# Original rotations with all frequencies priced

For the original 12 fresh masks and every packed array satisfying the
local digit bounds, the price in `direct12.txt` bounds the probability
of L3 range rejection after averaging over all 512 columns. Use physical
energy rounded up in steps of 50, billionths of probability and a cap of
512 beyond the end. Use `direct11.txt` when one specified cell in the
column has energy at most 224 and magnitudes at most two. The latter is
available in every column j≥80 by `Stock.l3_layout` and
`Stock.compression`. The first three pieces occupy 5712 cells, the
last 192 cells contain packed bits, and padding is zero.

| Energy cap | Old U | All packed | One small cell |
|---:|---:|---:|---:|
| 51,500 | .647383137 | .569803405 | .564019270 |
| 54,000 | 1.014939122 | .904015330 | .895420558 |
| 54,400 |  | .970379365 | .961527659 |
| 54,450 |  | .978689490 | .969757891 |
| 60,000 | 2.595840856 | 2.371529318 | 2.353015631 |

If the physical energy in every column is at most 54,450, the average of
the two tables at this ceiling is .97115345334375 and admission is above
1/40. At 54,500 this average is .979396168625. The implication is only
sufficient. It uses no matrix or spectral test.

If the old U average is strictly below 1, admission is
at least 1/40 for *every* such array. Indeed, a saturated U column would
already contribute 1 to the average. On every unsaturated row the new
all-packed price P satisfies

    P ≤ .97332 U + .00000652466952.

This gives rejection below .973327. With a maximum energy of 75,000 one
can instead allow mean U up to 1.0403. With a maximum of 60,000 one can
allow 1.0668. The exact comparisons in `rotation.py` verify the intercepts
row by row. This improves the old sum of upper bounds. No claim is made
that the same relaxation holds for a sum of exact probabilities or for
a conditional spectral table. The probability of exceeding the improved
prices on the still open early-active branch remains to be bounded.

## Why positive association fails on arbitrary packed arrays

Put four constant packed cells with value 4 in a column and set its
remaining cells to zero. In another column negate two of those four
rows. Each constant cell is legitimate locally by `Stock.pack`. Use
the desired value at the 32 singleton inputs and the second member of
each logical pair, with the other member zero. The two columns can be
placed within otherwise arbitrary full cells. This example makes no
claim about the support of the earlier honest stages.

Write A and B for the two events of a range violation at some rotation.
At a fixed rotation the maximal response is 496, so the lower threshold
−529 is impossible and the upper violation occurs precisely when all
124 signs align. In particular Pr(A), Pr(B) are each at least 2⁻¹²⁴.
For rotations r and s the two sign requirements differ on exactly
d=|r−s| tap positions before the row negations. This follows from the
single wrap of the negacyclic product. For both events to occur at
these rotations each unchanged row's support must lie in the 128−d
agreement positions and each negated row's support in the d others.
Enlarge allowed supports to all subsets there and retain the original
denominator. Given compatible supports the prescribed 124 signs still
cost 2⁻¹²⁴. Thus

    Pr(A∩B) / (Pr(A) Pr(B))
    ≤ 2^(124−4·98) Σ_{r,s<128} [binom(128−d,31) binom(d,31)]²
    < 2⁻¹⁵.

The exact sum is checked in `overlap.py`. In particular the complements
also violate the proposed product lower bound. The example concerns a
very rare tail and does not preclude stronger overlap estimates for
selected ranges of probabilities or for histories with more structure.

## Unconditional individual prices

Use the padded Fourier inversion of `l3/review.md` for thresholds 496
and 529 and M=1024. Use 64 pad coefficients per line of `morepad.txt`
in millionths. All are nonnegative, the only design condition on the pad.
They were chosen by numerical search. For each fixed tilt the script
uses one pad independently of the column energy. Where `check_pair`
succeeds, use the original cylinder bound `pair_bound` with the actual
maximum cosh excess. At **all** other frequencies use the three slopes
of `l3/prefixprice.md` and the cancellation inequality of
`l3/pairprice.md`. These particular local inequalities have no spectral
hypothesis. No exceptional frequencies are thrown away.

Here are the details of the change, using real units for quantities
scaled by 10²⁴ in the implementation. At one frequency let vₐ be the
rounded positive part of |zₐ|−1 and B an upper bound on all vₐ.
At frequencies ≥40 in absolute value round B up in .01 increments
to share vertex comparisons. Zero B needs only the bound 1. Choose
slopes r,b,c by `prices`, checking 0<c≤b≤r<1, B≤1. The parameter e
is an arbitrary function of the tilt, used only in choosing the bound.
For magnitude a use εₐ as in `savings`, reduced to at most vₐ/10
or set to zero. For n ordinary rows put

    K = (ratio(B,(r,b,c)) + penalty(B,r,max ε))^n,
    Lₐ = logupper(r vₐ),   Nₐ = logupper(r(vₐ−εₐ)),
    H = max_{a≥1} 256 Lₐ/a²,
    δₛ = (r−s)/(r(1+sB)),    d = 1+3δ_b+δ_c.

The compressed colex vertices are checked by `colexratio.ratio`.
The cylinder correction is exactly `colexpair.penalty`. For the n
ordinary rows, Y denotes the sum of L−N at excluded pair members
and X the sum of δL with slopes assigned to the rotated sites.
All sites of positive δ are excluded. The same counting as in the
two cited notes gives

    0 ≤ Y ≤ 7n max(L−N) = m,    E Y ≤ (14/128) Σ_all(L−N),
    0 ≤ X ≤ ndH,                E X = (d/128) Σ_ordinary L.

Expectations here are over uniform rotation alone. The ordinary
transform product is at most K exp(Σ_ordinary N + Y − X).

For n=12 set D=A=0. For n=11 the remaining small row has ε=0
at all its sites. By the colex inclusion bound of `l3/shape.md`,
expanding the product of 1+v gives a transform bound
∏(1+.246 v) ≤ exp(Σ_small N + A), where

    A = 224 max(0, .246v₁−N₁, (.246v₂−N₂)/4),
    D = 224 max(N₁,N₂/4) ≥ Σ_small L.

Now put T=Σ_all N, μ=(1−exp(−ndH))/(ndH), ρ=(exp(m)−1)/m
with ρ=1 at m=0. Use a lower bound for μ and upper bound for ρ.
The chords give exp(Y−X)≤1+ρY−μX. Thus the averaged product is at most

    K exp(A+T) (1+η−γT),
    η = μdD/128,
    γ = min_{Nₐ>0} (μdLₐ−14ρ(Lₐ−Nₐ))/(128Nₐ).

For Nₐ=0 the script checks Lₐ=0. Set C=K exp(A)(1+η) rounded up and
α=γ/(1+η) rounded down. Each function C exp(T)(1−αT) is increasing
and convex for 0≤T≤768H, by the check (768H+2)α≤1. This holds for
negative α as well. Given total positive energy V≤E, give each nonzero
magnitude weight equal to its share of V. The weighted mean of E Nₐ/a²
equals E T/V and all its terms lie in this interval. Apply Jensen,
sum both tails over frequencies with the same weights, and maximize
over a last. V=0 is immediate. The original `table.build` uses chords
with fixed tilts on each interval, a suffix minimum, the exact
Cauchy zero range, and the column cap. The cap charges one entire
column rejection to the union over 512 columns.

## Reproduction

Run the `direct_rotations` section of [replay.py](../replay.py), or use
the following commands in this directory with assertions enabled after
the referenced component checks.

    python3 -B overlap.py
    python3 -B direct.py
    python3 -B rotation.py

The first command verifies the packed witness and combinatorial sum.
The second recomputes both full tables and asserts equality with the
stored values. The third verifies the comparisons against U.
