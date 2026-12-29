# Why the prior on X₂ still matters

The [two-group estimate](mask_blocks.md) pays for a low moment in
the pair test. Could the rest be bounded uniformly once X₂ is
given, by averaging the whole remaining setup and the L₂ mask?
For the direct comparison in (25) this fails. The proof below uses
all the remaining randomness of the [dense affine slice](dense.md).
A separate prior bound excludes its forcing mechanism with just
**one** eligible source per position, including at zero image rank.

## A conditional lower bound before coverage

Use the original k = 0, one-group A and the direct numerator U
with the actual image words. On the dense slice, at every L₂
endpoint, with D = 512 · 10⁹,

    Pr[passing, A ≥ D, U ≥ D | slice] > 2⁻¹¹.                    (34)

The statement includes every L₂ proposal with its true probability.
It is a lower bound on two upper bounds. On this event every
enabled direct certificate (25) detects a pair, even if it chooses
neighbors, disjoint row groups and thresholds from the tape.
Otherwise the proof of (25) would give U ≤ 39D/40. If it disables
all edges instead, the original price is one wherever the history
is uncovered. Thus the conditional sum of the pair probabilities,
the expected remainder q₀ and the covered pass probability must
exceed 2⁻¹¹. This leaves the original coverage predicate unchanged.

### A single shared mask

The replay checks the dense X₂ hash and the bound 323 on every
response coefficient for every L₂ proposal. There are 601 positions
t in [0,1024) with row 25 equal to the constant physical vector −8
and all 29 other rows zero. For the row 25 mask let S be the sum
of its signs and Pᵢ the sum on taps up through position i. The
integer response at each of the 601 positions is 8(S−2Pᵢ)
by negacyclic wrap. The low digit is always −8. The middle digit
is [(S+1)/2−Pᵢ], because S is odd. Brackets denote balanced
reduction modulo 16. Write Z for the **same** weighted middle
energy in all these positions. It lies in [0,14336].

Use only the complete colex interval whose taps are below 126.
Count words with the following restrictions. Split the first 126
sites into runs of lengths 30,66,30. The first and last tap counts
are each in [2,12]. The three counts sum to 31. Prescribe the
number of positive signs in each run and use S in {9,11,…,23}.
The resulting 30952 classes are disjoint.

In a run of length n with k taps and a positive signs, the number
of choices with t taps and b positive signs in its first h sites is

    binom(h,t) binom(n−h,k−t) binom(t,b) binom(k−t,a−b).

Multiply by the other two run counts. This gives the sum of
each middle square using the running sign total before the run
and the increment 2b−t. Include the two final deterministic sites
with total weight four. The [checker](mask_bias.py) verifies the
formula against direct enumeration of all five-site ternary rows
at each of the sixteen shifts. For a class with mass count N and
energy sum E there are at least (E−5200N)₊/(14336−5200) words
with Z > 5200. Sum these bounds and divide by 2¹²⁹, calling the
result p. No sign pattern is charged independently at two columns.

### Integrating the 300 image products

Use energy 14336 at 3t and 5200 at 3t+1 for the clean positions,
zero for all other response cells. Round each physical column's
total up in units of 50 to hⱼ. This lower profile alone gives
A ≥ 766495732978 at the minimum over all the original rates,
regardless of image excess and opening.

For U keep also the full energy Gⱼ of the nⱼ image cells.
On the independent grid its mean is 4816nⱼ and its variance is
416nⱼ·1513/4. The weights in one cell sum to 224 and their
squares to 416. Each squared digit has mean 43/2 and variance
1513/4. Different cells use different independent grid digits.
For any nonnegative slope sⱼ the direct numerator is at least

    ∑ⱼ [sⱼ(50hⱼ−49+Gⱼ) + min_l (Vⱼ(l)−50sⱼ l)].

Use the truncated profile itself in the lookup first. Its
maximum lookup, even with maximal image digits, is within the
table. Monotonicity then allows the full response and opening.
The checker takes the slope of the chord across eight steps
around the mean and rounds down. The grid mean of this supporting
line is 528664354694. Its variance is the sum of the column
variances times squared slopes. Chebyshev's bound for a value
below D, multiplied by ρ³⁸⁴⁰⁰, is less than 2/25. This comparison
uses the joint uniformity on the affine slice, not just the
individual image laws. The fresh mask is independent of those
products. The checker verifies p times one minus this loss is
strictly above 2⁻¹¹.

## An unrestricted prior bound for the observed bias

For each of the 1024 positions with at least one eligible raw
T₁ source in [0,109), choose one such row before the tape as in
[the one-cell comparison](mask_moment.md#which-randomness-can-be-used).
With prior probability greater than 1−2⁻¹⁶⁰, simultaneously at
all such positions and all 128 rotations,

    E[ [zᵢ]² | earlier tape and proposals, other L₂ masks ] ≤ 28.  (35)

Here z is extended to failures and only the chosen L₂ mask is
fresh inside the expectation. In fact the bound is uniform over
all additive offsets independent of that mask once the tape is
given. It therefore also bounds the pass-weighted expectation
without any division by a pass probability.

For each rotation take the scalar character mean φ of that row
over its mask at frequency 1,2,3,5,6 or 7 modulo 16. The tenth
power of its modulus is the expected character for a sum of ten
independent masks by sign symmetry. As in (29), compare the
nonnegative power on the source to the grid. There, after
rotation and sign changes, each of 32 singles requires the
signed sum at its site to be zero modulo m. Each of 48 pairs
requires the two sums to be both zero or both m/2. Here m is
16 at odd frequencies and 8 at the other two. Sign changes
preserve these classes.

Write pⱼ(x) for the weight of signed configurations at one site
with sum j modulo m, using x per tap among the ten masks. For
u = p₀(x), v = p_{m/2}(x), an upper bound on the grid moment is

    Hₘ = u³² (u²+v²)⁴⁸ / (x³¹⁰ 2¹²⁹⁰).

This forgets the per-mask counts and the colex restriction in
the numerator only. Take x = .197 for m = 16 and .195 for m = 8.
By Markov, including the common failed source comparisons,
the probability any tested modulus exceeds 1/10 is at most

    2⁻³²⁰ + 2¹⁷ 10¹⁰ ρ¹²⁸ (4H₁₆+2H₈) < 2⁻¹⁶⁰.

The translated square has nonnegative Fourier coefficients
by the same second-difference argument as the exponential.
Their sum is 64. The multiples of four have sum 24, by averaging
the translated square at 0,4,8,12. All other characters occur
in the tested frequencies and their conjugates. The absolute
upper bound is 24 + (64−24)/10 = 28. This proves (35).

The dense slice forces mean 64 at each clean position. Its
row 25 cells are raw products from indices 76 through 84 and
cannot be structural zeros. Thus (35) excludes the mechanism
on **any** input where an eligible row exists, irrespective of
the other's contribution. If this event is removed, pay its
2⁻¹⁶⁰ once inside (33), in addition to the reserve already
present in (18), or use the existing source exclusion where
that suffices. No exceptions are free.

This eliminates a need to control conditional low-digit bias
on those inputs. It does not bound the correlations of middle
and high digits with the low moment in (32), or pay (33) on
the other histories. The computations and stock applications
in this note are outside Lean. No failure of Akita follows.
