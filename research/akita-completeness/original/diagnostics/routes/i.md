# A joint L3 and L4 success estimate on the dense replay

On the [dense history](a.md), the first L3 and first L4 trials
both pass with probability **greater than 1/12000**. Keep the original
tape, earlier points and reached X₃. Average over every fresh L3
point, support and sign choice and the [actual L4 pool](../../StockSampler.lean).
This includes the L4 range and norm tests. The L3 range test can bias
the low digits that enter the L4 norm. A covariance estimate bounds
that bias without computing any conditional digit law.

The formula below applies at any setup rank. The numerical check is
for a single reached history. Its L3 admission already exceeds 1/40,
so it yields no savings on the cap there. No lower bound on the mass
of qualifying histories, in particular on the leaking histories, follows.
This leaves unrestricted L3 exhaustion and all four fields of
[Retained.Estimates](../../RetainedBudget.lean) open.

## How the estimate enters the original law

At any reached X₃ hold the tape and earlier data. Let A indicate an
L3 pass, W be any function of the L3 proposal in [0,1], and m = E[WA].
Write D for the expected energy of everything in X₄ except the two
response planes. By [foldParts](../../StockFold.lean) these pieces
are independent of this proposal at fixed earlier data. The L3 point
is still fresh. If the response planes have energy B on passage and

    E[WA B] ≤ b m + e,

then the joint first-draw success probability is at least

    J = .9927 [m (1 − .000875 − 31(D+b)/776026197) − 31e/776026197]₊.

Indeed, weight each L3 pass by W. At each resulting X₄, apply
[inner_transfer](../../PoolTransfer.lean), [fourth_range_unconditional](../../PoolFourth.lean)
and Markov with [centered_mean](../../PoolEnergy.lean).
These use the rounded filter and the first eight accepted rows.
The positive part can be taken after averaging. Any lower bound on
m suffices when e is nonnegative and the coefficient of m is positive.

For L3 admission p let w be the [retry density](../../OutputLaw.lean)
∑ᵢ₌₀⁴⁰⁹⁵ (1−p)ⁱ. The chance of reaching L5 is at least wJ.
The part discarded by the L3 cap that reaches L5 is at least
(w−40)₊ J. These follow by retaining just the first L4 draw after
the selected L3 pass. This supplies a lower bound on the L4 success
term in the [continuation calculation](../breadth/i.md) without a
mixed moment of p and the full L4 retry probability. To get credit
for all later success one must still subtract L5 and L6 failures.
For example, after integration over the reached law, subtracting
[the bound for any later exhaustion](f.md) at t = 0 is sufficient
under the three unchanged later hypotheses. That comparison requires
the original L4 bill including its selection loss. Nothing here
bounds L5 or terminal admission on the fixed replay.

## Physical energy and the opening

Use [the weight W in a](a.md). Its checked charge gives

    m ≥ .13056 − .06480 − .00001 − .00010 = .06565.

Write Y for the 512 by 128 raw L3 response. Use squared norm with
weights δ = (1,2,2,2) repeated within each column, total N = 512·224.
Each sum and difference pair of [pack](../../StockSource.lean)
gives twice the input energy. On the admitted interval [−528,495]
the representative equals Y and the two digits are

    L = (Y+16) mod 32 − 16,    H = (Y−L)/32.

Extend these expressions to every proposal. On passage B = ‖L‖² + ‖H‖².
For D, the [checker](i.py) multiplies the 12 blocks by the eight
original tape rows, reduces the negacyclic products and sums the
seven packed planes. It gets 11047446. Charge all 192 bit cells at 224.

In each of rows 7 through 10 the same cell v occurs in every column,
with squared norm 4817 and entries already in [−16,15]. The opening
equals v because the equality weights sum to one in the field.
For every other row, a scalar opening is a polynomial of degree at
most nine in the 36 fresh field words, affine in each word. If constant,
evaluate at zero to get an entry of magnitude at most 16. Its digits
cost at most 257. Otherwise choose a word with nonzero slope polynomial.
The slope vanishes with probability at most 8/q by the polynomial
zero bound. Else that word makes the output uniform. Among q =
4294967197 centered words a specified tuple of six lower digits has
at most four preimages. The top digit has magnitude at most two since
q/2 + 16∑ᵢ₌₀⁵ 32ⁱ < 3·32⁶. Therefore the mean sum of squares is below
6·85.5·2³²/q + 4 + 8·7·256/q < 517.1. This argument also bounds the
opening at every rank by using 517.1 throughout. Here

    D ≤ 11047446 + 192·224 + 4·4817 + 8·224·517.1.

## High plane

The checker proves E W < .131, E W² < .192² and
E[W ‖Y‖²]/1024 < 181200. For a group of [the common weight](a.md)
let its phase angle be θ, c = cos θ, and h,n be the numbers of
selected taps in the two halves. Conditional on supports, the group
weight has mean M = (1+cʰ)(1+cⁿ)/4. For its square replace each
half factor (1+cʰ)/2 by (3+4cʰ+(cos 2θ)ʰ)/8. The checker convolves
the separate half-count laws within each group. On the colex piece
with k free positions below j and fixed later taps, the inclusion
counts are binom(j−1,k−1) per free position and binom(j,k) per fixed tap.

Write rᵢ for each unsigned selected tap's full signed rotation of
the source row. In the weighted quadratic form cross terms between
halves or groups vanish by sign symmetry. For distinct signs in the
first half the weighted sign product has group expectation −Fₕ where

    Fₕ = (1−c²) cʰ (1+cⁿ)/(4c²).

This follows by expanding the cosine, inserting i sin θ at both signs.
Interchange h and n for the second half. Thus the first half contributes

    (M+Fₕ) ∑ ‖rᵢ‖² − Fₕ ‖∑ rᵢ‖²

before averaging supports and dividing by the group's mean weight.
Bound Fₕ/M by (1−c²)/(2c²), and each tap by its row's largest weighted
energy over four shifts. For θ ≠ 0 retain the negative term via

    E[Fₕ ‖∑ rᵢ‖²] ≥ ‖E ∑ rᵢ‖² / E[1/Fₕ].

This is Cauchy. The numerator uses the inclusion counts above. Add
the group bounds after normalization and multiply by E W.

To handle rounding put ω = π/16. On any single site and frequency
k = 1,…,15 a common row contributes at most Δ = .011 in modulus
to the characteristic function, even in the expansion of W. Indeed
replace every tap coefficient a of that row by

    max over l = 0, ±14 of |cos(ω k a + π l/320)|.

For nonnegative bounds tⱼ at the 128 taps, write
P(t) = min(1, 1.54 (mean tⱼ)³¹). Summing over all supports costs
binom(128,31)/2⁹⁸ < 1.54, and averaging pairs of entries at fixed
sum increases the elementary symmetric mean up to its constant
value. Thus P bounds the product average. The checker verifies Δ
by P, using symmetry k ↔ 16−k. The common weight expansion has
nonnegative coefficients summing to one.

The discrete Fourier coefficients of L have absolute sum below 53
by Parseval and Cauchy since 32·85.5 < 53². Frequencies 0 and 16
give zero in E[WY L] by global sign reversal of Y. Inserting a single
row's raw response leaves at least three independent common rows in
each expansion term. Each row has magnitude at most 31·16, giving
|E[WY L]| ≤ 53·5952·Δ³ per site. Dropping A after squaring gives

    E[WA ‖H‖²] ≤ 181200 + N (.131·256 + 2·53·5952·Δ³)/1024.

## Low plane

Let Uₖ be the δ-weighted average of cos(ω k Y) over the N units.
The discrete Fourier series of L² has constant 85.5, parity term
of magnitude .5, and coefficient (−1)ᵏ/sin²(π k/32) at Uₖ for
1 ≤ k ≤ 15. This follows by taking the cyclic second difference,
which is 2 except at the boundary residue 16 where it is 2−64.
Write R for the sum of those fifteen terms. The absolute coefficient
sum is below 171, also obtained by evaluating the series at 16.
The common-row bound gives |E[WR]| ≤ 171 Δ⁴.

The checker proves E[R²] < 1.53² under the fresh L3 law. For each
k consider all pairs of columns and lags d. For each row let a,b
be the two cells. Use P on the 128 entries of

    |cos(ω k (a − shift_d b))|,

where the shift is negacyclic. Take the product over independent
rows and average over ordered column pairs, giving Qₖ(d).
For fixed lag, the coefficient differences in the two responses
are just signed permutations of these differences. Extend both
responses to 256 positions by negation in the second half. Then
the mean complex exponential on this extension equals Uₖ. Expanding
its squared modulus gives

    E Uₖ² ≤ ∑_{d=0}^{255} Qₖ(d) ⟨δ,shift_d δ⟩ / (2·224²),

using circular shifts of the 128 positive weights in the inner product.
Opposite lags agree after swapping columns. Where the four common
rows already give at most 10⁻⁶, the checker drops the other rows.
Frequencies k and 16−k have the same upper bound.

Apply the triangle inequality in mean square separately to frequencies
{1,15} and the remaining thirteen. The resulting norm bounds are
below 1.442 and .443 respectively. For each cross term the checker
tests the common rows with a = v and b = kv, 2 ≤ k ≤ 8, at all
256 lags. The resulting product is at most 10⁻⁷. This includes both
signs by the 128 shift and every alias by absolute cosine symmetry.
Hence the total cross contribution is at most 171²·10⁻⁷.

Finally A−1/2 has constant magnitude 1/2. Apply Cauchy to
E[W(A−1/2)R] and use the weighted mean bound above to obtain

    E[WA ‖L‖²] ≤ 86 N m + N (.192·1.53 + 171 Δ⁴)/2.

Use b = 86 N and sum the two remaining charges for e. The total
D+b+e/.06565 is below 24974867. This gives J > 1/12000.
Without the centering by 1/2 the same Cauchy bound gives J = 0.

## Reproduce

Generate the dense directory and check the weighted union as in
[a](a.md#numerical-checks). Run `python -I -B i.py /tmp/dense-input`
with the same environment. Both X₃ and its tape are hash checked.
The script uses [the root bounds](a.md) with 2²⁴ units of error at
scale 2¹⁰⁰. It rounds absolute cosines up at scale 10⁸, then rounds
the mean for P up at scale 10⁵ and products up at scale 10⁸.
The largest integer product in these arrays is at most 10¹⁶.
Image dot products cost at most 65536·16·2³² in absolute partial
sums. Larger sums and support counts use Python integers. Printed
decimals play no role in the checks.

This is a written proof. The [Rademacher functionals abstract](https://arxiv.org/abs/1404.0962)
suggested keeping dependence between the two statistics visible.
The local IACR search returned different folding and sampling laws.
No paper estimate enters the calculation.
