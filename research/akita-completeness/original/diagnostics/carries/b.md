# Mean and tail of the realized high digits

For any request, let Hⱼ be the packed energy of the two high response
cells in physical column j at L3. Put H = Σⱼ Hⱼ / 512. Count zero
on earlier stops. Under the [original law](../../Challenge.lean),

    E Hⱼ ≤ 393 for every j,     E H ≤ 377.

These are expectations on the shared setup and all first-passing
tables. The following bounds apply to the realized average.

| h | Upper bound on Pr[H ≥ h] |
| ---: | ---: |
| 2500 | 2⁻² |
| 3000 | 2⁻⁴ |
| 4000 | 2⁻⁷ |
| 5000 | 2⁻¹⁰ |
| 7500 | 2⁻²⁰ |
| 10000 | 2⁻³⁰ |
| 12500 | 2⁻⁴¹ |
| 15000 | 2⁻⁵² |
| 18816 | 2⁻⁶⁹ |
| 22000 | 2⁻⁸³ |
| 25000 | 2⁻⁹⁶ |
| 28672 | 2⁻¹¹³ |

In particular the whole class with at least the high energy of the
[small-low example](../routes/interface.md#why-the-new-low-digit-tail-is-still-insufficient)
costs at most 2⁻⁶⁹. Its two high cells per column each have 48 entries
of magnitude 14. The estimate needs no assumption on low digits,
images or ranks. It also bounds the exhaustion and cap-40 bill
restricted to this event by their [unit bounds](../../RetainedBudget.lean).
Small H does not ensure that the other contributions fit. The
unrestricted exhaustion bound and all budget hypotheses remain open.

## An asymmetric carry estimate

At L1 or L2 take a fresh proposal after fixing the earlier history.
Each raw letter Y is a sum of independent signs times integers v
after fixing all supports. Their magnitudes are at most 4 and 16
respectively by [the digit bounds](../../EarlyCells.lean) and
[packing](../../StockSource.lean). In both cases |Y| ≤ 14880.
Put g(y) = floor((y+136)/256)² on [−2184,1911], and zero elsewhere.
This uses the actual asymmetric thresholds. For instance the first
nonzero values occur at 120 and −137. On passage g gives the high
square. Off passage it remains a nonnegative upper bound for zero.

Write x = y/256 and tᵣ = 2πr/4096. For every integer 0 ≤ y ≤ 14880,
[the checker](b.py) verifies

    (g(y)+g(−y))/2 ≤ .14 + 1.094 x² − .1368 cos(t₆₄ y)
                     − x Σ_{r=16}^{62} bᵣ sin(tᵣ y) / 10000.

The nonnegative integers bᵣ are the list _SINE. A linear program
suggested the coefficients. The check uses outward intervals from
[cos_range](../../l3/certificate.py) at all integers. On the fresh
law Y is symmetric and E cos(tY) = ∏ᵥ cos(tv) conditional on the
supports. For 0 ≤ t ≤ π/32 every factor is nonnegative and
nonincreasing, so E[Y sin(tY)] ≥ 0 by differentiation. Thus the
fresh expected high square including the pass indicator is at most

    F(V) = .14 + 1.094 V / 65536,     V = E Y².

This removes the distribution of the high carries from a mean
estimate. The derivative argument applies before any selection.

## The actual X₂ input energy

On a fresh L1 proposal V ≤ 110·31·16. The low square is bounded
by 32(1−cos(2πy/16)). For the middle digit m(y) =
floor((y+136)/16) mod 16 − 8 put Dᵣ(y) = cos(2πry/256) through
r = 16, and D₁₇ = 0. The checker verifies over a full period

    (m(y)² + m(−y)²)/2 ≤ 24 + Σ_{r=1}^{16} aᵣ (Dᵣ₊₁(y) − Dᵣ(y))/1000

with the nonnegative list weights. Since |v| ≤ 4, the same product
argument applies through r = 16. Hence the three L1 planes have
expected packed cell energies bounded by 224 times 32, 24 and
F(54560), respectively, divided by the L1 passage floor 1−1.5·10⁻⁹.
This uses [first passing](../../OutputLaw.lean) and
[first_admission](../../EarlyAdmission.lean). Packing weights are 1
at multiples of four and 2 elsewhere, of total 224.

Use those prices at X₂ cells i < 12288 with plane ⌊i/16⌋ mod 3.
The next 3520 are openings. The first 109 T₁ products start at
15808 and cost at most 4817 per cell in expectation. Indeed each
cell needs only 128 words of one [marginal](../../universal/marginal.md).
On its good leaves it is zero or has expected energy at most
4816(2³²/q)¹²⁸ by extending to the full digit grid. A uniform
digit has mean square 21.5. Charge 14336 on the exception of mass
below 2⁻³²⁰. Drop later success indicators on this nonnegative
term before using the marginal. Each [suffix bit cell](../../universal/suffixcap.md)
costs 224. Use 14336 on every other populated cell, including
T₁[109], and zero after cell 30535.

For each raw L2 column k let Bₖ be the summed packed energy of its
30 input cells. For one tap i the [colex cylinders](../../l3/shape.md#the-truncated-support)
give its exact inclusion probability pᵢ. For the 128 raw rotations
the weighted average of V is at most ρ Bₖ, where

    ρ = max_{r<4} (62 − Σ_{i ≡ r mod 4} pᵢ) / 224 < .243.

Indeed each input square meets all 31 taps with weight two except
when rotation sends it to a multiple of four. The independent signs
remove cross terms. For [k = 171(j−2) mod 512](../../columns.md)
put B = (Bₖ+Bₖ₊₅₁₂)/2. Summing the prices gives E B ≤ 180659
and its column average ≤ 171602. Thus E Hⱼ ≤ 448 F(ρ E B)/p₂
where p₂ = 1−.0047198061 by [second_admission](../../EarlyAdmission.lean).
The checker uses the unrounded prices. This argument requires no
independence between the inputs, the columns or the planes.

## The tail keeps the common masks

Let Z be the total packed L1 high energy. For either stage let A
map the full mask vector to the raw response scaled by square roots
of the packing weights. At L2 divide A also by √512. Write T and L
for upper bounds on the trace and largest eigenvalue of AAᵀ.
Use [anyhigh](../../universal/anyhigh.md) at L1 with T = 160·10⁹
and L = 52.1·10⁹. At L2 on Z ≤ b use

    n = 30536 − 109·128 − 384 − 4096,
    T = 224 (n·14336 + 109·687165 + 384·224 + b) / 512,
    L = [(7/4)n·818745 + 256(109·22500 + 8·40000) + 112(384·224 + b)] / 512.

The first 109 products use the [frequency and energy estimates](../../universal/highraw.md).
Use the [quartet bound](../../universal/suffixcap.md) on the remaining
ordinary cells. For the high cells and bits each quartet has no
conjugate pair, so its squared evaluations sum to at most 64 times
the energy by Parseval. The quartet factor 7/4 gives 112.
These are simultaneous upper bounds on pre-mask observations.
Their combined exception with the L1 tests is below 2⁻¹⁴⁰ by
109·1.001·(64·2⁻¹⁶¹ + 2⁻¹⁵²) + 2⁻³²⁰ + 2⁻¹⁸⁰.
Use each earlier test only at the stage where it is known.

Put aⱼ = max(0,256j−136)². A high-energy threshold h on passage
requires squared raw norm at least

    R = max_{0≤j<8} [W aⱼ + (h−W j²)(aⱼ₊₁−aⱼ)/(2j+1)]

with W = 917504 for Z or 448 for H. The successive slopes increase,
so each line underestimates the required raw square at each digit
magnitude. Sum with the packing weights. For μ = .2625 T and R > μ
the [Gaussian determinant bound](../../l3/shape.md#the-quadratic-moment)
with the [directional proxy](../../Prefix.lean) gives a fresh tail

    exp((T log(R/μ)/2 − (R−μ)/.525)/L).

This follows from the chord of −log(1−u x) for 0 ≤ x ≤ 1 and
u = 1−μ/R. Use one when R ≤ μ. The checker divides R/μ by two
until 1 ≤ r < 2, using log 2 < .693148 and
log r ≤ r−1−(r−1)²/(2r) by differentiation. It rounds the
exponential upward at one eighth of the exponent and raises to eight.

Bin Z at the ceilings b = 10⁶, 2·10⁶, …, 59·10⁶. The last covers
917504·64. Apply the L2 tail divided by p₂ at each ceiling and take
the minimum over it and all larger ceilings. This makes the price
nondecreasing. Bound each Z tail on the L1 good event by its fresh
price divided by the L1 passage floor, capped at one. Differences
of these upper tails give a dominating distribution for this
nondecreasing price by summation by parts. They need not bound
individual bin masses. Charge the joint exception once.

Run `python3 -I -B b.py`. These are written arguments with exact
numerical checks. The local arXiv search found [a scalar tail
comparison](https://arxiv.org/abs/1007.2137). The IACR searches
supplied no direct bound on the packed carry energy. The proof
uses no numerical comparison from either search.
