# Repeated packets with no image tests

Take the packet hypotheses of [fmissing.md](fmissing.md) or their alternatives there or in [fperiod.md](fperiod.md), at any ordinary query in the original stock experiment. On reaching L3 impose **either** the measured alternative below or the physical opening and high-plane condition of [periodcolumns.md](periodcolumns.md),

    o_b + H_{171(b−2)} ≤ 5800 if b<240, and ≤700 otherwise,

with the pair subscript reduced modulo 512. No T₂ projection or measured image test is needed. The joint probability of meeting the conditions and exhausting L3 is below **2⁻¹³⁶**. The probability of failing the energy condition remains unpriced. Run [earlyless.py](earlyless.py) with assertions enabled alongside the cited checks.

## A separate marginal for sixty images

Use the sixty early products of [bandpass.md](bandpass.md), those with source below 15 and band below four. Each of the following seven sets has a marginal comparison of all its four bands by independent uniform products, at digit density below 1.001, on the good reached submeasure.

    (0,3,13) (1,4) (2,5) (6,9) (7,10) (8,11) (12,14)

Use an independent dummy uniform product at an identically zero opening multiplier. This is only upward padding in the proof. Such a zero is determined by the L1 point and returned root data. For the last set use the intrinsic rows of bandpass.md on the marginal holding the common native reading t and the point. The setup coordinates of each band can be varied independently, with opposite changes at distance 660 to preserve t. All the multipliers here are fixed since X₁ rows 0 through 95 involve no suffix of row 109. The five ordinary pairs are [pairphase.md](pairphase.md) at period one on the full blocks.

For the first set use that same proof on rows 0,3. Adding row 13 costs at most q^(64s) in the dual count on s active small signs because the entire row is fixed independently of t. More explicitly, at fixed point its multiplier comes from X₁ rows 32,…,63, all fixed. A failed projection can be tested on all unrestricted slots of one band with opposite changes at distance 660, keeping t fixed. If a functional uses just the additional nonzero row it cannot vanish. Otherwise take only the active signs of the pair, as the small signs can be varied separately by this choice of directions. On the ten triples used in pairphase.md recompose with weights 1,16,256. At the good masks this gives 10·1024s equations on the eleven input digit slots, since the new row just supplies a fixed offset. Pay the crude word count 2^(2049−3·10·1024s) for each of at most 2q^(3·64s) choices. This is an added exclusion below 2⁻⁹⁰⁰. Price these failures with the same prospective L1 factor before dropping the passing indicator. All costs include the common exceptions of bandpass.md.

On each of the 480 digit energies Y of these products impose the single-grid cutoff t₁ at total cost 1.001·480·2⁻¹⁶⁰. Use the upward 50-step bin i of Y. The checker supplies a nondecreasing array ℓᵢ and an upper bound h on the base-two logarithm of the truncated single-grid expectation of 2^(18ℓᵢ). The logarithms used to propose the entries of ℓ are inessential. The expectation bound uses the actual rational entries returned by the algorithm, the upper exponential of propagate.py with integer shifts and the certified logarithm of separate.py. Hölder over the seven lists followed by Markov gives

    Σ ℓᵢ ≤ 512f,       f = (7·144 + 480h)/(512·18)

except on mass at most 1.001·2⁻¹⁴⁴. In each Hölder moment keep only that list's cutoffs and use independence over its grid. No conditional comparison with a response or other images retained is required in this step.

## Passing from the actual score to a response integral

Use the actual spectrum and remaining image cutoffs of bandpass.md. At b let e count the early energies there, n the full nominal count, m=n−e, and let r be the corresponding opening plus high cap with the bit cap added. Here e is zero, one or two. Use the kernels of fcharge.md. For tilt a define

    J_b(x) = max_{i₁,…,iₑ} K_m(x+r+50 Σ iⱼ,a) 2^(−a Σ ℓ_{iⱼ}).

The indices range over the single-energy bins up to their cutoff, with the empty case interpreted as no shift or charge. The script takes the minimum sum of penalties for two bins at a given total, which implements exactly this maximum.

When rejection exceeds 39/40 on the remaining event the sum of conditional prices minus these early penalties exceeds 512(39/40−f). Apply exponential Markov with tilt a/8 and integrate the high bands and then the low groups as in bandpass.md. Retain the early cutoffs until the maximum just displayed can be applied. The early penalties are fixed inside each low group's eighth moment given **just its own** early images. The covered image energies then have the same truncated grid bound as in that proof. With x_b=L_{171b}+M_{171(b−1)}, the remaining expression at the prior is therefore at most

    1.001 · 2^(−64a(39/40−f)) ∏ J_b(x_b)^(1/8).

This pointwise maximization has removed all early products. No independence between the two marginal arguments has been used. One may choose the tilt based on mask grade and prior omissions before T₂, using probability one for expensive grades.

## Measured alternative before T₂

One can include in the same event all histories that pass this test, even if some opening or high-plane caps fail. Let z_b be the actual sum of the six packed response cell energies in physical column b and o_b the actual opening energy. Use the function J_b above at x=0, changing its offset r to z_b+o_b+β_b where β_b=224 on [80,272) and zero elsewhere. For at least one tilt in the script require

    2^(−64a(39/40−f)) ∏ J_b(0)^(1/8) ≤ 2⁻¹⁴⁰.

These data are fixed on the real pre-T₂ observation. Select a passing tilt there, before applying the moment calculation. The preceding bound applies directly on that branch and costs at most 1.001·2⁻¹⁴⁰. No F grid for the response is needed on this branch. Restrict the remaining argument to histories satisfying the individual caps and use those before dropping the indicator. For a numerical check supply the script first with the path to its universal directory and then with a CSV of 512 rows headed column,response,opening, ordered from zero. The last two entries are z_b,o_b. A reported integer of at least 140 at any tilt suffices.

## Seven masks and the physical cycle

Use the comparison grid of fmissing.md. The six masks on rows 16,…,21 and one additional mask give seven available on every retained response side at cell k. Use row 15 for k≥448 and row 22 otherwise. These cells are all in the fifteen-phase stream. The transfer calculation now has two sets of seven masks. Take the larger variance estimate and use the same upper cost on every side. Since the convex majorant is nonnegative and nondecreasing, a factor of two pays for the maximum. For overlaps likewise use twice the union bound.

Make the following substitutions in the one-dimensional estimates of periodcolumns.md. The mask support total is 217, the moment chord runs from 217 to 434, μ=5462, and the diagonal allowance is 169000. The overlap limits are 175 at displacement 64 and 145 otherwise, each failure below 2⁻¹⁵⁹. The high-frequency joint exponents are 42 and 72 respectively. In the covariance formula of frequency.md substitute q=868−s and r=max(217,434−s). Use variance 174000 plus the same sum of weighted covariance bounds on displacements other than 0 and 64. For the transfer use s≤434, c≤min(290,(868−s)/2). The rounded five-mask bound on the one-mask coefficient raised to the fifth power gives an upper bound for seven masks by raising it to 7/5 with upward rounding. Keep the equal mixture with the constant one.

Use the cycle argument of periodcolumns.md with J in place of K and the same p=9 and q=9/8 mixed norm. There is one change of Hölder weights. When the four roles split into exactly two omission classes use equal weights, even if their sizes are one and three. Otherwise use weights given by the class sizes divided by four. For class weight w/4 this means using the upper spline of J^(9/(16w)) and raising the resulting mixed norm to w/4. This follows by the same two Hölder inequalities regardless of the number of factors in the class. The checked floors, before the factor of two and before the omission probabilities, are

    148 108 98
    100  87 77
     87  73 65

## Refining just the single A₁ omission

Use the same omission costs as fmissing.md except when exactly one A₁ chunk is omitted and D₁ is complete. In this case split by the homogeneous degree d from upper.md. If d=1 or 2 one can keep the entire quotient at density q^d on the F comparison. Indeed the codimension of achievable F increments upon imposing the missing readings is at most d, since only d scalar coefficients in the chunk need change in the correction. The separate D₁ correction preserves Q. The tests of this degree precede F and the B₁ substitutions use the full readings as before. On each affine leaf of the retained observations the F marginal is uniform on an affine subspace of codimension at most d. Compare it to unrestricted F, paying q^d and then using the **no-omission** floor. This changes no price of a projection failure, which can still be paid by the earlier omission argument.

For masks in the missing-last-block event of upper.md always pay the one-omission price. For the other masks use the following bounds.

* At d=1 use the previous probability bound 2⁻²⁶.
* At d=2 in the one-chunk case a divisor supported on endpoints must be a double endpoint. With a fixed endpoint the rank-two test of upper.md gives probability at most 2⁻⁵⁸ on the bit grid. Otherwise there is a finite nonzero root. After choosing a nonvanishing initial form there are at most 2047 choices. In one of the two sixteen-position windows of upper.md, one of the two plane maps has sixteen **nonzero** weights at this root, since all sixteen are successive multiples by that nonzero root. In the 29 tests use forward or backward order as appropriate. The maximum atom from these sixteen binary digits is at most binom(16,8)/2^16. Indeed use additive Fourier inversion over the finite extension containing the root and Hölder with sixteen equal exponents. For each nonzero weight its sixteenth absolute moment is the chance two independent sums of eight binary digits agree, since the characteristic exceeds sixteen. Include the vanishing-initial-form cost 2⁻⁵¹² and the density (2³²/q)^256.
* At d≥3 use the degree-three bound 2047³·2⁻⁸⁷ from upper.md plus the initial-form and density allowances. Add the missing-last-block probability 2⁻³⁸. In these cases use the one-chunk floor.

The checker sums these charges, the remaining eight table entries with the old omission probabilities, the two mask comparisons, spectral, cutoff and marginal prices, the earlier exclusions and the retry probability. Its final assertion is an exact rational comparison.
