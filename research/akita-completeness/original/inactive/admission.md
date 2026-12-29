# L3 when every direct source before row 109 is absent

Fix the original [coefficient experiment](../Challenge.lean). Use a fixed input and ordinary query, one shared setup, the actual support sampler and one fresh proposal at each of the first three levels. Write S for three passes. Use [capacity](capacity.md) to define a, the number of occupied source residues among X₁ rows 0 through 108. This is structural activity defined at the root proposal, before seeing the setup. It is not the rank of a setup matrix.

**Which hypothesis does this eliminate?** No bound on the L2 output is needed from the remaining argument on a=0. The following bound is on the original fresh law and is uniform over requests.

    Pr[S, a=0, admission(3,X₃)<1/40] ≤ .907 · 2⁻¹³⁶.

Here and below a statement about a with no root pass is immaterial. This is a written proof with arithmetic checks, separate from the Lean proof of the transfer from fresh to reached probabilities. It leaves **a>0** open. By [DrawLaw](../DrawLaw.lean), .085·2⁻¹³⁶ suffices for the remaining fresh mass. If the fixed input excludes the two-block case one can use .984·2⁻¹³⁶, and if a=0 is impossible the full .992·2⁻¹³⁶ remains. The three pass events account for the actual first-passing nonce via [the transfer](../universal/outputlaw.md). Neither the conditional distribution of a successful witness nor its independence from the setup is assumed.

## Reduction to two native packets

At a=0 the entire prescribed prefix of 16,768 slots vanishes. Thus the integer root response is zero, as are all root openings, by recomposition. All nonzero native blocks belong to {1013,…,1023}. Let G be their set and N its cardinality. The empty case has a zero witness throughout, as in [Zero](../Zero.lean). One nonzero block cannot cancel by the unit argument in [pairgap](pairgap.md).

For N≥3 apply [the root atom calculation](../universal/orbits.md) on the additive group of **all** 2,560 ring slots together. This avoids assuming that three active blocks meet a common slot. A single active block maps the expanded mask to that vector injectively and additively by any unit slot. Consequently the second and fourth moments of its characteristic over uniform characters are the same equality counts as for the masks alone. The second is 2⁻¹²⁸, the fourth below 2⁻¹⁵⁸ by [rootatom.py](../universal/rootatom.py). Orthogonality and Hölder with exponents 4,4,2 on three factors give at most 2⁻¹⁴³ for a zero response. Other factors have modulus at most one. This pays the whole branch for those inputs.

Henceforth N=2. Restrict the fresh law to root pass and a=0 and **multiply it by 2¹²⁸**. Call this measure ν. Its mass is at most one by [pairgap](pairgap.md). Do not renormalize any of its fibers. The root proposal need not be uniform after the restriction. This point matters for [the averaged A₀ estimate](aggregate.md).

## An event of mass at least 1/304

Use the exclusions listed below. Let A be the remaining part of S on which the L3 admission is below 1/40. The [Fourier table](../l3/review.md) says that at every point of A the average over j<512 of U(Vⱼ) exceeds .975. Here U uses upward rounding in units of 50, in ordinary probability units, and Vⱼ includes the binary allowance of 224 on columns 80 through 271. Suppose ν(A)≥1/304. All conditional expectations below use ν restricted to A and normalized by ν(A). An unnormalized kth moment at most cᵏ gives a conditional kth norm at most 304^(1/k)c, regardless of what determines A.

## The actual response contributions

For a physical response cell p<1024 write Qₚ for the weighted energy of the **integer** prospective L2 response and Dₚ,Mₚ,Hₚ for the weighted energies of its low, middle and high digits. Weights are (1,2,2,2) repeated, so these are precisely the squared norms after packing. On passage, the bounds for the middle and high digits are

    Mₚ ≤ (√Qₚ/16+√56)²,       Hₚ ≤ Qₚ/120².

Indeed middle rounding costs at most one half per coefficient, and balancing cannot increase absolute value. For the high digit use floor((z+136)/256), whose magnitude is at most |z|/120. These inequalities pass to conditional kth norms by Minkowski, using the 2k norm of √Qₚ. Each digit plane is also bounded by 14,336.

Use k in {4,6,8,10,12,14,16}. The [directional estimate](../universal/direction.md) gives an unnormalized kth norm bound for Qₚ by summing γₖ times the kth norms of the individual Gaussian quantities ‖C(x)ᵀ√W G′‖². Here x is the actual packed row in X₂ at p, G′ an auxiliary independent standard Gaussian and C(x) negacyclic multiplication. Use the first column of γ throughout. The only mask independence used here is that the prospective L2 masks are fresh at X₂. Drop later indicators in the nonnegative comparison. The following entries give the individual bounds implemented in [cellcaps.py](cellcaps.py). They can use **different** marginal laws. Its `unpack` counts each contributing row, even when two rows have the same type.

* For every raw T₀ slot at c=7+11(g−1013)+u, g∈G and 0≤u<11, use [rawlaw](rawlaw.md) for the low and middle cells. There is only one active row of X₁. The high cells are omitted after the common exclusion.
* On c=129…140 use [middle](middle.md) for the middle cells. For the low cells through k=8 use [aggregate](aggregate.md) at c=130…138 and [ray](ray.md) at the three ends. Other low entries may use the maximum.
* For c=153…184 use [binary](binary.md). For c=190…192 use [compression](compression.md), including its reduction at 192 to the same binary estimate.
* On c=150,151,188,189,194 use the maximum on the low plane. On the middle plane use `sparse` with respectively 128,128,32,56,44 possible taps per output. The final B₀ upper slice starts at 150·2048 and ends before 152·2048. The two active upper compression fields start at 188·2048+1536 and 194·2048+256 and have lengths 11·128 and 11·64. All positions here are relative to row 109.
* Row 15 cells 416…447 can use the maximum. Row 29 has T₁[109] at 64…191. Use the uniform direct estimate by [pivot](pivot.md). A₁ at 224…351 has [the marginal comparison](qone.md), with the last word forced zero. When G={1013,1014}, use the maximum on offsets 13,14,15 mod 16 there because up to four other words can be omitted. At 752…759 and 760…767 use [the two upper projections](hy.md) with a last zero. In the latter allow two additional arbitrary words, using the square-root correction in [rawlaw](rawlaw.md). These digit positions are the respective eight planes of a 128-word source.
* The binary entries of row 29 can use the trace bound with ‖x‖²≤224. Only cells 432+8i+6 and 432+8i+7 for i=0,…,31 can be active in the first 256-cell bit field. The other binary cells lie at 688…751 and 768…831. Pay the maximum on 192…223, 400…431 and 832…839. Cells 352…399 are zero from the first three inactive B₁ slices.

The maximum just used is 224·14336·(k!)^(1/k) by the [trace comparison](middle.md). To check `sparse`, at any fixed scalar output enlarge supports to all weight-31 sets with the original denominator 2⁹⁸. For n possible taps the weight at j selected possible taps is bounded by binom(n,j) binom(128−n,31−j)/2⁹⁸. Given their locations the 2k moment of the signed integer sum is at most 4^(2k) E(Σεᵢ)^(2k) with j independent signs, by the even expansion. Alternatively just take 31 possible signs with no support enlargement. If L bounds the 2k norm of the resulting integer scalar, the middle digit has 2k norm ≤1/2+L/16. Sum the weighted squares by Minkowski and apply the trace comparison. All estimates precede L2 selection.

For Dₚ use [rawlaw](rawlaw.md) at any available low raw T₀ or direct digit cell, with the smallest permitted density bound. An omitted word, including a forced zero, costs a factor 16 in density. This follows by domination of the marginal raw digit block even if the omitted word is determined by all retained values. The remaining row masks may give translations depending on that whole digit block. If there is no such cell use Dₚ≤14336. Otherwise charge 4816 and a variable (Dₚ−4816)₊ capped at 9520. The orders for the two kinds of response bounds are chosen separately before observing A.

## Fixed lists of products and openings

The [column map](../columns.md) reads response pairs p,p+512 at p=171(j−d) mod 512 separately for each plane d. The opening of row b occupies columns 8b…8b+7. Image band i in that row occupies the eight columns of tile (30+10b+i) mod 64. Take the possible rows B of [pairgap](pairgap.md) with the high planes removed. Use the slightly larger B computed there even though `unpack` removes inactive slices inside those rows.

Pay 14336 for the opening of row 6 and for at most two image products. Here the choice of unpaid list in [bands.py](bands.py) can be made from the **fixed input alone**, which is needed for the averaged A₀ bounds. Use h and I of [pivot](pivot.md). If h=0 and I is empty, charge band 0 in rows 9 and 15. Otherwise on the good event only one of these losses is possible.

* By [sharpen](sharpen.md) and [compact](compact.md), among rows 0…5,7,8 the only possible loss is row 4 when the sole contributing packet there is 1022. Necessarily 62∈I⊆{62,63}.
* In nonzero row 6, [lane](lane.md) forces 33∈I for loss. No occupied group can include 62 since the last possible slot is c=140. In fact the active indices are at most 37. Row 6 vanishes if the two root masks are proportional.
* When h>0, loss in row 9 requires 6∈I⊆{0,1,6,7} and loss in row 15 requires I={26,27}. For h=0 neither has a high group, so a nonempty I permits correction.
* All ten products in row 29 are paid by [bands](bands.md).

The necessary conditions are incompatible and refer only to the native support. Select the one possible loss when present even if the product might vanish.

For each b≠29 group all paid image bands other than h together and take a paid h alone. For b=29 use one group of ten. For b≠29 a single native pivot in band h repairs arbitrary simultaneous changes in the other bands. If h=0 the higher bands have zero native coefficient and need no repair. The rank and nonzero cell tests in [pivot](pivot.md) give separate free coordinates in different paid bands. A paid h can use the individual comparison. Thus each group separately has the independent field comparison on its successful test, which depends on the multiplier held before changing the setup. This gives at most ρ¹²⁸⁰ times the independent digit grid on nonnegative tests, ρ=2³²/(2³²−99). One packed plane has grid energy X, a sum of 32 uniform radix-16 digit squares plus 96 doubled squares.

For each b≠6 in B, use [op](op.md) and [nine](nine.md) for the eight four-lane blocks of [star](../universal/star.md). Remove the critical points of each chosen four-axis minor at cost 36/q⁴ per block. On a single block the sixteen field words have density at most 24 on uniform. Thus its eight digit planes have the independent grid comparison at cost 24ρ¹⁶. In one plane the opening energy is a convex combination of the eight quantities Z=14 times the unweighted sum of sixteen squares in that block. The weights are w_g/14, g=0,…,7, with w_g=1 for g=0,4 and 2 otherwise. They are the same for all eight planes of the tile.

At a structurally zero image row or opening use independent uniform field words as dummies for those products. These only increase the upper score. Truncate at X≤7100 and Z≤14·840, also for the dummies. The separate marginal tests above bound the discarded mass by

    1.0001 (800 Pr_grid[X>7100] + 24·640 Pr_grid[Z>11760]).

Each single comparison is used by first retaining only its own eligibility and cutoff, dropping all other restrictions. The zero and nonzero alternatives are known on its prior observation. The same constant bounds their mixture. No joint law across different comparisons is asserted.

## Pricing an event without an independence assumption

Write n and o for the counts of paid images and of a paid opening in a column. Let B₀′ be the deterministic charge there, including any constant part of D. Call the response variables Xᵢ with cap Cᵢ and conditional kth norm bounded by xᵢ, with order kᵢ allowed to vary. Their cap can always be used in full. The paid energy Y is the sum of n image variables and the possible opening. The following calculation bounds the conditional expectation of U on A.

Let g start with U[14], U[14] in billionths and extend by gⱼ=max(U[j],2gⱼ₋₁−gⱼ₋₂). Interpolate linearly and extend the last slope forever. The resulting convex function is the maximum of lines i↦c+pi with p≥0. In units of 1/(50·10⁹), the table at energy v is bounded by the maximum of

    50c + p(v+50).

Indeed v/50+1 covers the energy rounding, and the final value of g covers the saturated table. Fix α>0 in advance for this column. Subtract from every line the **same** variable payment

    Σᵢ α (Xᵢ^kᵢ − xᵢ^kᵢ)/(kᵢ xᵢ^(kᵢ−1)).

It has nonpositive conditional expectation on A. Hence it suffices to upper bound the maximum after subtraction. Omit zeros and charge any deterministic caps directly. For each other response variable maximize its part separately on [0,Cᵢ]. At slope p this gives

    (xᵢ/kᵢ) [α+(kᵢ−1)p(p/α)^(1/(kᵢ−1))]

when xᵢ(p/α)^(1/(kᵢ−1))≤Cᵢ. Otherwise it gives

    p Cᵢ + α (xᵢ^kᵢ − Cᵢ^kᵢ)/(kᵢ xᵢ^(kᵢ−1)).

This follows by differentiation, including p=0 by continuity. Round the fractional power up on the 2⁻²⁰ grid and each charge up to an integer. Take α to be at least one and otherwise the guide slope at the bin containing B₀′+Σxᵢ+n·5320+o·7950. This particular choice affects efficiency only. Together with the constant and line intercept, the resulting maximum is an increasing convex function H(Y), defined even for negative arguments. The integer line intersection check in `hull` gives its value at integer arguments.

If n=o=0, take H(0). Otherwise put s=2n+7o and y=n·5320+o·7950. For each paid image X charge

    (2/s) H(y + ⌈(X−5320) s/2⌉).

For the possible opening use the weighted average over its eight four-lane blocks, weights wᵢ/14. In each block take Z to be 14 times the sum of the 16 digit squares in the column. Charge

    (7/s) H(y + ⌈(Z−7950) s/7⌉).

Before rounding, the arguments average to Y with exactly these weights. Jensen and monotonicity give an upper bound. Maximizing the response terms first is important here. We never multiply a response moment by an independent image moment.

Group all eight opening columns for one g. Its cost bound below is the same for each g, so the weights sum out. For an image group use all eight columns of each of its bands. Write B for the sum of the corresponding charges in ordinary units. Let mⱼ(t) be the single-coordinate grid expectation of 2 to the power t times that charge, **multiplied by the cutoff indicator**. The grid factorizes on this one group. For each t>0,

    2^(t E_A B) ≤ E_A 2^(tB) ≤ 304 β ∏ⱼ mⱼ(t),

where β=ρ¹²⁸⁰ for images and 24ρ¹⁶ for a four-lane opening block. The right inequality drops all conditions except this group's comparison and its cutoff indicators. This is why selecting the charged list in advance matters. No cutoff probability is divided out. Use the minimum over the rates r/16 in [admission.py](admission.py) of

    (L + Σⱼ log₂ mⱼ(t)) / t

with L=8451/1024 or 13145/1024 respectively, both rounded up from log₂(304 β). Add the groups' costs and the ungrouped H(0) terms.

## Reproducing the bound

The image counts use [orderprice](../universal/orderprice.py) at n=1. The opening counts are sixteen convolutions of uniform digit squares. Round the truncated energies upward to the last point of each bucket of 100 for X and 7 for Z/14, starting at zero. The exact denominators remain 2⁵¹² and 2⁶⁴. Round the exponent in each logarithmic moment up on the 1/1024 grid.

For 0≤i≤1024, `powers` verifies both inequalities defining the floor of 2⁴⁴·2^(i/1024). Use the floor plus one as the mantissa upper bound. Shift to the largest integer exponent in the row, with one unit per bucket for right-shift rounding. Normalize the sum upward to a 44-bit fractional mantissa and take the first tabulated lower bound above or equal to it. Restoring the scale and the denominator gives the rounded logarithm. The computation uses integers throughout this step.

Across 2,225 lists and pairs the largest bound on the conditional mean score is

    24179849751803 / (50 · 10⁹ · 512) < .944525381,

attained by the calculation for G={1016,1022}, h=0, with band 0 of row 4 charged at the maximum. This contradicts the pointwise lower bound .975 on A. Thus ν(A)<1/304.

## Accounting on the original law

The excluded ν-masses in [the replay](admission.py) are bounded as follows.

| Source | Upper bound |
|---|---:|
| [High responses](pairgap.md) | 48·2048·2⁻³⁰ |
| Earlier tests in [pivot](pivot.md), [sharpen](sharpen.md), [compact](compact.md) and [lane](lane.md) | 2⁻⁵⁰ |
| [Band tests](bands.md) | 46·10⁻⁹ |
| [Six bases](bases.md) | 2⁻¹⁶ |
| [A₁](qone.md) and [upper projections](hy.md) | (13+16)·10⁻⁶ |
| [Opening tests](op.md) and [row 9](nine.md) | (72+17)·10⁻⁶ |
| Critical points | 80·36/q⁴ |
| Grid cutoffs | < .000025239 |

Their sum is below .000251. Undoing the scale, the two-packet mass is at most

    2⁻¹²⁸ (1/304 + .000251) < .907 · 2⁻¹³⁶.

The N cases are alternatives for a fixed input, so their bounds take a maximum. To apply the stopping rule, first add back the fresh event with a>0. Only the combined L3 failure event has been transferred here, since a depends on the root draw. This proves no statement conditioning a successful nonce on a later stage.

Run `python3 -B admission.py` in this directory or select `inactive_admission` with [replay.py](../replay.py). The component estimates use `source_support`, `inactive_gaussian`, `inactive_rank`, `inactive_bits` and `inactive_openings`. The Lean files and the numeric replay are distinct checks.
