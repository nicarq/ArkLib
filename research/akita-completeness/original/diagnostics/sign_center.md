# Earlier offsets and the mean before exposing signs

For [(75)](sign_carry.md) write C for the nonnegative remaining count.
Use the original prior on the tape, points and three proposals. Expose
everything through X₂, the tape and the actual L₂ supports, before the
930 L₂ signs. Thus the [earlier offsets](offset_tile.md) g are fixed.
On earlier failure the count stays zero. No conditioning on L₂ passage,
coverage, windows, low equations or any price takes place.

Let Rⱼ sum the six response cell energies with the high digit extended
as below off passage. Write μⱼ for its conditional mean over these signs.
The following bound removes the need to assume a small starting mean
on positions covered by earlier raw products. **It bounds the mean of
energy. It does not bound the mean of the price.**

Outside an event of original mass below 2⁻¹⁶⁹, simultaneously

    μⱼ ≤ 23196 + eⱼ,    0 ≤ eⱼ ≤ 17920,
    ∑ⱼ eⱼ ≤ Λ = 8400 N + 8960 M.

In the [nine intervals](joint_masks.md) assign each position to any
eligible raw product covering it, or leave it unassigned. N counts the
distinct grids used and M counts unassigned positions. One whole
product costs one grid even across a boundary. Partial products use
the eight-position grids below. The estimate holds for **all** such
assignments on the good event. With no sources the deterministic
fallback still applies. One may always use the actual μ instead.
No rank restriction occurs in this statement.

## Low means using one earlier product at a time

Use the [early marginal](../universal/marginal.md), fixing the points
and a passing root word independently of setup. For v < 109 the product
is eligible if its fixed row is nonzero or it touches active T₀ data.
Except on a common event of mass below 2⁻³²⁰ each eligible product
admits the stated uniform marginal comparison on its own leaves.
In the eight listed partial cases use only 128 scalar field words at
a time. By [Stock.decompose](../StockSource.lean) at width 256, each
16 consecutive cells starting at a 16-cell block boundary divides into
the two alternating lists of eight cells. Each list contains the eight
digits of the same 128 words. Use 16 such lists per partial product.
Otherwise take the whole 128 cells together. There are at most
101 + 8·16 = 229 grids. The address of cell k in product v is
15808 + 128v + k in X₂. On each comparison extend to the corresponding
uniform radix grid at density at most (2³²/(2³²−99))²⁰⁴⁸ < 1.001.

For these marginal estimates fix the fresh supports independently of
the tape. Drop the restrictions on the L₁ proposal and other readings
only when bounding a nonnegative function of the one grid and supports.
In particular the fact that the offsets may reveal the entire grid
causes no density division. The bound does not assert typicality on
each fixed tape.

Write w = (1,2,2,2) repeated 32 times and Dₜ for the conditional mean
weighted low square at position t. For one site i let x be the
corresponding packed donor cell and S its row's actual 31 tap indices.
Put

    Hₕ = ∏_{a∈S} |cos(πh x[(i−a) mod 128]/8)|.

The balanced low square on the integers modulo 16 has mean 21½.
Its cyclic second difference is 2 minus 32 times the indicator at 8.
Thus each nonconstant cosine pair h,16−h has amplitude
bₕ = 1/sin²(πh/16), with all phases aligned at 8. The sums over odd h
from 1 to 7, over 2 and 6, over 4, and over the unpaired 8 are
32, 8, 2 and ½ respectively. Average at 8 over subgroups of steps
1,2,4,8,16 and take successive differences to see these totals.

Fix the signs of every other row temporarily. The translation has
character modulus one. Each tap in this row contributes its cosine,
with negacyclic wrap immaterial in modulus. Since H₆ = H₂, one gets

    (Dₜ − 5376)₊ ≤ ∑ᵢ wᵢ Bₜᵢ,    Bₜᵢ = ∑_{h odd, 1≤h≤7} bₕ Hₕ + 8 H₂.

Here 5376 = 224(21½+2+½). Only linearity of expectation across sites
is needed.

On the comparison grid condition on all packed parities. The upper
three bits modulo 16 of every packed entry are independent uniform.
Indeed [Stock.pack](../StockSource.lean) has 32 singletons and 48
disjoint signed sum/difference pairs. Each pair maps uniformly onto
the pairs of equal parity, with two preimages. For any odd h, multiplication
by h permutes each parity class and preserves H₂. Convexity with
weights bₕ/32 bounds the conditional exponential moment of B by that
of 32 H₁ + 8 H₂ at the same positive rate.

Among the 31 distinct input sites let u be odd and k = 31−u even.
For an odd site the H₁ factor is at most .924 or .383 equiprobably
and the H₂ factor is at most .708. For even sites the two factors
are bounded by (1,1), (0,1), (.708,0) with probabilities ¼,¼,½.
The [integer check](sign_center.py) enumerates these multiplicities
for each u. It rounds 2ˣ upward on each unit interval by its chord.
At s = 11/8 this gives E[2^(s B)] ≤ 1.0078207 = m uniformly in parity.

Across n cells each independent upper part participates in 31 factors.
Generalized Hölder with exponents 62/wᵢ gives

    E[2^(s ∑ₜᵢ wᵢ Bₜᵢ / 62)] ≤ m^(224 n / 62).

Indeed integrate one independent input at a time. For factors that
read it the reciprocal exponents sum to at most one. Apply ordinary
Hölder with any unused fraction assigned to the constant one. Replace
each participating factor by its norm in this variable. Iteration
gives the claimed product of norms. This works with repeated supports
and with different supports in the same grid.

Thus the probability on the good marginal leaves of excess sum over
8400 is at most

    1.001 (m^(224 n) 2^(−s·8400))^(1/62) < 2⁻¹⁷⁷.

The checker verifies this for n = 8 and 128 by integer powers. Rates
5/4, 11/8, 7/5 and 3/2 give sufficient whole-grid cutoffs of 8790,
8216, 8298 and 13470 by the same calculation. Union over the 229
comparisons and add the earlier exceptional mass. Summing any subset
of positive parts costs at most the corresponding grid total, even
when the assignment depends on the offsets. Unassigned lows use
224·64 − 5376 = 8960 each.

## The other two planes for fixed supports

At each site write Y = ∑ cᵢ εᵢ with |cᵢ| ≤ 16 and independent fair
signs. Extend the middle and high digits by

    m(Y) = floor((Y+136)/16) mod 16 − 8,   h(Y) = floor((Y+136)/256).

Apply only the **singleton** portion of the
[middle proof](../universal/universalmean.md) to the actual coefficients.
Specifically take T′ = ∑ L(|cᵢ|) over present taps. For T′ ≤ 3/8,
E m² ≤ ∑ cᵢ²/64 ≤ 3320 T′/64. Otherwise the first characteristic
is at least exp(−T′), the third is nonnegative, and at each other
frequency the modulus is bounded by the product of
exp(−(1−max(¾,|cos(2πhcᵢ/256)|))). Convexity with weights L/T′
gives the singleton bounds checked by validate(a,−1,limit) in
[universalmean.py](../universal/universalmean.py). This gives
E m² ≤ 24.30 and a weighted cell bound of 5444 without averaging
any supports. No arbitrary translate is used for this plane.

For every |Y| ≤ 930·16 the checker verifies 42325 h² ≤ Y² + 27925.
Each tap rotates one packed cell of energy at most 14336. Cross terms
vanish by the independent signs, so the weighted mean high energy is
at most (2·930·14336 + 224·27925)/42325 ≤ 778. For each plane b the
column is 3t+b modulo 512, with two cells per column. Therefore
2(5376+5444+778) = 23196, with eⱼ the two positive low excesses.

## Quantitative use and limit

If Rⱼ ≤ μⱼ + dⱼ with nonnegative **integer** allowances, bound Rⱼ by
23196 + dⱼ + floor(eⱼ). For each j take the largest price increase
per extra integer unit over 1 through 17920 starting at 23196+dⱼ
and actual gⱼ. Only the first integer of each new ceiling needs a
test. The base sum plus Λ times the largest slope bounds U. The
rounding here uses integrality of Rⱼ. It cannot be used for arbitrary
real arguments. With nine whole grids, constant g = 500 and d = 4999
this clears T. At g = 560 the same check clears T for d = 1999.
These are deterministic sensitivity checks, not claims on the offsets.

Run `python3 -B diagnostics/sign_center.py` from original. The calculation
checks constants, including the existing singleton certificate. The
marginal argument and the Fourier and Hölder deductions are written
proofs. The cost of dropping the bad grids in (75) is less than
512·511·2⁻¹⁶⁹. Controlling fluctuations jointly with the earlier
offsets on the remaining histories is still necessary. All original
passage indicators, coverage, q₀, the minimum count, (33) and downstream
first-passing accounting are unchanged.
