# Physical input budgets and sparse placements

Use the fixed experiment and geometry in [the bounds](README.md) and [middle.md](middle.md). The indexed layout below follows `pooledcost/twosides/README.md`, `moving/history.hpp`, `moving/points.hpp` and `law/prefix.hpp`, with the six **radix-eight** root slots of `reference/model.py`. All means here precede first-success selection. Extend L1 low and middle through stops and set an out-of-range L1 high digit to zero. Mark a row through 108 if it has a nonzero setup-independent slot in Z0 or E0 or contains a T0 slot of an active root row. This is known before setup. Its residue modulo eight belongs to A. Inactive rows vanish identically.

## Without a sparsity hypothesis

S1 has 110 rows of 256 slots of 2,048 coefficients. An L1 mask uses 31 shifts of stride 16, the same colex law as a raw L2 mask. At a fixed S1 and supports, the L1 response in a lane is a signed sum with amplitudes ≤ 4. In S2, column c of this response contributes cells 48c+k, 48c+16+k and 48c+32+k, 0 ≤ k < 16, holding the three planes at times 8k through 8k+7 of all 16 lanes. Summing over packing weights gives the following upper means of their squared norms.

* Low receives 7,168 by the short signed bound 32 in [middle.md](middle.md).
* Middle receives 4,840 by the short 256-cycle calculation there.
* High receives ⌈224·31·16·n/14,400⌉ where n counts rows through 108 with residue in A, plus one. Indeed |z| ≥ 256|high|−136 ≥ 120 |high| when high is nonzero, and the conditional variance is at most 31·16·n.

E1 row r begins at cell 12288+32r and T1 begins at 15808+128r. For E1, a scalar before expansion is one component of a multilinear polynomial in 12 fresh extension coordinates with Boolean samples from S1. If constant, its digit magnitudes are at most four. Otherwise choose a variable with nonzero slope polynomial, which vanishes on mass at most 11/q⁴ by the degree bound. Off this event the component is uniform. One balanced plane of a uniform field word has mean square ≤ 21.5·2³²/q by the canonical digit grid, with q = 2³²−99. The packed cell mean is therefore ≤ 4,817. See `pooledcost/twosides/local.md` for the exact Boolean layout.

For T1 through 108 use only the relevant half of one live row via the projection in `shifts/argument.md`, as applied in `pooledcost/twosides/setup.md`. On its own good fibers each word is uniform, giving the same 4,817. The joint raw exception over all such half projections is ≤ 218·2⁻²⁸⁹. For the upper price we charge 14,336 on row 109, 224 on physical bit cells, zero on padding and 14,336 on the remaining suffix. [universal.py](universal.py) sums these expectations over the 60 inputs at p+512k, p = 171(j−2) mod 512. Every use in the price is affine with a nonnegative coefficient, after dropping unrelated good restrictions on these nonnegative inputs.

## One occupied matrix entry

Let the sole nonzero entry of the digit matrix be any admitted short polynomial in row i and column t. The root mask has 31 signed ones and ten signed twos at distinct stride-32 shifts. The response has scalar magnitude ≤ 51·64 = 3,264, so L0 coefficients always pass. The sixth radix-eight slot is zero. At least one of the other five is nonzero because multiplication of a nonzero lane by the mask over the rationals is injective modulo X⁶⁴+1, irreducible by Eisenstein after translation. There is no field wrap. For the narrower class take the constant +1 or −1 and require E0 = 0. Only slot 6t can then contribute, in one lane of total squared amplitude 71. Call this the selector case below.

[layout.py](layout.py) constructs 64 upper budgets for the 64 groups of 16 channels, initially uniform within each group. S1 lanes in a strip of a given slot have ℓ complete input times and expected coefficient squares ≤ m. Each output cell has eight times, each input can be reached at most once per output time with inclusion probability ≤ .246, and the 16 lane weights sum to 28. Hence the raw weighted second moment is at most v = 8·.246·28·ℓ·m. The three output bounds used are

    min(7168,v),     min(14336,(v+224·53)/256),     min(14336,v/14400).

This uses d² ≤ z², the short paired-sign correction, and the high inequality above. With several strips entering the same slot the variance contributions add because every sign is independent and centered conditional on supports and the input. Even in one row disjoint strips use disjoint shifts at any fixed output position. The sum of strip bounds dominates the combined bound, paying a repeated constant when needed. The selector slot uses v = 8·.246·71. Each bound is rounded up.

The occupied slots and their costs follow.

1. The five possible Z0 slots start at 6t and can meet one or two rows. Use m = 16. E0 contributes the eleven width-256 chunks starting at scalar 11i·256 in its opening region, whose base is aligned to both 256 and 64 big slots. Each E0 scalar here may be arbitrary, so use 16. This entire term is omitted for the selector.
2. T0 contributes eleven complete slots starting at 16768+11i. The short nonzero root polynomial acts invertibly on the uniform tape by the two-factor lemma in `pooledcost/twosides/setup.md`. Its radix-eight digits have mean square ≤ 5.501. Indeed the lower ten on the full 32-bit grid have mean square 5.5, the last has magnitude at most two, and the field density is ≤ 2³²/q. For the L1 low plane replace the usual cap on these slots with 4,817. The one-slot marginal in `lowcost/activity.md` and `lowcost/low_charge.md` bounds every nontrivial character by 7.189·10⁻⁶ including offsets. The absolute coefficient sum 42.5 gives 224(21.5+42.5·7.189·10⁻⁶) ≤ 4817.
3. Row 109 at column 128 starts the 50,688-scalar quotient region. Q0 uses 11·256 scalars and the general bound 16. A0 uses 11·2048 scalars. The eight B0 quotients occupy 11·256 each and D0 occupies the final 11·256. A0 and D0 are linear in the setup after fixing the earlier coins, so each scalar is zero or uniform and can use 5.501. Only slice b = ⌊i/128⌋ of B0 contributes. Its 255 high words and one terminal zero give 5.501 using the local projection of `pooledcost/slice/README.md`. On the selector branch Q0 and D0 vanish with E0. A0 vanishes by commutation of the formal products with the one constant coefficient.
4. F0 uses 65,536 scalar addresses immediately after these quotients. Each of 32 slots starting at 152+⌊(b+6)/8⌋ has one active 256-entry section. Its 16 times have m ≤ .501 by the uniform B0 reduction on its own good fibers in `pooledcost/twosides/setup.md`. H0 uses 8,192 scalars with the same bit cap by linearity of D0. The next two quotient sections use 1,408 scalars each with cap 16, the two next bit sections 4,096 each with cap one, and the final two quotients 704 each with cap 16. Omit the H0 chain for the selector.
5. Charge E1 and T1 at 4,817 per cell in each potentially active row, including 109. For T1[109] at least one of J₃ = [153,169] and J₄ = [171,183] is free of occupied root columns. At most one varying B0 slice occurs. This is within the four-slice rank bound of `pooledcost/lastrow/README.md` regardless of the size of A. Its bound 2⁻²⁴⁴ applies to the local exceptions. Other live rows use their own half projections. Charging a row twice at a boundary only enlarges the bound.
6. In block 29, Q1 uses p ∈ [192,224). With masks fixed its Boolean polynomial is the high part of the linear combination of the E1 polynomials. A common empty column of all S1 rows exists by the slot counts above. Hence any constant component is zero, and the same fresh-axis estimate gives 4,817. A1 uses [224,352) as detailed below. The first two B1 groups [352,368), [368,384) use only source rows 0–26 and 27–54, respectively. They vanish when untouched by Z0. If touched the group is identically zero or has the fixed nonzero multiplier required by the two-early-B1 argument of `pooledcost/twosides/setup.md`. Use 4,817 there on the same local uniform words with one terminal zero. Charge the remaining quotient regions at 14,336 and the bit intervals [432,752), [768,832) at 224. The last eight padding cells before 848 are charged as a quotient too.

## A1 from one early row

When the possible nonzero Z0 slots are all in one row, this row alone supplies a quantitative bound for all eight digit planes of the 2,048 A1 high words. Otherwise use the full cap. The following calculation uses the original shared setup and masks. We never condition on observed values of other quotients to claim uniformity.

Let N = 2048, h = 16l+r with 0 ≤ r < 16. For a nontrivial field character of word h, first average the chosen row's L1 mask. Apply Cauchy to the remaining variables. Expanding the square introduces two independent masks of this one row. Their difference δ has coefficients δ_v on shifts u = 16v. The other rows cancel even if they depend nonlinearly on the tape. The differing formal expression, as in `pooledcost/twosides/last.md`, is the coefficient N+h of

    δ T1[row] − ∑_c (δ x_c mod (Xᴺ+1)) U_c,

with x_c the row's fixed S1 slots and U_c the setup. For one shift u, the coefficient of tape word j of slot c is

    −[j>h] x_c[N+h−j−u]    if u ≤ h,
     [j≤h] x_c[N+h−j−u]    if u > h.

This follows by expanding the one formal product and cancelling the reduced terms. [matrix.py](matrix.py) checks both contributions at every h against polynomial products. The difference is linear in independent field words at fixed L0. A nonzero coefficient gives zero average character. If they all vanish, the displayed sums vanish over the integers since each has magnitude ≤ 62·4. This holds for each individual slot and therefore after radix-eight reconstruction of Z0.

Choose one nonzero stride-16 lane of the root entry. Its response vector z of length 128 is a rational linear function of the 41 independent L0 signs once the support and magnitudes are fixed. It has rank 41 because multiplication by the nonzero lane is invertible modulo X¹²⁸+1 over the rationals by Eisenstein after translation, and the 41 even shifts are distinct. The zero coefficient event above implies, for this lane,

    ∑_{v≤l} δ_v z_{a−v}       = 0,   a = l+1,…,127,
    ∑_{v>l} δ_v z_{128+a−v}   = 0,   a = 0,…,l−1.

Indeed the first line takes N+h−j in the chosen lane at time a with j>h, and the second takes h−j there with j≤h. The ranges deliberately omit ambiguous endpoints.

Use the trivial bound at l = 127. Otherwise put m = 126−l and reduce the equation matrix modulo two, which lower bounds its rational rank by minors. Let F and G be the binary homogeneous forms of degrees l and m with descending coefficients δ₀ through δ_l and δ_{l+1} through δ₁₂₇. The equations on z₁,…,z₁₂₇ give the F multiples by all degree m monomials and the G multiples by all degree l monomials except one. For nonzero F,G with common divisor of greatest degree d, the full sum of spaces has dimension 127−d. Indeed the kernel of (A,B) ↦ AF+BG is given by the two quotients by the gcd times a common degree d form and has dimension d+1. Deleting one row leaves rank at least 126−d. With F alone it is m+1, with G alone it is l. Composing rank a on the 128 inputs with the rank-41 sign map leaves rank ≥ a−87. Fixing nonpivot signs gives probability at most 2^−max(0,a−87) of vanishing.

[projection.py](projection.py) implements the averaging. If both forms vanish the two supports agree, with probability 2⁻⁹⁸. Agreement on n specified positions costs at most

    shell(n) = min(1, 2⁻¹⁹⁶ ∑_j C(n,j) C(128−n,31−j)²).

This counts pairs in the full shell while retaining the truncated-law denominator. At most

    ∑_{a=d}^{min(l,m)} (2^(a+1)−1)(2^(l−a+1)−1)(2^(m−a+1)−1)

nonzero pairs of forms have common divisor degree ≥ d, by enumerating the divisor and the two quotients. For any fixed XOR pattern of weight 2j the number of ordered support pairs is at most C(2j,j) C(128−2j,31−j). There are at most C(127,2j) patterns since shift 127 never occurs. Assign the largest of these masses first up to the count bound, divide by 2¹⁹⁶ and cap at one to get B_d. A telescoping upper bound on the squared character magnitude is therefore

    2⁻⁹⁸ + shell(l+1) 2^−max(0,l−87) + shell(m+1) 2^−max(0,m−86)
      + 2⁻³⁹ + ∑_{d=1}^{min(39,l,m)} B_d 2^(d−40).

This estimate integrates the L0 signs on the original unselected law, valid here because the L0 coefficient test always passes. [matrix.py](matrix.py) separately checks the row-space and count formulas in small dimensions.

### Converting field characters to balanced digit energy

Let ρ be the square root upper bound just obtained. Translate the canonical representatives by the radix bias 8(2³²−1)/15, giving q consecutive integers u in the 32-bit grid. For plane d put B = 16^(d+1). For 0 < k < B the uniform contribution to the phase exp(2πiku/B) has magnitude ≤ 99/q by completing the grid. The normalized q-cycle Fourier coefficient absolute sum of that phase is bounded by

    1 + 16 min(1, π·99 k/B).

For ξ = k/B the geometric progression gives numerator |sin πqξ| ≤ min(1,π·99 k/B). The nearest q-mode has cost ≤ 1 and the adjacent one costs at most the numerator since its distance on the q-scaled circle is at least 1/2. The other denominators give at most 2H_{q−1}/π times the numerator by 1/sin(πx) ≤ 1/(πx) + 1/(π(1−x)) for 0<x<1. For example the last inequality follows from sin(πx) ≥ πx(1−x) by symmetry and the cubic Taylor lower bound up to x = 1/2. The factor 1+2H_{q−1}/π is less than 16 by H_n ≤ 1+log n. This gives the phase upper bound 99/q + ρ(1 + 16 min(1, π·99 k/B)), capped at one.

For d = 0 use the exact quadratic Fourier coefficients of d² with absolute nonconstant sum 42.5 and mean 21.5. For d ≥ 1 the digit square is bounded by

    (16 dist(u/B,17/32) + 1/2)²

with circular distance. The envelope is centered on the middle of digit bin eight. It dominates each bin by the triangle inequality and has mean 307/12. Integrating twice gives cosine coefficient magnitudes (256+32·[k odd])/(π² k²). Use the first 100 terms and bound the remaining sum by 288/(9·100). [projection.log](projection.log) gives the cell ceilings after multiplying each eight-time sum by 28 and rounding up. Their total is **928,817**, compared with the deterministic 128·14,336. The per-plane average over 16 cells is rounded up for the group budget. [shift.txt](shift.txt) restores the individual differences for pricing.

## Enumerating the sparse bounds

[scan.cpp](scan.cpp) exhausts 1024·2560 placements for each family. Round each group budget up to a multiple of 250. For the mean of M on each side take the smaller of 5,011.091 and the affine estimate (1) in [middle.md](middle.md), rounded up in thousandths. Using the group average here is valid by concavity of the minimum of the two affine functions. Sum over 16 members of every group. Apply the L1 selection factor and additive exceptions from [pricing.md](pricing.md), as in [finish.py](finish.py).

For the separate empty-T1 statistic mark row 109 and the rows containing any of the eleven T0 slots, any of the possible E0 chunks and any of the first five Z0 slots. For the selector omit E0 and retain only the first Z0 slot. Remove groups (28+8r+v) mod 64 for 0 ≤ v < 8 for each such row r. Every T1 slot on every remaining channel is zero by construction. This counts **structural** zeros, without reclassifying accidental zeros after setup or choosing channels based on realized masks. [missing.cpp](missing.cpp) applies the group comparison to these channels with no rounding to a multiple of 250. [finish.log](finish.log) gives all possible counts and ceilings. Maxima of these comparison problems need not be realized by the honest data.

## A limitation of a three-value premise

Use one constant +1 at i = 0, t = 5, the zero ordinary point and matching claim, and the zero ideal setup. Choose the zero Boolean selectors in the next partials. The only occupied S1 response column is 30. The query misses the root entry, and the next selector misses column 30, so E0, E1 and the quotient and bit suffixes vanish. The zero endpoints and zero batch choices have the nonzero tensor factor one as in `reachability/prefix.md`. Take the first possible L0 support with positive signs and the ten twos last. This gives amplitudes 1+[j≥31] at lane times 2j for 0 ≤ j < 41. Take L1 shifts 0 through 15 and 24 through 38 with positive signs. The raw values at times 16 through 23 of lane zero are all eight, and every coefficient passes. Cell 48·30+2 = 1024+418 has eight singleton values −8 after packing. No other nonzero cell has this channel.

At fixed L2 support 0 through 26 together with 64,68,72,76 in that block, output coordinate 76 sees precisely the eight independent signed eights. Its carried digit has masses C(8,j)/256 at j−4 for j = 0 through 8. At most 182/256 lies on any three values. [audit.py](audit.py) checks the two truncated support ranks and this distribution. All prescribed finite ideal values have positive mass. This is a fixed-history obstruction to uniform conditional concentration on three values. It gives no estimate for the mass of those histories and imposes no lower limit of comparable size on an unconditional charge.
