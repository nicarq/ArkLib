# Removing the entire opening condition from the L3 comparison

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use the fixed admitted input and query of [the earlier L3 estimate](../l3/earlier.md). Keep the eleven designated donor blocks and the early tests of [donor.md](../rank/donor.md), including both of its root assumptions. Keep surjectivity for every indicated group on the actual pre-T₂ kernel. Use the norm of the fixed contribution including donor means as in [shift.md](../l3/shift.md), with the displayed ceiling in **each** paired column. All these conditions are on the original process. No test on any opening energy is required.

| Group g | Tilt a | Norm ceiling N | Hölder weight t |
|---:|---:|---:|---:|
| 32 | 8 | 7,500 | 41/100 |
| 64 | 5 | 9,000 | 11/25 |

For either row the joint probability of reaching L3, satisfying these conditions and exhausting all L3 proposals is **less than 2⁻¹⁴⁵**. The same bound holds with one-proposal rejection above .975 in place of exhaustion. The conclusion does not bound the probability of failing the rank or fixed-contribution tests. This is a written calculation for the unmodified ideal experiment.

## The remaining expectation

Use [early.md](early.md) with precisely the low-plus-high replacements in the last section of shift.md. The tilt may be chosen as in the new table since the previous comparison uses only a positive tilt and b=512/g a power of two at least four. In bits set

    L(n,r,k) = charge(shift.price(n,r,a,k,N)),
    L₅(v) = L(5,50⌈v/50⌉,b),     L₄(v) = L(4,224+50⌈v/50⌉,b),
    c = L(5,0,b),                 d = L(5,224,b),
    B = 120d+240c + max(0, 64(L(5,0,b/2)/2−c), 16(L(5,224,b/2)/2−d)).

Here charge is the certified upper logarithm of early.py. The protected-face argument of early.md absorbs 88 openings together with their response prices. It leaves the product

    P₅ P₄ = 2^(Σ_{j<80} L₅(oⱼ)) · 2^(Σ_{80≤j<240, floor(j/8) not a donor} L₄(oⱼ))

to average, times the fixed factor 2^(B−.975ag) and the earlier small comparison factors. The first product reads ten whole rows of Z₁ digits. The second reads nine other rows. They share the **same** fresh L2 point. Separate them by Hölder with exponents 1/t and 1/(1−t) after integrating all T₁ donor positions. The P₄ estimate requires only that the remaining packed rows be bounded at Boolean vertices, and that the point is fresh before computing the openings. The comparison preserves these facts. In particular, the other rows need not be fixed when bounding P₅.

An additional small exceptional set below depends only on the data producing S₁, the chosen L1 proposal and the L2 point. Remove it on the original law, before the T₂ bound. Carry its good indicator into the P₅ factor of Hölder. It survives the T₁ comparison because it is determined by the root readings, S₁, proposed masks and point. Drop all point restrictions in the P₄ factor and all the earlier point restrictions except this new one in P₅. These are nonnegative upper bounds on joint mass. No division by the probability of a test is used.

## Freshness for the first ten rows

Write q=2³²−99, K for the degree-four opening field, Q=q⁴, η=2³²/q. Use [StockSource.lean](../StockSource.lean), [StockFold.lean](../StockFold.lean) and [StockSampler.lean](../StockSampler.lean). To estimate P₅ alone discard any remaining rank and norm indicators after using their consequences. The T₁ comparison preserves S₁, Z₁ and the L1 proposal and integrates to at most unit mass after its density charge, before any later tests. Only these preserved variables and the fresh L2 point are needed here. The [first-passing bound](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) replaces the selected L1 proposal by a fresh one at price at most 1.01. As a function on all proposals, extend the three Z₁ planes using the balanced digits of the **integer** response, without first reducing it in the field. This agrees on passing proposals since the admitted interval is [−2184,1911].

Use exactly the initial comparison in donor.md. Outside its root failure allowance 2⁻⁹⁶⁹ the root formal B₀ and the actual aQuotient can be frozen as independent auxiliary readings when averaging the T₀ digits, after dropping the good indicator. Consequently the root suffix is fixed when varying those digits. The original root choice and point are fixed first. Use the centered 32-bit grid for T₀ at density η^(2048·1024)<2. Each independent word has ten independent low digits −4,…,3 in radix eight. The last digit has four equiprobable choices given the lows, depending only on the sign of their weighted sum. In particular knowing digits 8 and 9 fixes the choice of set unless both vanish.

A response column c of Z₁ supplies the 48 packed cells numbered 48c through 48c+47 in S₂. Plane i has cells 48c+16i+h with 0≤h<16. For a row r<10 split its 1024 cells into quarters of 256. In quarter e put m=64r+16e. The complete column triples in this quarter start at local groups of sixteen indexed by

    ℓ ∈ {0,…,13},   ℓ ≡ −m mod 3,   c = (m+ℓ)/3.

There are four or five such columns. Each of the four bits of ℓ takes both values on these starts. Every c chosen anywhere in this construction is distinct.

In S₁, big cells of 2048 entries numbered 16768 through 28031 are T₀ digits, in eleven-plane groups of width 256. For each chosen c pick the first row b in 66,…,108 with 256b+c−16768 divisible by 11. Such a row exists as 256 is prime to 11. Big cell 256b+c uses planes 0,…,7 of 256 independent T₀ words. The chosen word groups are disjoint. Freeze all other T₀ digits, **including** planes 8,9,10 of each chosen word. Vary only these chosen big cells. Given these frozen data, each cell affects just its own Z₁ column in the first ten rows. The laws on different word groups remain independent.

For estimates of events under this conditional law one can pay for the top restriction **after** averaging the frozen data. More precisely, in one quarter suppose an event has probability ≤u under independent uniform varying low digits for any fixed frozen data and any fixed auxiliary parameters. These parameters may include an independent copy drawn conditional on the same frozen data. Then its probability averaged over the frozen data is at most

    A u,     A = (257/256)^(5·256).

Indeed for each word the mass of any compatible top at given lows is 1/4. With digits 8 and 9 fixed, sum this upper mass over four possible tops or over five if both digits vanish. The latter case has probability 1/64 before drawing the top. The factor per word is therefore at most 1+1/256. Conditional auxiliary draws can be integrated first at fixed tops by uniformity of the bound. For events involving two such quarters the same argument gives A². These factors enter only the collision estimates below.

Each L1 mask has 31 signed entries at stride sixteen. In every residue modulo sixteen, its negacyclic multiplication on the 128 inputs of one column is invertible modulo eight. Modulo two the modulus is (X+1)^128 and the multiplier takes value one at 1. Thus its determinant is odd. Under uniform varying digits the entire 2048-entry Z₁ column is therefore uniform modulo eight, independently across the chosen columns. Its low balanced radix-16 digits retain these residues. Their full lifts need not be independent. Also, even under the true conditional law, distinct residue classes use disjoint word groups since each word contributes at positions differing by 256.

## Two-word projections and small-box constraints

For k=0,…,15 the physical outputs at k+16j, 0≤j<8, arise by the invertible packing of two logical K lanes as in [opening.md](opening.md). Use the four fixed pairs j=0,1 then 2,3 then 4,5 then 6,7. A nonzero prime-field linear combination of either pair's two outputs defines a nonzero linear functional of the two K lanes. By nondegeneracy of the trace pairing it evaluates as

    Tr(Σₛ λₛ vₛ),        vₛ = α xₛ + β yₛ,

where xₛ,yₛ are the two lane inputs and α,β in K are not both zero. The λₛ are the actual multilinear endpoint weights. In particular vₛ has rank four over the prime field on the eight raw digits at cell s. Within a column these digits before packing have offsets 128h+4k+a and 128h+4k+64+a for a=0,…,3. They are disjoint across the sixteen h within the low plane. For distinct k modulo four the sets of stride residues are disjoint as well.

We use the following elementary counting fact. A prescribed K equation of rank four on n=8 or 16 raw digits in [−8,7] forces at least d=3 or 2 respectively independent rational affine equations on its solutions. If the solutions had affine rank at least h=n−d+1, take h independent differences from one solution and an h by h minor with nonzero determinant. Its rank modulo q is at most n−4. Thus q^(h−n+4) divides its determinant, by row elimination modulo q or integer Smith form. Hadamard bounds its absolute value by (15√h)^h, strictly smaller in both cases. This contradiction proves the assertion. The integer points of a rational affine subspace of codimension ≥d occupy at most 8^(n−d) residue classes modulo eight. Indeed, subtract one integral point and take a free integer basis of the intersection lattice, whose rank is at most n−d. Thus each such local condition costs at most 8^(−d) under uniform residues. Disjoint local conditions within a column multiply this bound even for dependent lifts.

## Two independent quarter contributions

Fix a row, one of its 64 two-word projections and a nonzero frequency in the prime-field plane. Take two opposite quarters, either 0 and 3, or 1 and 2. Consider just their contributions from complete columns, with all frozen variables and the point held fixed. The inputs of different quarters are independent conditionally. For one quarter subtract an independent copy at the same frozen data and form the K-valued multilinear polynomial f on eight variables whose Boolean values are the differences of vₛ for the contributing cells, zero elsewhere. This represents the difference before multiplying by the two high-axis factors. Call the second quarter polynomial g.

The probability that a quarter polynomial is identically zero is at most

    Z = A · 8^(−3·4·16).

Fix the copy, then require zero at all sixteen low cells of each of at least four columns. Apply the preceding counting argument. The probability that both vanish is at most Z² by applying the bound to disjoint varying words with both copies fixed and paying A².

For a specified nonconstant irreducible factor L of a nonzero f, the event L divides g costs at most

    R = A · 8^(−min(2·4·8,3·16)).

Here L can depend on the frozen data and the other quarter. To see the bound, write D for the axes used by L. Since g is multilinear, its cofactor uses none of these axes, by additivity of degree in each variable. The zero polynomial also satisfies the following constraints.

* If D includes a low bit of h, pair the sixteen low-plane cells of each column by flipping that bit. For fixed remaining bits both values of g are a common multiple of the two prescribed values of L. Hence there is a nontrivial homogeneous K-linear equation on those two values of g, also when both values of L vanish. With the copy fixed this has rank four on sixteen raw digits. The eight disjoint pairs in each of at least four columns give the first exponent.
* Otherwise D uses only bits of the group index ℓ. Choose the numerically smallest bit pattern on D where L is nonzero, using the ordinary place values of the bits. It exists by multilinear interpolation. Every group with another pattern either has zero g or has g determined by the group with that smallest pattern and identical complementary bits. In the latter case the determining group is strictly earlier. At least one complete low group differs from the chosen pattern because each bit takes both values. Its sixteen low cells are prescribed once preceding columns and the copy are held fixed. Earlier groups can only involve earlier columns or fixed data. This gives the second exponent.

These bounds are uniform in the auxiliary choices before the top charge. There are at most eight factors of f, by total degree. For nonzero f,g sharing a factor the common zero probability at a uniform lower point is at most 8/Q by Schwartz–Zippel. The same bound applies if exactly one polynomial is zero. For two nonzero coprime polynomials it is at most 1024/Q². Indeed, ignore a nonzero constant case and change coordinates to a direction where both top homogeneous parts are nonzero, possible by their degree sum ≤16. Their leading coefficients in this direction are nonzero constants. The resultant is nonzero by coprimality and Gauss's lemma. Its degree is at most 128 by the Sylvester determinant of size at most sixteen with entries of degree at most eight. Outside its zeros there is no common root in the last coordinate, and on each zero fiber there are at most eight. Thus the total common zero probability is bounded by

    J = 1024/Q² + (8/Q)(2Z+8R) + Z².

To relate this to the conditional two-word law, hold the eight lower axes fixed. The two upper weights are either ((1−x)(1−y),xy) or (x(1−y),(1−x)y) for uniform x,y in K. Both maps have fibers of size at most two, since the first pair specifies sum and product and the other follows by flipping one axis. The conditional squared absolute characteristic function of the sum is the product of the two quarter squared absolute characteristic functions. This is nonnegative, so averaging over the two weights costs at most twice the average over independent uniform K weights. For each quarter, orthogonality of the trace character on K turns the latter average into the collision probability that its difference polynomial vanishes at the lower point. Therefore the conditional chi-square divergence from the uniform two-word law, averaged over frozen data and point, is bounded by Parseval by

    2(q²−1) J < 2⁻¹⁸⁰.

This argument has used independent weights only in a nonnegative majorization. The actual common point is unchanged.

Require divergence ≤2⁻¹² for each of the two opposite-quarter sums in each of the 10·64 projected pairs. This is the new good indicator. Markov and the union bound cost less than 2⁻¹⁵⁷ before the T₀ density and L1 selection charges. At any good fixed data and point, the two sums use disjoint varying words, so their laws convolve. Their normalized densities minus one have L² norms ≤2⁻⁶ each. Cauchy on the convolution gives a **pointwise** density bound 1+2⁻¹² for the full projected pair, uniformly under translations. All remaining cells of this row are fixed for the first-ten-row calculation. A choice of one pair for each residue k modulo four in each row gives forty independent pairs conditionally, since both the chosen columns across rows and the residue groups within a row are disjoint. The good indicator depends on the frozen data and point alone.

## Charging both factors

For n=4,5 let Uₙ be the increasing convex majorant of Lₙ computed in first.py. Take the lower convex hull of the tabulated values with abscissae at the **left** endpoints of integer rounding intervals, then raise it by the largest deficit at these same points. The script checks nonnegative increasing slopes and domination there. Monotonicity extends the bound to every integer energy through 14336.

In each of the ten rows choose uniformly one of the sixteen projected pairs per residue k modulo four. Make these averaging choices independently. For each digit plane the energy is the mean over these choices of

    V = 16 Σ_{i=1}^8 wᵢ dᵢ²,        w = (1,1,2,2,2,2,2,2),

where the eight digits are those of the chosen words in that plane. This follows because each chosen pair represents sixteen pairs of common weight. Apply Jensen to the exponential of the sum of U₅/t over all eighty planes. For each choice the projected words on a good leaf have the product bound just proved. Comparing each uniform field word to the complete radix-16 grid costs η. Now the eight digit planes are independent. With dᵢ independent uniform on −8,…,7 this gives the bound on the P₅ factor

    (2 · 1.01 · (1+2⁻¹²)^40 · η^80)^t · 2^C₅,
    C₅ = 80 t log₂ E 2^(U₅(V)/t).

The first two constants are the T₀ and L1 comparisons and (1+2⁻¹²)^40 η^80 < 1.01.

For P₄ use the last section of early.md with u=9/(8(1−t)) and U₄ in place of its previous majorant. With d uniform on −8,…,7 set M(s)=(E 2^(s u U₄(224d²)))⁸ and C=2^(8u U₄(14336)). The check for constant words is repeated at this exponent. The P₄ factor then costs 2^C₄ with

    C₄ = (1−t) log₂(η⁵ M(5) M(1)³ + (81/Q) C⁸).

The two factors use no independence between the P₅ and P₄ openings.

## Numerical verification

Run `python3 -B first.py` beside early.py. The bounds from first.py, in bits, are

    g      B          C₄           C₅           .975ag−B−C₄−C₅
    32    37.654      30.6348768   31.336464    149.9746592
    64    56.5472     62.9522768   44.009504    148.4910192

Using 148 for the final column, the full error including exhaustion is at most

    2⁻¹⁵¹ + 2⁻¹⁶⁰ + 2⁻⁹⁶⁹ + 2·1.01·2⁻¹⁵⁷
    + 1.01⁶ (2⁻¹⁵⁵ + 512·2⁻¹⁶¹ + 2·2⁻¹⁴⁸ + 2⁻¹⁴⁸ + 512·2⁻¹⁶⁰ + 88·2·2⁻¹⁶⁰)
    + .975⁴⁰⁹⁶ < 2⁻¹⁴⁵.

The two extra powers of 1.01 inside the common bound cover L1 selection and the conditional pair comparison. The factor two on the main Markov term covers the T₀ grid. The early root exception is displayed separately even if already covered by the donor allowance. As in shift.md the new mask and last-tail costs fit the 512·2⁻¹⁶¹ term. All prior rank, spectral and digit-moment arguments cited above remain prerequisites.
