# High products through the entire L1 response, with no freedom of the setup prefix through T

Use [hashM.md](hashM.md)'s exterior B₀ substitution. Keep two independent replacement B₂ fields if needed. The present statement is about the prospective law at fixed root proposal, before the L1 and L2 first-passing indicators. It works at any fixed L1 and L2 masks and points of the specified sampler. Work with the actual T₂ products and actual D₂. The proof below does not permit retaining B₂.

Choose r=27 or 28. For r=27 take n=8 and anchors a=93,…,100. For r=28 take n=9 and anchors a=100,…,108. Require the native groups of 256 words meeting these anchor rows of X₁ to be jointly onto at fixed other native words, ten setup bands, D and Q₀. As in hashM.md the full-exposure unit example satisfies this test since every native block here exceeds 639. There is no specified layout in the test.

All six high Y(r,b), b=4,…,9, admit independent uniform substitution at variation below 2⁻²⁰⁰ through the following data.

* Keep all ten setup bands, all T₂ products outside these six, the whole actual L1 response Z₁ and all L1 openings, all X₂ openings and D₂. Keep X₂ outside the variable raw interval in row r.
* In that interval also keep **any** 454 ordinary cells when r=27, or 518 when r=28. The interval is [64,1024) in row 27 and the full row in row 28. The projection can be specified before setup. There is no adaptive choice of the retained cells after seeing the products.

The variation statement uses the original retained marginal times uniforms. When both hypotheses hold one may retain just the indicated cells in each variable interval and obtain all twelve high products jointly at cost below 2⁻¹⁹⁹. Indeed each comparison includes the other six actual products. Project to common retained data and telescope. A set J of X₃ columns can thus retain every other cell on J after B₂ replacement whenever C={floor((512i+j)/3): i=0,…,5, j∈J} fits both budgets. The high products affect X₃ on [384,432) and [464,512), respectively.

## Conditional rank loss from exact response observations

Write N=256·2048. The n anchor rows consist entirely of native digits. Let x be the array of their nN letters and e the other letters of their independent native groups. Before additional observations the law of x depends only on e, independent of the setup bands on averaging. Hold the **integer** contribution Z of these anchors to Z₁, and their L1 openings O costing 512n field words. Thus the conditional pair of independent copies x,x' at fixed e,Z,O is still independent of the bands on averaging. The exterior response translations need never enter this conditioning. No other X₁ entries of the independent packet remain unknown.

For a price on the possible Z, extend the packet to the centered 32-bit grids at density below two by [local.md](local.md). Its raw words have ten independent lower digits and a top distributed on four consecutive values, with center ±1/2 determined by the lower digits. Subtract each letter's expectation. Separate its independent centered uniform part from the centered shift of its top. The former parts are independent across **all** digits, including across planes of a word. The shifts are independent over the top positions, one per word. Independence between the two families is unnecessary.

For every output position the first contribution is a signed sum of at most 9·31 variables with centered uniform alphabet of size four or eight. Its subgaussian variance parameter is at most 9·31·21/4. Indeed represent a uniform eight-letter variable by three signed coins scaled by 1/2,1,2 and use cosh(t)≤exp(t²/2). At the same position the shift contribution has at most 128 terms. For each possible mask index, the input coefficient index is the same in all rows, while the eleven-plane phase advances by 2048 mod 11. The n phases are distinct, so at most one row has a top at this mask index. The centered shifts have range of length one and hence variance parameter at most 1/4 by the bounded-variable exponential inequality.

For a fixed i=0,…,127 the 4096 outputs at column c and coefficient 16i+h, 0≤h<16, are independent **within each family**. The expanded mask preserves h and all their input positions are disjoint. If the variance proxy is σ², Gaussian integration gives E exp(tY²)≤(1−2tσ²)^(−1/2). Thus the probability of mean square greater than 1.5σ² within one group is at most (1.5 exp(−1/2))²⁰⁴⁸ < 2⁻²³². Apply this to the two families and 128 groups, restoring density two. Except for mass below 2⁻²²² the integer Z lies in a fixed Euclidean ball of radius 54√N about its grid mean. Indeed the two root-mean square bounds are below 47 and 7. Counting lattice points with disjoint unit cubes inside the enlarged ball of radius 54.5√N gives at most 2^(7.9N) possible responses by the volume bound (54.5√(2πe))^N. Use this test on Z itself, hence on the observed data.

Project each anchor difference to one of the two degree-1024 signs of the big ring. Let s be the deficiency of the resulting n by 256 matrix on that sign. On the retained Z event, for s≥3 the **joint** probability of deficiency at least s on either sign is below

    2^(−20000−65536(s−2)).

To see this, at fixed e,Z,O bound the pair probability by the best choice of the second copy as a function of these three observations. Sum over the Z and O labels, costing ≤2^(7.9N) q^(512n). Extend only the first copy to its full grids. Write u=n−s. For a matrix of rank at most u choose u columns spanning its column space, and u rows whose restrictions determine the elements of this space. Pad the choices when rank is smaller. There are at most binom(256,u) binom(n,u) choices. After fixing the entire spanning columns, the chosen rows elsewhere, and all exterior letters, the other s(256−u) big positions of the first copy are prescribed. Indeed the exterior e and labels have fixed the second copy. Every missing difference projection is determined. A projection uniquely specifies a short first-copy polynomial by the paired-coefficient test of grouped.md.

This prescribes m=s(256−u)2048 scalar digits, with at most 187·256s top digits. For each row, at most 2u+2 boundaries can split a native word between prescribed and fixed digits, affecting at most 256 words per boundary. A whole prescribed word costs 32 bits. On split words charge three per low pivot, two per top pivot, and lose at most one bit per split word by the five-choice top bound of local.md. Thus the total bit cost is at least

    3m − 187·256s − 256s(2u+2).

This counts assignments with nonpivot digits fixed first, so the estimator depending on e is legitimate. The stated bound follows including the density and both signs in [rankloss.py](rankloss.py).

## A high-entropy list of raw products

Let V be the n actual anchor products T₁. Conditional on the initial exterior observations, e,Z,O and all ten bands, consider the collision probability of V. The conditional pair of anchor arrays averages independently of P. At a fixed difference of sign ranks r₊ and r₋ the probability of a V collision over P is q^(−1024(r₊+r₋)). This is matrix multiplication by the common 256-entry vector of uniform big positions, not independent setup for the rows. If both sign deficiencies are at most two the probability is at most q^(−2048(n−2)). For maximum deficiency s≥3 it is at most q^(2048(s−2)) times this quantity. Summing with the preceding estimate gives on the retained submeasure an averaged collision probability at most

    2 q^(−2048(n−2)).

Discard atoms of the conditional V law larger than 2²¹¹ q^(−2048(n−2)). This costs at most 2⁻²¹⁰ in total. The atom test depends only on the packet law conditional on e,Z,O and P, since V is computed entirely from x and P. It does not depend on the high setup bands. These tests and discards are made before first-passing selection.

## Keeping the exterior through the final high-key collision

The raw products V occupy 128 ordinary cells each, starting at 15808+128a. Keep the following additional labels. Their offsets are removed before conditioning.

* Keep the n−7 exterior half products as 1024 field words each. Keep the digits of the selected visible cells in the target interval at cost 512 bits per cell before packing.
* Hold the contribution from V to the upper mask product in A₁, 2047 field words. The other term is already known because the whole response has been fixed. Hold the formal contribution from V to the fourth B₁ slice, at cost 511 field words. All the anchors lie in this one slice. These labels determine the full suffix with the retained data.
* Hold the contribution of the target interval to O₂[r], at cost 128 words. All other O₂ rows are already determined. Hold the contributions of the same interval to Y(r,b) for b=0,…,3, at cost 512 words. These products only use P.

Write l for the total label bits with each field word charged 32 bits. All labels are functions of the packet, P, points and masks, with no high setup band involved. Thus the conditional pair after adding these labels is still independent of the high bands on averaging. This uses **contributions**, since actual values with offsets could depend on those bands. The remaining data are computed with the actual offsets. In particular all other T₂ products and every opening of X₂ are available, as is the actual D₂.

Use the passing submeasure after the atom test. At each initial observation, after conditioning on the additional labels, its averaged conditional pair collision mass in V is at most

    2^l · 2²¹¹ q^(−2048(n−2)).

Indeed for each label the sum of squares of passing joint atoms divided by the original probability of the label is at most the largest passing joint atom. The bound also holds for labels of zero mass by giving them zero contribution. No lower bound on passing probability is required.

For unequal V on the same label, at least one packed cell in the target interval differs, since exterior halves are held. The difference is a nonzero short unit in the small ring. The six independent setup bands 4,…,9 therefore give collision probability exactly q^(−6·128) after averaging. Exterior contributions to each Y cancel, including any translated terms depending on the bands. The averaged relative squared deviation of the six outputs through the data is bounded by the preceding equal-V price times q^(6·128), since the baseline term subtracts the square of each conditional passing mass. The script verifies 65536(n−2)−l−6·4096≥1088. As (2³²/q)^(2048(n−2))<2, Cauchy gives variation below 2⁻⁴³⁸ on this submeasure up to the harmless factor of two in the last inequality. Restoring the discarded mass and the initial B₀ substitution proves the assertion. At the initial replacement and its final projection onto the original retained law one may pay the B₀ error twice.
