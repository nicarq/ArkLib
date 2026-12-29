# Removing 46 fixed T₂ products before the L2 proposal

Fix any original [challenge](../Challenge.lean) input and ordinary query before drawing the shared setup. Use the [fresh experiment](outputlaw.md), S for three successes and p₃ for conditional L3 admission. Use [the actual physical columns](../columns.md). For j from 0 through 511 take wⱼ=60 at j<240 and 25 elsewhere, D′ⱼ the two low energies at p=171j mod 512 and p+512, summed, and M′ⱼ the analogous sum of middle energies using 171(j−1) mod 512. Write

    P(x) = Σⱼ wⱼ xⱼ² / (512·10⁹),
    R(M′)² = Σⱼ wⱼ (M′ⱼ−9632)₊² / 21200.

**Which hypothesis does this remove?** In the [spectral base estimate](spectralbase.md) one can remove 46 specified T₂ product values from the remaining pre-mask test at the same .370 threshold and with the same low and middle allowances. A second option removes 26 values. Both apply simultaneously. The first test reads only X₂ and 254 T₂ products, the second only X₂ and 274 T₂ products. Neither reads any L2 proposal or point. No assumption on the native input, observed ranks, number of active cells, or setup lift is needed for either implication.

Outside one fresh mass below .009·2⁻¹³⁶, on S,

    1−p₃ ≤ min(B₂₆,B₄₆) + P((D′+M′−19264)₊)
          ≤ min(B₂₆,B₄₆) + (√P(D′−9632) + R(M′) √(21200/(512·10⁹)))².

The second step is the triangle inequality. The newly controlled actual variables include joint T₂ prices of the deleted groups, spectral failures among the retained groups, single low cells on an observable condition, and opening energies on a new X₂ certificate. Each control below names its fallback or charges its failure in the displayed mass. The inequality compares the new scores with actual L3 rejection. It makes no pointwise comparison with the previous B. The tail of the smaller test on the remaining X₂ and T₂ values is open, as is the separate middle condition. This is a written proof with arithmetic checks. The probability transfer in [Stock.draw_bound](../DrawLaw.lean) still requires its other hypotheses including the total fresh bad mass. With P≤d and R≤r just check (√d+r√(21200/(512·10⁹)))²≤.605 as before, since .370+.605=.975.

## The images and their common exceptional sets

Index T₂ by i=10r+b as in [grouped](grouped.md). Tile z=(30+i) mod 64 contains the eight planes, one at each physical column 8z through 8z+7. Use these three lists and rates.

| List | Product indices, inclusive | Tiles | Products per tile | t |
|---|---|---|---:|---:|
| X | 174–183 | 12–21 | 1 | 17 |
| Y | 184–191 and 120–127 | 22–29 | 2 | 31 |
| Z | 194–203 and 130–139 | 32–41 | 2 | 16 |

Delete X and Y for B₂₆. Delete all three for B₄₆. In each remaining tile use the first i in [160,230) with that tile number as a spectral witness. Sort these witnesses by the raw row r. For the larger set of witnesses needed by B₂₆, the six row sizes at r=16,17,19,20,21,22 are 10,4,8,10,10,4. The last four rows have only tiles z≥30. B₄₆ needs a subset of these witnesses.

The [grouped comparison](grouped.md) applies separately to all nine lists. To verify the regrouping, fix a successful root proposal and the L1 point before averaging setup, dropping later success indicators on nonnegative tests. In each list each band b has at most one raw product and one fixed opening product. The raw products on b<4 all have the same row within their list. The fixed multipliers are rows 12 or 13, and the raw rows 16 through 22 are determined by the setup prefix P. For structural zeros use the grouped test before observing the setup. For a nonstructural raw row let d≥1024 be the rank of its linear reading from P. A rank loss on the prefix after fixing that reading and the opening products forces the projected raw row into a fixed space of dimension at most d+128 for one of at most 8q⁶⁴ choices of functional component. The projected short letters have at most 33² choices each and determine the reading. The resulting bound is 8q⁶⁴(33²)^(d+128)q^(−d). On each of the other six bands, a projected raw row in the span of the fixed opening row costs at most q^(64−d) per sign. Integrate these latter bands first, then the prefix as in grouped. Sum the nine bounds using d=1024, since both bounds decrease with d. The total loss is below 2⁻¹⁷⁰⁰⁰.

On the common good submeasure, a nonnegative test of any one list is dominated by its independent uniform field grid on nonstructural products. Extend each field word to the balanced radix-16 grid at cost η=2³²/q with q=2³²−99. The largest list has 20 products, so η^(128·20)<1.001. A product now has eight independent planes of 128 uniform digits each. Comparisons used below hold separately with this factor. No other setup reading or success indicator is retained in an upper comparison.

## A less restrictive spectral event

Use U, C and V from [fourier.txt](../l3/fourier.txt), [pairprice.txt](../l3/pairprice.txt) and [two.txt](../l3/two.txt). Use units of 10⁻⁹ for prices and 50 for energy indices, continuing each table at 512·10⁹. Write L=10⁹. Put

    C*(k) = C(k) + ceil(102(C(k)+10⁶)/2¹⁶).

Use the 67 tilts and R₁,R₂ of [spectrum1](../l3/spectrum1.md), calling Eₐ the event Rₐ>2⁻¹⁶ at some tilt. The second moment of R₁ and the first moment of R₂ there give grid probabilities below 2⁻⁴² and 2⁻⁴⁹ respectively. One plane outside E₁ or two planes both outside E₂ suffice for C*, pointwise at the actual total energy. The latter claim uses Cauchy–Schwarz at the same tilt.

Here is the arithmetic for the changed high-frequency term. On each original interval [l,r] of [table.build](../l3/table.py) keep the same tilt pair qₓ for x=496,529. At either endpoint the price increase in ordinary units for every amplitude is at most A(r)/2¹⁶ where

    A(r) = Σₓ 65536·5·(K/P₀)·qₓˣ exp((31/126)((qₓ¹⁶+qₓ⁻¹⁶)/2−1)r/256).

Here K and P₀ are the integers K and P from [certificate.py](../l3/certificate.py). This follows directly by adding the new high-frequency upper bound to the old endpoint majorant in [prefixprice](../l3/prefixprice.py) and [enhanced](../l3/enhanced.py). The exponential is convex for fixed tilt, so this same increase suffices throughout the interval. The checker verifies with outward rounding that

    L A(r) ≤ 102(C(⌊l/50⌋)+10⁶).

For any candidate value v at an index in the interval, C(⌊l/50⌋)≤v by monotonicity and the definition as a minimum, even if the candidate comes from the other of the two tables. Thus replacing v by v+ceil(102(v+10⁶)/2¹⁶) suffices before taking minima. This increasing replacement commutes with all minima including the suffix minima. The unconditional, deterministic zero and cap options need no increase. This proves the stated C* rule without a new interpolation assumption.

Use C* in a retained tile only if its witness has some nonzero energy among its eight planes, implying the witness is nonstructural. In each of the six raw lists at most three nonstructural witness planes meet E₁, except with total mass at most

    1.001 Σ_{s in (10,4,8,10,10,4)} binom(8s,4) 2⁻¹⁶⁸.

This is the fourth-subset union on each independent grid. Pay f=1.10L per possible failure in each of the first two lists, and .12L in each other list, three times per list. The per-column table can then use the larger of C* and U−f on witnessed tiles, with the smaller f=.12L for z≥30. Otherwise use U. The fixed fee covers all charged columns even when the observed nonzero test depends on the setup.

## Actual prices of the deleted groups

Take a column in one of X,Y,Z, and let n be its number of nonstructural products in that list. This is fixed before the setup comparison. For n=0 use zero penalty and U. For n=1 or 2 truncate the **sum** of the n actual plane energies at 10941 or 18352 respectively. Each truncation costs at most 2⁻¹⁶⁰ on the grid by [tiles.quantile](../l3/tiles.py). Use i for the sum rounded upward in units of 50. Let mᵢ be the exact truncated grid counts of [propagate.counts](../l3/propagate.py), out of 2^(512n).

Use the C* rule whenever available on these n planes. Failure for n=1 has grid probability ≤2⁻⁴². For n=2 it requires both E₁ events and at least one E₂ event. By independence of the two planes on this grid it has probability ≤2·2⁻⁴²·2⁻⁴⁹=2⁻⁹⁰. On failure use U for n=1, and V for n=2. The [spectrum2](../l3/spectrum2.md) event for V costs at most 1.001·2⁻¹⁵¹ per two-product list, by the same unconditional comparison on each designated pair. No comparison is taken conditional on failure of the C* rule.

For each n and t, take the integers pᵢ and offset a of coverprice.py, function penalty. Define good and bad prices

    gᵢ = pᵢ−a,
    bᵢ = max(pᵢ,⌊(h−6)L/t⌋)−a,      h=42 or 90 respectively.

The proposal for pᵢ may use floating point. All that is used is the following verified upper bound, with [spectralbill.power](spectralbill.py) rounding upward,

    Σᵢ mᵢ 2^(t gᵢ/L) / 2^(512n) + 2^(−6−ta/L) ≤ 1.

On the truncated grid, charge gᵢ on success of the C* rule and bᵢ on failure. The expectation of the exponential of this charge, with the cutoff indicator, is at most the displayed sum by bounding the maximum by the sum after exponentiation. This includes an accidentally zero nonstructural plane, which remains in its grid. The grid makes the columns in this list independent. Therefore the actual total charge across this list on passing all cutoffs exceeds 150L/t with mass at most 1.001·2⁻¹⁵⁰. This controls the actual image variables before combining them with any other energies. Sum the three probabilities, without multiplying grid laws for different lists. There are fewer than 368 cutoffs in total.

## An X₂ test for the low cells in Z

For each t<109 observe whether the T₁ product at cell offset 15808+128t in X₂ is nonzero. Count these observations by t mod 8. A physical low cell p qualifies when the count at a=⌊((p−448) mod 1024)/128⌋ is at least ten. For all 160 low cells in the Z tiles simultaneously,

    qualifying p implies Dₚ ≤ 11347

except with mass at most 2⁻³²⁰+160·1.001·2⁻¹⁵⁴. If a tile has even one unqualified cell, use the deterministic bound 14336 throughout it. This test is needed only for the smaller response range of B₄₆. Its failure does not reintroduce any T₂ value.

To prove this statement fix the root proposal. If the cohort has fewer than ten potentially nonzero products in [marginal](marginal.md), qualification is impossible. Otherwise choose ten such products **before** setup. By [mask](mask.md) they act at p with ten distinct prospective L2 masks, including in the wrapping cohort. Marginal gives uniformity of the 128 field words feeding the single packed cell of each product, separately, with the stated common 2⁻³²⁰ exclusion. This works also for products with only a 128-word comparison.

Use the integer extension modulo 16 and the translated spectrum of [centeredlow](centeredlow.md) at one cell. Put W=25(2Dₚ−9632)² and μ=25·629408. The translated Fourier coefficients of (W−μ)⁸⁴ are nonnegative because the doubled centered digit squares have that property, and μ is exactly the constant coefficient of W. The even power allows discarding L2 passage first. At fixed X₂ take the absolute mask characteristics on a frequency ξ. Drop unselected factors and apply arithmetic-geometric mean to keep one tenth power at a time. After taking these nonnegative expressions, drop qualification and L1 passage and apply the single-cell marginal. This costs at most η¹²⁸<1.001.

Each tenth power uses one sum of ten independent masks by sign symmetry. On the digit grid orthogonality forces this sum to have valuation at least j=max(0,416−valuation(ξ)) by the packed subgroup in [blocklow](blocklow.md). Thus use the one-list price 2^−cost(10,j) of [dyadic](dyadic.md). The subgroup moments and their consecutive differences of [weightedlow](weightedlow.md) at n=1, weight 25, give the exact bin masses after subtracting μ as in centeredlow. The call centeredlow.price(1,0,10,0,154) verifies the moment bound (4u−μ)⁸⁴·2⁻¹⁵⁴ before density at u=1059248714. Since u<25(11348−4816)², Markov proves the claim. There is no adaptive choice of the ten products inside a marginal comparison.

## A 40-word opening comparison

Start from the [sixteen banks](open8.md) of each padded X₂ row. A bank contributes eight physical field words with weight wₜ=1 for t divisible by four and 2 otherwise, by the packed square identity. Make a first family of twelve groups, each of five banks.

* For i=0,1,2,3 take 4i,4i+1,4i+2,4i+3,(4i+5) mod 16 with group multiplicity five.
* From the cycle (2,3,6,7,10,11,14,15) take the eight consecutive groups of length five, each with multiplicity one.

Make a second family by cyclically permuting offsets 1,2,3 within each packet of four. In either family the multiplicity total is 28 and each bank occurs 5wₜ times. Hence the actual weighted opening energy in a column equals 28/5 times the multiplicity-weighted average of the **unweighted** 40-word energies of that family.

For each group take the full 10 by 10 determinant of the ten K outputs in the ten fresh K variables, K of order Q=q⁴. The highest homogeneous parts of the Jacobian columns are scalar multiples of one vector of leading coefficients. At most one such part contributes, so the degree is at most 9+9·8=81. Before the point, require that all 24 restrictions to xⱼ=s+j+1 have degree 81 and each cross-family pair is coprime on that line. By degree additivity any common nonconstant factor would retain its degree on the line. Thus each of the 144 cross-family pairs is coprime in the full variables.

At the actual fresh endpoint the probability that neither family is wholly nonsingular is at most 144·81²/Q² by the [coprime count](divisor.md). For a group at a nonsingular point the multiaffine interpolation argument of [open8](open8.md) bounds the number of nonsingular preimages of any ten outputs by 10!. Indeed if there are m, using interpolants of individual degree d on those roots gives m·binom(l+10,10)≤(d+l+1)¹⁰ for each l, then let l grow. Passing to the 40 physical words by the invertible bank maps and then to the full digit grid costs at most 10!η⁴⁰ on a nonnegative grid event. This controls each group without conditioning on the chosen family.

Let hᵢ be the coefficients of (Σ_{d=−8}⁷ x^(d²))⁴⁰ and M their maximum. As in [vectorprice](vectorprice.md) charge zero through the first mode and ⌊4 log₂(M/hᵢ)⌋ above the mode on attainable energies. The exact eightfold charge convolution in histogram gives grid probability ≤2⁻¹⁷⁵ above total 746. Thus all 30 rows using this certificate have a wholly nonsingular family with every group charge sum ≤746, except with total mass at most

    30(144·81²/q⁸ + 24·10!·η⁴⁰·2⁻¹⁷⁵).

Let u be the increasing concave majorant of energy by charge, continued flat. By Jensen, the opening in a column is at most (28/5)u(c) where c is the multiplicity-weighted average charge in that column. The eight c sum to at most 746. Invert the majorant for each upward-rounded opening index v at energy 50v−49, rounding cost down in ten-thousandths and allowing the zero-cost ceiling. This is coverprice.cover. If a row is zero use zero. If the certificate fails use the existing [setscharge](setscharge.md) choices of the certified 32-word bound, rawsix, or the cap. No probability estimate on passing either certificate is needed.

## Computing the two scores

For a column price table T define

    F(T,y) = max_{0≤k≤ceil(A/50)} (T(y+k) − wⱼ(50k−49−19264)₊²).

Use A=4·14336 except on a Z tile in B₄₆ whose 16 low cells all qualify. There use A=2·11347+2·14336. The actual response sum Y=D′ⱼ+M′ⱼ permits k=ceil(Y/50). Hence one can spend F(T,y) and add wⱼ(Y−19264)₊². In a retained tile use F(U,y) if the witness test fails and max(F(C*,y),F(U,y)−f) otherwise.

In a deleted tile of its specified rate t take the maximum of F(U,y) and, for every n from one to the listed products per tile and all its bins i,

    F(C*,y+i)−gᵢ,       F(Tₙ,y+i)−bᵢ,        T₁=U, T₂=V.

These T subscripts denote price tables only. The maximum includes the actual nonstructural count and actual bin. Thus adding the corresponding actual image charge and the quadratic response term suffices pointwise, even when both are correlated with the remaining energies. All residual tables are nondecreasing.

Use the [setscharge subset calculation](setscharge.md) with these residual tables and unrefined high ceilings H(S) of [tilegram](tilegram.md). Start each column with its retained image energies, 224 at 80≤j<272 and any cap opening. Round upward in units of 50. For a subset J use floor((H(J)+49|J|)/50) as high budget. For the new certified opening the cost budget is 746·10000, using the options just constructed. Pay λ times the budget and maximize the residual less λ times opening cost for each possible high index. Upper bound these values by an affine function of high index using a nonnegative slope and the maximum intercept. Summing the linear terms in decreasing slope order uses only the high budgets on the successive prefixes. The three choices of λ, integer rounding and the fallback opening routines are those of setscharge. This argument works on a common event for all choices of slopes and prices.

Sum the 64 resulting tile bounds and add

    3(2·1.10+4·.12)L + Σ_{deleted lists} 150L/t.

Divide by 512L for B₂₆ or B₄₆. Summing the pointwise bounds proves the first inequality on the common good event. In addition to the exclusions above charge

    64·255·2⁻¹⁶¹ + 2⁻¹⁴⁶ + 120(65²/q⁸ + 2·256·8!·η³²·2⁻¹⁷⁸)

for the high ceilings, rawsix and earlier certified openings. The rational sum of all exclusions is below .008927·2⁻¹³⁶. No union over the two scores is needed.

## Checking and replay

Use assertions and the arithmetic prerequisites of the linked estimates. Set U to the original/universal directory. With coverprice.py, cover10.cpp and checkopen.py together, run

    PYTHONPATH="$U" python3 -B coverprice.py

For an optional [tilegram](setscharge.md) v1 JSONL with accessible saved X₂ files, run

    c++ -std=c++20 -O3 -Wall -Wextra -Werror -ftrapv cover10.cpp -o cover10
    python3 -B checkopen.py ./cover10 sets.jsonl flags.txt
    PYTHONPATH="$U" python3 -B coverprice.py sets.jsonl flags.txt

For a scratch directory separate from the notes, the same PYTHONPATH applies. The K arithmetic and lane decoding in cover10.cpp follow [open8.cpp](open8.cpp). The checker translates the Boolean vertex data by j+1 on each axis, evaluates the diagonal derivatives at 82 values, then interpolates the determinants and computes the polynomial gcds. A flag of 1 denotes the new certificate, 2 a zero row and 0 the previous fallback.

On the 142 saved records all 30 rows certified in each of 128 records, and all 30 were zero in the other 14. The ten-product count held in every cohort of the same 128. Maxima were 1862765922651/5396480000000 < .345182 for B₂₆ and 2476642567999/6745600000000 < .367150 for B₄₆. The records helped choose the parameters. This replay checks arithmetic and scale only. It does not estimate the remaining fresh probability.
