# Middle-digit predictions on actual fresh L2 proposals

**Which hypothesis does this remove?** In the [six-count test](sixlimits.md) or [base and middle test](spectralbase.md), one can leave out the predictions below and pay their failure mass once. The exclusion concerns only the stated predictor lists and mismatch budgets. It also lets the proof ignore the repeated patterns of [both](reach.md) [examples](imagecase.md) at once, including inputs and setups with the same repetitions but different T₁ images. These are probability bounds over setup and the actual prospective masks. They do not bound the probability of high middle energy in general.

Fix a table and ordinary query before the common setup. Use the [fresh law](outputlaw.md) up to L1 success and one prospective L2 proposal. The estimates include intersection with all three successes S if requested. Never condition the setup on those successes. At the root we can fix any passing proposal independent of setup.

## The event

Take a part of a [cohort](mask.md). It has n=128 physical columns, except for the two parts at residue four which have n=64 each. For each p in the part fix a rotation iₚ in [0,64) before setup. Predict the **two actual integer middle digits** at rotations iₚ and iₚ+64 of the raw response in that column. Use the periodic extension of [the digit formula](weighted40.md) off admission. A column matches if both predictions are right.

The row choices below are fixed at the root. Each selected T₁ image contributes to one separate L2 mask row throughout the part. A prediction may be an arbitrary function of setup, the prefix through L1, and all other L2 mask rows. Leave the selected mask rows fresh. For example take iₚ=0 and guess the same pair on the entire part. There are 256 such guesses. Use the union bound for any list of predictors.

For instance, make the prediction by omitting the selected mask rows from the true convolution. This is exact in the two examples, since their nonzero X₂ rows are numbered 0 through 11, whereas the selected rows start at 15 or later in the layout starting at cell 15808. More generally we can prescribe a partition of the part into classes and allow any constant digit pair in each class. With h classes this uses 256ʰ predictions. The partition may depend on the prefix.

## Four selected rows from two lists

Take two early nonzero multipliers t<65 and two late t∈[65,109) with a complete active native packet, all in this cohort. Use [the four cross comparisons](orbits.md). On their common good mass, the event of at most e mismatches has probability below 2⁻ᵇ per prediction. The last two columns specify parameters used in the proof.

| n | e | b | sampled columns m | power a |
|---:|---:|---:|---:|---:|
|64|0|225|64|13|
|64|8|190|52|21|
|64|12|175|50|23|
|128|0|239|128|4|
|128|16|208|71|10|
|128|32|186|59|15|
|128|48|164|53|20|

Thus in any of the seven long parts with such rows, even a prescribed partition into three classes with at most 32 mismatches costs below 7·2²⁴·2⁻¹⁸⁶ for their union. In the two short parts take two classes and at most 12 mismatches, costing at most 2·2¹⁶·2⁻¹⁷⁵. Include only one choice of rotations and partitions per part. All cross-comparison exclusions together cost below 2⁻⁴⁰⁰⁰⁰ by [the pair count](weightedlow.md).

## Separate full marginals only

Alternatively use k full single T₁ comparisons as in [mask](mask.md), without a single joint comparison. They can all be late. For zero mismatches the exponents b are

| n | k=4 | k=5 | k=6 |
|---:|---:|---:|---:|
|64|148|160|171|
|128|151|163|175|

This estimate applies even if every earlier multiplier vanishes. Each late t with a complete active native packet works, by [the marginal proof](marginal.md). To lose enough late rows to have fewer than four or five in some cohort one must have at least 44 or 22 inactive native blocks respectively. In the wrapping cohort the thresholds for four, five and six are 66, 44 and 22. Indeed each wholly contained packet belongs to only one row. Sort the complete packet counts in each residue and sum the smallest counts needed to eliminate the specified number of rows. The checker counts packets in [16768,28032).

Consequently the union across the nine parts for one arbitrary prediction per part has fresh mass less than 2⁻¹⁴⁸ whenever N≥981 native blocks are active. Use 7·2⁻¹⁵¹+2·2⁻¹⁶⁰ plus the common marginal exception below 2⁻³²⁰. When N≥1003, one can even take all 256 constant pairs per part at total cost below 2⁻¹⁵², using the exponents 163 and 171. These counts impose no rank condition. Independently of N, use only the parts that qualify if fewer are available.

## Positive majorant

Take any m positions from the n. At each of the 2m rotations the prediction means the integer response modulo 256 lies in an interval of 16 integers centered at some half integer s. A nonnegative majorant at z is

    (cos(π(z−s)/256)/cos(7.5π/256))^(2a).

After taking absolute Fourier coefficients, its folded weights at i=0,…,a are

    bᵢ = (2−1{i=0}) binom(2a,a+i) / (2 cos(7.5π/256))^(2a).

Drop L2 admission first, since the majorant is nonnegative. Take the product on all 2m rotations. Conditional on the prefix and unselected masks, each mode is a unit phase times the product of the selected independent mask characteristics. All phases, including those of adaptive predictions, disappear in the upper bound. The modes themselves and the weights are fixed **before** reading the grids. From now on one can drop all passage indicators. This comparison never retains a predictor or any unselected row in an independent grid.

In the two-list case, apply the arithmetic-geometric mean bound to the two absolute characteristics in each list. The four resulting choices use one early and one late row, each characteristic squared. Use their joint grid domination. On each grid the squared characteristic is the characteristic after adding two independent masks, by sign symmetry. The same masks act throughout the m positions. In the single-list case the arithmetic-geometric mean uses power k on one selected row. If k is even, use the same argument with k masks added on one grid. If k=5, apply Cauchy to powers four and six in the expectation of each absolute mode and again to the sum with the nonnegative Fourier weights. This permits the geometric mean of the two resulting bounds at the **same a**. The field-to-grid density in each estimate is below 1.001 for at most 4096 field words.

## Two rotations of one grid cell

At fixed summed masks the grid cells are independent. For one cell and one summed mask let v be the coefficient vector of the chosen rotation as a function of the **packed** inputs. Its companion is Jv, a signed half-turn with J²=−1, by negacyclic convolution. Let P be the packing matrix of [Stock.pack](../StockSource.lean). The diagonal of PPᵀ has weights w equal to 1 on singleton outputs and 2 on paired outputs, with no off-diagonal entries. J preserves these weights. Thus for r=i²+j²,

    ‖Pᵀ(iv ± jJv)‖² = r Σₗ wₗ vₗ².

Here i and j are the Fourier indices. Write G=.993612. At each raw digit, an integer Fourier argument u with |u|≤216 has absolute characteristic at most G^min(192,u²). The independent check uses [the rational trigonometric bounds](../l3/earlier.py). The largest argument below is at most 4ka when k masks act on a grid.

For two lists, let x be the sum of the two weighted norms squared of v. Every raw argument has magnitude at most 4(i+j). The total clipped exponent over both grids is therefore at least

    x min(r, 12r/(i+j)²),

taken as zero at i=j=0. In the one-grid cases let x=Σₗ wₗ min(L,vₗ²) with L=1 for k=4 at n=64, L=2 otherwise, using the respective even powers also when bounding k=5. Partition the output indices into sets closed under the packing pairs and the half-turn. These have at most four elements. In each, the transpose identity above holds separately.
Each set contributes at most 8L to x. If one raw clipping occurs in that set the clipped exponent there is already at least 192. Otherwise use the identity. Therefore the one-grid exponent is at least

    x min(r, 24/L).

Let H(x) be the sum over i,j from 0 to a of bᵢbⱼ times G to the applicable exponent rounded down. The bound at fixed masks is the product of H over all m cells. Different rotations can rotate the weights relative to the summed mask coefficients. By the arithmetic-geometric mean this product is bounded by the average of the m single H values raised to the m-th power.

## Counting masks

By [Stock.laterMask](../StockSampler.lean), a mask has 31 signed taps. Every particular signed mask has probability at most 2⁻¹²⁹ by injective colex unranking on its truncated domain and independent signs. Enlarge **only the numerator** to all signed supports. Rotation of the weights now makes no difference. Use the following counts in the numerator.

* For each of the two grids in a cross comparison, split the 128 taps into groups of 32 and 96. In a group of size d, with counts a′ and b′ in the two masks, intersection j and l agreeing signs in the intersection, the contribution to the unweighted square is a′+b′−2j+4l. Its multiplicity is

      binom(d,a′) binom(a′,j) binom(d−a′,b′−j) binom(j,l) 2^(a′+b′−j).

  Use complementary counts summing to 31 per mask in the other group, double its square, and convolve the distributions for the two grids.

* For the one-grid case enlarge further to any 31k active positions across the k masks combined. For one slot of weight w choose i of k masks present, with j negative signs. Charge w min(L,(i−2j)²), with multiplicity binom(k,i) binom(i,j). Multiply these generating functions and retain total count 31k. The integer implementation uses radix 2^(136k), with no carry. At every intermediate count ≤31k the sum of all coefficients at that count is bounded by binom(128k,31k) 2^(31k), since the corresponding binomial counts are increasing up to 31k.

In each case sum the multiplicity at x times H(x)ᵐ, divide by 2¹²⁹ per mask and multiply by 1.001. For zero mismatches take m=n. To permit up to e mismatches, multiply the m-position estimate by binom(n,m)/binom(n−e,m), since at least binom(n−e,m) subsets then match exactly. Run [middlepredict.py](middlepredict.py), or select `middle_prediction` in [replay.py](../replay.py). All comparisons use integer or outward-rounded rational arithmetic.

## Entry in the unrestricted proof

For example use the two-list exclusions above wherever those rows exist. Elsewhere on a part with at least four single comparisons use one arbitrary prediction, requiring all positions to match. Putting the exact two k=4 prices into the sum with multiplicities seven and two, the checker bounds this deletion by .00040·2⁻¹³⁶ even without assuming any N, omitting parts with no applicable comparison. Include it as a further common exception alongside the spectral price, and require the six true count bounds only on the remaining draws. This is valid because .00755+.075+.00040<.085. For the listed rows of [spectralbase](spectralbase.md) use .99155+.00040<.992. The six true probabilities on this complement remain open. No part of this argument requires changing the proposal, selecting another nonce, modifying the proof, or assuming any native surjectivity.
