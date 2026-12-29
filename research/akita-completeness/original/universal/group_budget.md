# Which groupings could support a middle bound

These are results about reference comparisons, with the original digit and weight formulas of [spectralbase](spectralbase.md). **No unrestricted hypothesis is removed.** An independent-digit statement on the 27 individual sides cannot pay the middle term. Matched sides or four suitable groups can pay it in the reference law. A comparison from the real law is still open, and [the three-wise obstruction](pair_obstruction.md) applies to one way of attempting it.

Write Mₚ for the weighted sum of the squares of 128 middle digits, with weights 1,2,2,2 repeated. Put wₚ=60 for (3p+1) mod 512 below 240, and wₚ=25 otherwise. The target is

    R² = Σ_{p<512} wₚ (Mₚ+Mₚ₊₅₁₂−9632)₊² / 21200 ≤ 2056².

## An obstruction on the 27 separate sides

There is a law giving **independent uniform middle digits throughout each entire spaced group** of [steppedmiddle](steppedmiddle.md), with Pr[R>2056]>2⁻¹¹⁰. In particular the obstruction persists if all the other response digits in that group can also be compared with independent uniform digits. Those can simply be sampled independently in this example. The law is auxiliary and there is no claim that it arises in Akita.

Use as representatives the twelve groups for cohorts 0,…,3, covering cells 448,…,959. Write their cells modulo 512. They partition the 512 indices. On each representative group with its independent uniform digit law set

    X = Σₚ wₚ (Mₚ−4816)₊².

In order of cohort and then the residue of ⌊p/16⌋ modulo three the following thresholds each have probability **above** 2⁻¹¹⁰ for X at least the threshold. The units are two million.

    961, 979, 1083, 1014, 979, 438, 979, 961, 1053, 1066, 1014, 1053.

Order each group's digit arrays by decreasing X and use a common uniform quantile for all groups. Each group retains its full independent digit law. Copy the middle digits to the other physical side. Every remaining spaced group maps into one representative group, including those of the split wrap, so its own law is correct. With probability above 2⁻¹¹⁰ every threshold is met and their sum is 23,160,000,000 > 21200·1028². Since the paired digits coincide, this gives the claimed strict event.

The same lower bound holds for a proof that dominates the indicator pointwise by a sum of tests on individual spaced groups and charges the uniform expectation of each or more. In particular taking the constant Fourier coefficient and adding nonnegative errors on other modes cannot pay that proof, even with exact cancellation within each group. This statement does not concern an estimate using correlations between different groups.

Run python3 -BP spaced_obstruction.py with universal and l3 on PYTHONPATH. For one cell the checker uses the exact packed-plane counts of [orderprice](orderprice.md). Round its contribution down to the indicated unit. Keep bins 0 through 1499, flooring every normalized probability to multiples of 2⁻¹⁶⁰ after each convolution. Truncation and rounding can only reduce the computed tail. Integers in base 2³²⁰ implement convolution. Each nonconstant operand has total coefficient sum strictly below 2¹⁶⁰ after clipping. The identity operand has sum 2¹⁶⁰, and is never squared. Hence no carry occurs. The upper 160 bits of each product bin perform the next flooring. The checker also verifies the pairing and coverage of the original 27 groups.

## Reference comparisons that do fit

A single-side test uses X above with a total budget of 42400·1028² = 44,807,641,600, using (x+y)₊²≤2(x₊²+y₊²). A matched test instead uses the true paired contribution with total budget 21200·2056² = 89,615,283,200. Either can use two-sided squares throughout by omitting the positive part. Take **one** line.

| Test | Square | Number of parts | b | Sum of caps |
|---|---|---:|---:|---:|
| Four groups, matched | Positive | 8 | 406 | 89,573,317,483 |
| Four groups, matched | Two-sided | 8 | 385 | 89,503,564,388 |
| Spaced, matched | Positive | 15 | 202 | 89,418,978,478 |
| Spaced, matched | Two-sided | 15 | 192 | 89,424,946,219 |
| Four groups, single | Positive | 16 | 173 | 44,787,171,154 |
| Four groups, single | Two-sided | 16 | 153 | 44,684,148,998 |

On each part let G be its contribution to the sum, with the stated choice of square. The comparison quantity is just the moment E[2^(tG/10¹²)] at a specified t on that part. If on a common good submeasure this is at most 2^d times the independent-digit moment on every part, the mass of R>2056 on that submeasure is at most N·2^(d−b), N the number of parts. The same conclusion holds if one can compare the particular upper-tail probabilities directly at the caps. Each reference law uses independent uniform radix-16 digits throughout its part, including both sides for the matched tests. No independence between comparisons is required. For example at d=240 the second row costs at most 2⁻¹⁴² before adding any exclusions. This is a conditional implication and not a bound on an actual likelihood ratio.

### Geometry

Cohort a consists of p=(448+128a+16i+j) mod 1024 for i=0,…,7 and j=0,…,15. A big group means all sixteen j at a fixed i. For the four-group test select one i from each pair (0,4),(1,5),(2,6),(3,7) by the larger number of weight-60 cells, resolving ties towards the smaller i. Use the other four indices as the second part. For the wrapping cohort a=4 instead take the two halves 0,…,3 and 4,…,7. For a matched test take a=0,…,3, pair with the opposite cells and apply the wrap rule to a=0. Every part has distinct i modulo four. For the spaced matched test use the existing three-way split on cohorts 1 through 4, splitting the wrap first. Match each cell with the cell at distance 512. These are fifteen parts. Both sides stay in a single ordinary cohort part throughout any such comparison.

### Arithmetic

Run python3 -BP group_budget.py with the same paths. The slopes t in ROWS are indexed by the pairs (number of cells or pairs, number with weight 60) listed in WIDE or SPACED. For a paired contribution take the independent two-plane counts, and for a single contribution the one-plane counts. Evaluate each base-two exponential by rounding its exponent up in units 1/1024, and then rounding its fractional power up at 48 fractional bits. The mantissas are verified by 1024th powers.

For an integer numerator z, put i=⌊log₂ z⌋ and y=1+⌊2⁶⁴z/2ⁱ⌋. Then 1024 log₂ z is bounded above by 1024(i−64) plus the bit length of y¹⁰²⁴. Subtract the known power-of-two denominator. The sum of these upper log bounds on the part, divided by 1024, gives l≥log₂ E_grid 2^(tG/10¹²) by independence. Set the cap to ⌈10¹²(b+l)/t⌉. This bounds each reference probability above the cap by 2⁻ᵇ using Markov. The checker sums the caps exactly. Exceeding the target forces an exceedance on at least one part.
