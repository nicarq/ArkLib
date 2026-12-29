# Three large columns occur too often for the two-tail test

**Result on the original law.** There is a fixed admissible coefficient table f and ordinary query r for which

    TwoTail.tailMass f r (fun _ => True) > 2⁻¹¹⁰.

In fact the event `TwoTail.third` alone has this lower bound, on the active branch. It also holds on the first-passing law. Thus the [maximum and third-exceedance proof](../TwoTailLaw.lean) **cannot** discharge the third field by its stated tail hypothesis for unrestricted inputs. This is a failure of a sufficient condition. It gives **no lower bound** on either `exceptional f r 3` or `exhaustion f r 3`. The [price implication](rotationgain.md) can still be used without the two order statistics.

This is a written proof with exact finite checks. The input construction, uniformity, Fourier comparison and packing arguments are mathematical steps. The arithmetic check alone does not establish them. All positions start at zero. Use [StockSource](../StockSource.lean), [StockSampler](../StockSampler.lean), [StockFold](../StockFold.lean) and the [fresh proposal experiment](../EndpointLaw.lean), with one proposal at each of L0, L1 and L2 and all three passing indicators.

[ThirdFloorLaw.lean](../ThirdFloorLaw.lean) defines the input, query, three columns and fifteen-slot replacement. `ThirdFloor.mean_redraw` checks the law of that replacement. `ThirdFloor.lower_of_fibers` proves a lower bound of 1.25 · 2⁻¹¹⁰ on the actual `TwoTail.tailMass` from the prefix mass, retained mass, second moment, nonnegativity, conditional grid probability and integer cost hypotheses below. [ThirdDeficitLaw.lean](../ThirdDeficitLaw.lean) checks the packing overlap used by the Fourier estimate. The instantiation of all those hypotheses is a written proof, **not** an end-to-end Lean theorem.

## One fixed request

Write q=2³²−99 and D=2048. A big setup slot U[c] contains the D consecutive words starting at Dc on the single uniform tape. Let v be the length-D binary vector equal to one at indices i with i mod 128 < 64 or i mod 4 = 0, zero otherwise. Take the zero ordinary query. In **block 1022** use the following pairs (t,c).

    (3,54)  (7,68)   (7,218)   (11,88)   (15,204)   (19,236)
    (23,46) (59,250) (55,32)   (55,128)  (58,32)    (58,128)

For each pair put s=(256t+c)/6. Set the D coefficients starting at D(512·1022+⌊s/5⌋) to 4·128^(s mod 5) times v. Everything else is zero. These twelve nonzero packets are distinct, avoid packet zero and lie inside the representative range. Thus `Stock.native` has just the twelve slots s at 4v. This is rank one on both large factors. It gives zero root opening. For the root response the absolute bound is 51·4. Its digits in X₁ start at precisely the listed positions. The X₁ slots coming from T₀ start at row 109 column 106. Only the nine indicated response rows and row 109 can be nonzero. Every L1 proposal passes since 10·31·4≤1911.

We use the short-cell observation of [grouped](grouped.md) at degrees 128, 256 and 2048. For n any of these, Xⁿ+1 has the two irreducible factors X^(n/2)±ι, with ι²=−1 in the prime field, because q has order n/2 modulo 2n. A nonzero polynomial of n coefficients of magnitude at most 16 is a unit. Indeed vanishing on one factor would force every corresponding pair a,b to have q dividing a²+b², impossible for a nonzero pair. This also proves the claimed native ranks.

## A prefix event that forces six low cells

Fix any root proposal. On each listed initial slot the X₁ low digit is −4w, where w is the binary convolution of v with the 31 odd expanded root taps. In particular w=1 at indices divisible by four, so [noEarlySource](../ActivityLaw.lean) is false. At i=16k+a, 0≤a<16, with a not divisible by four, w[i] has the form f₀(k) where f₀ has period eight and f₀(k+4)=1−f₀(k). This uses the stride 32, reduction modulo two, and the odd number of odd taps. The property holds even if the root support distribution is biased.

Take I={2,3,10}. Use the [two coincident low readings](maskfloor.md#two-coincident-low-readings) on X₁ columns 32 and 128, which see only rows 55 and 58. Specifically take R=⋃_{i∈I}[8i,8i+8) with integer points, K=R∖{16,80}. Require the following of the two signed L1 masks in rows 55,58.

* Both supports are in [0,126). They agree on K. Their indicators have equal binary dot products with f₀(b−t) for b=0,1,2,3 and with the interval 16<t≤80.
* At k=16, the sum hₖ of the two signed masks with a negation for taps t>k is 2 modulo four.

Then hₖ is 2 modulo four on R. For the other residues let uₖ be the analogous sum with each tap weighted by f₀(k−t). For 8i≤k<8i+4 one has uₖ even and uₖ+uₖ₊₄=2 modulo four. Indeed across the four intervening positions both supports agree, killing the change of sign modulo four, and the f₀ values complement. After multiplying by −4 and taking low digits, singletons are 8 modulo 16. The two members of each packed pair are 0 and 8 modulo 16, in either order. Hence every packed coefficient at these cells is 8 modulo 16.

Also require the L1 row 109 support in [0,126) to avoid taps translating either [0,256) or [1280,1536) by 16t modulo D into any of the intervals [128i,128i+128) for i∈I. There are 42 allowed positions. Call the conjunction E. Its probability is at least

    α = binom(42,31) 2⁻⁹⁸ · 2⁻²⁰² ∑_{j=0}^{22} binom(22,j) binom(104,31−j)² > 2⁻⁸⁸.

Every support used is inside the colex prefix. The sum counts pairs matching on the 22 indices of K. Conditional on each common restriction, the remaining draws are independent with the same distribution. Cauchy–Schwarz gives collision probability at least 2⁻⁵ for the other five binary labels. The signed condition costs a further factor 1/2 since it uses 62 independent signs. E does not condition the tape.

The [layout check](thirdlayout.py) enumerates the X₂ inputs to both L2 cells i and i+512. Besides the two wanted terms, only the following X₁ columns can affect them.

* At 160,170,181,192 the bits of row 109 are excluded by its support restriction. In X₂ the first compressed bits that could enter at i+512 have slice 1, which vanishes since X₁ rows 27 through 54 are empty.
* At 106 and 138 one reads only the high L1 response digit. Only X₁ row 109 contributes, with entries of magnitude at most four. At each site a nonzero high digit requires a sum ≥120, hence at least 30 positive terms among 31, with probability at most 32/2³¹ over the unrestricted row 109 signs. Discard a conditional mass at most 3·256·32/2³¹ over these six cells.

Each of the two cells then receives a single nonzero packed input row. Every L2 mask has 31 signed taps. Its response at each coefficient is still 8 modulo 16, regardless of negacyclic signs. On an L2 pass, the physical column j=3i receives two low planes of energy 2·224·64=28672 in total.

## A second moment before testing L2 passage

Here and below take the expectation conditional on E, **before** the high-digit deletion. At j=3i the [physical middle cells](../columns.md) come from p=341+i and p+512. Let Mⱼ be the sum of their middle energies, using the periodic definition in [middledeficit](middledeficit.md) off passage.

On the first side X₂ contains packed T₁ cells from t=7,15,23,55 and on the second from t=3,11,19,59. These eight products are uniform and independent given the root proposal and X₁. Indeed take the eight U slots with respective indices 68,204,46,32 and 54,88,236,250. These are outside the root readings, each multiplies an initial nonzero low slot of its own row, and none enters any of the other seven products. The masks defining E do not change this argument.

Each selected plane reads 128 distinct field words. Its radix-16 letters are dominated by the uniform digit grid with a factor (2³²/q)¹²⁸. The four-plane factor for each side is (2³²/q)⁵¹². This is marginal domination. In particular the A₁ quotient can depend on the very same T₁ readings. The [middle estimate](middledeficit.md) averages signs before bounding the modulus of the remaining phase, so it allows this dependence. It also permits full dependence across i and between sides. By convexity on the two halves,

    Z = ∑_{j∈{6,9,30}} (21.5−Mⱼ/448)²,
    E[Z | E] ≤ 3·55.51 (2³²/q)⁵¹² < 167.

## Fifteen independent images after observing X₂

For each row r of X₂ and indicated band b use the setup slot U[64b+u]. Each band consists of 1024 ordinary 128-word cells, or 64 big slots.

| r | b | u | nonzero multiplier from |
|---:|---|---:|---|
|16|2,3,5|20|T₁[7]|
|22|6,7,9|20|T₁[55]|
|3|4,5,7|12|low response at 68|
|9|8,9|36|low response at 204|
|10|1|14|low response at 218|
|29|0,1,3|40|bit 26 of B₁ slice 0|

These fifteen products are exactly the five per column in the event. Expose the whole tape except these fifteen big slots. This fixes X₂. The check uses the following overestimates of the reads.

1. The root uses the twelve native slots, slots 1386 through 1396 for the only active outer slice, and the first 32 big slots for compression. The actual start is 11(1022 mod 128)=1386. The root A quotient also uses only the twelve native slots.
2. T₁ and the A₁ quotient use only the occupied X₁ columns. For this calculation include all the root suffix terms at their actual positions, leaving the zero slices empty. In particular the root B high quotient uses only slice 7 and never touches column 148.
3. For each active X₁ row t in a slice starting at l use the eight slots beginning at 8(t−l) for B₁ and the two beginning at 2t for D₁. The first sixteen big slots more than cover both L1 compressions. The outer and inner widths here follow [Stock.foldParts](../StockFold.lean).

Each target block of sixteen multiplier cells contains a nonzero cell on the following event.

* The first 256 words in each of T₁[7], T₁[55] and T₁[15] are not identically zero. This loses at most 3q⁻²⁵⁶. The first two conditions supply the nonzero multipliers on rows 16 and 22 since the sixteen cells contain all eight digits of these words and packing is invertible.
* At X₁ columns 68,204,218 only one low response slot participates. Every position divisible by four sees 31 signed terms of magnitude four at L1. Their sum is nonzero modulo 16, so the low multiplier is nonzero after packing.
* To see the row 29 condition, first average over U[120], outside the root reads and the active X₁ columns. It enters B₁ slice 0 against the first digit block of T₁[15]. At least one of those eight 256-word multipliers is nonzero and hence a unit. The reduced B₁ slice is therefore uniform on 256 field words. It is only here that we use this marginal uniformity, before fixing X₂. The chance that bit 26 of all their negated representatives vanishes is at most (2³¹/q)²⁵⁶. Otherwise the first two cells in the row 29 block at u=40 cannot both vanish after packing.

These failures are bounded before testing L2 passage or the middle energies. They do not depend on any of the fifteen unexposed slots. Now fix all other tape coordinates, points and proposals through L2. For each band in table order the slot of a later row multiplies only zero cells in every earlier target in that band. Each diagonal block surjects to one complete output by varying just one ordinary cell, since each nonzero short multiplier is a unit. The joint map is triangular and onto. Thus the fifteen images are independent uniform vectors of 128 field words on this fiber. Both the event justifying the pivots and L2 passage are fixed on the fiber.

## Lower bound without a joint middle tail assumption

Write G for the conjunction of the nonvanishing tests, the high-digit condition and L2 passage. Add the L2 failure charge .00472 from [Stock.early_score](../EarlyStock.lean), which is applicable at each earlier prefix since X₂ is reached and the L2 proposal remains fresh. With the losses above,

    Pr[G | E] > .995.

A selected column reaches at least 59901 if its five image planes sum to more than 59900−28672−Mⱼ. All omitted cells are nonnegative. Put

    d(m) = 1 + floor((9632−m)₊²/(9·448²)).

On every G fiber this success probability for the five images is at least 2^(−d(Mⱼ)). Here is an exact check. Each prescribed letter of the chosen digit in one field word has at least 2²⁸−99 preimages since the representative interval drops 99 integers from a full interval. Consequently the density lower factor relative to 640 uniform letters exceeds .999. Put

    A(t)=∑_{a=−8}^7 t^(a²),    B(t)=A(t²),    H=A^160 B^480.

With Hₖ the coefficients, [thirdfloor.py](thirdfloor.py) verifies for every integer m from zero to 9632

    999 · 2^d(m) · (16^640 − ∑_{k≤59900−28672−m} Hₖ) ≥ 1000 · 16^640.

This suffices also for larger m by monotonicity. The recurrence uses H₀=1 and AB H′=(160A′B+480AB′)H. No floating-point value enters the test.

On G, by conditional independence of the fifteen images, the conditional chance of the three strict exceedances is at least 2^(−n), n=∑ⱼ d(Mⱼ)≤3+Z/9. For all natural n,

    2^(−n) ≥ (23−n) 2⁻²².

This follows from 2ᵏ≥1+k for k=22−n≥0 and is immediate otherwise. Thus the mass on E, G and the three strict exceedances is at least

    Pr[E] · 2⁻²² · (23 Pr[G | E] − 3 − E[Z | E]/9)
      > 2⁻⁸⁸ · 2⁻²² = 2⁻¹¹⁰.

The cutoffs in [TwoTail.cutoff](../TwoTailLaw.lean) for columns 6,9,30 never exceed 59900, even on the zero branch. This proves the claimed fresh lower bound. The original proposal tables have independent first entries with this very law. On the event above all three first proposals pass, so the original first-passing process has at least this much mass on the same three-column event. No conditioning on arrival, retries, or choice of request is needed.

Run the `third_floor` section of [replay.py](../replay.py). It uses [thirdlayout.py](thirdlayout.py), [the mask packing check](maskfloor.py), [the Fourier bound](middledeficit.py) and the exact histogram. The displayed logarithms are for orientation only.
