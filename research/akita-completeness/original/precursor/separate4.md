# Four separate comparisons suffice at L5

**Which hypothesis does this eliminate?** The [fifth-stage estimate](narrowgrid.md) no longer needs the simultaneous law R of 126 T₂ products through X₂, its response and opening and the remaining products. Four separate marginal comparisons suffice. Each uses sixteen T₂ products with eight other products retained. Nothing has to be held outside those 24 products. In particular the four comparisons need no joint independence from one another or from any earlier observation. This reduces the unpaid earlier law in the fifth field of [the unrestricted theorem](../unrestricted.md). The marginal comparisons, F₃, B₃, V₃ and d₄=0 still need justification on arbitrary requests.

For every fixed input and query use [the original experiment](../Challenge.lean). Take a retained submeasure at X₃ satisfying the comparisons below, then use the actual continuation with first passing. On this law, writing G for F₃, B₃, V₃ and d₄=0 when reached as in [lastcells](lastcells.md),

    E[1{G, p₄≥1/200, reach X₅} (1−p₅)⁴⁰⁹⁶] < .812 · 2⁻¹³³.

All conditioning and measurements for the later tests keep their original meaning. Use a preselection restriction measurable at the X₃ record, including any earlier readings needed to compute the state. In particular do not condition a fresh proposal or a later affine fiber on a future event. One may include further restrictions inside the final nonnegative expectation. Charge mass removed from the original law separately.

## What the earlier comparisons need to preserve

Use a separate test for each r=0,…,3. Take the following mask rows S and tile indices I. A vertex is j=8t+i with t∈I and 0≤i<8. Write J for these 64 vertices.

| r | S | I |
|---|---|---|
| 0 | 7,8,10 | 0,1,8,9,10,11,12,13 |
| 1 | 7,8,10 | 2,3,4,5,6,7,14,15 |
| 2 | 6,7,10 | 0,1,8,9,10,11,12,13 |
| 3 | 6,7,10 | 2,3,4,5,6,7,14,15 |

The corresponding X₃ cells have indices 512s+128r+j. The three products at t have flattened indices 64s+16r+t−414 in T₂, by [the layout](../StockFold.lean). At each t designate two members of S. For instance use the first two for which [narrowgrid.active](narrowgrid.py) holds at that cell. [separate4.positions](separate4.py) verifies availability. Dominate the marginal of these 24 products by the following law on all nonnegative tests.

* Use an arbitrary law of mass at most one for the eight undesignated products.
* With these retained, use independent 128-word uniform field products for the sixteen designated ones.

One can also use mixtures of these upper comparisons of total mass at most one, with the designation or S chosen on each part. The proof only uses the eight listed tiles, at most five distinct active mask rows, and two donors per tile with the rest of the active entries there fixed. In this variant one can use the cells directly, before packing, with independent uniform digits from −8 to 7 on both donors and total mass at most 4100/4096 including grid density. The four marginal tests must all apply to the same retained measure. R implies them by projection and the radix-16 grid at density η^(16·128), η=2³²/p, p=2³²−99.

## Observation order

Use [penultimate](../terminal/penultimate.md) up to the later pointwise energy price and [lastcells](lastcells.md) up to the twelve-cell price. Apply the comparisons through T₄, then V₃, B₃, F₃ in the same reverse integration order, using the first-success multiplier 200 at L4. The estimates left to make concern only the first four O₄ outputs. They use the actual subprobability of reaching X₄ from the retained measure and a fresh point (u,v)∈K×K⁷, |K|=Q=p⁴. On this law no grid density or selection cost is applied to a zero character.

For a single row r, at vertex j the two columns are the packed radix-32 low and high digits of response z₃[128r+j] on passage. Write Aⱼ,Bⱼ for the corresponding vectors of 32 lanes over K. The point u combines them as (1−u)Aⱼ+uBⱼ. At u₀=32/33, multiplying by 33 recovers the packed response. The sixteen pairs of lanes each correspond to eight physical words as in [opening](../terminal/opening.md).

Use positive exceptions at the original response via a union over 4096 prospective masks. Hold all masks outside S fixed, and draw the active masks repeatedly with the setup and the entire X₃ common to all draws. For a fixed record, event probability a in one draw, and successive exclusions of probability at most δ per new tuple, the joint event with d draws has probability at least (a−δ)₊ᵈ. Apply Jensen before using the grid upper bound. In particular the total comparison price is at most 4100 outside the root. The active masks are independent on alphabets of size L=2¹²⁹ before passage.

The critical cancellation occurs **before** using any of the four marginal tests. Take differences between the recombinations of two draws at j∈J. All inactive terms cancel, even when their entries depend on the two donor cells in every possible way. After this step only the active entries on J occur. Upper bounds on these necessary conditions use the linear response off pass. With masks fixed and the undesignated cells in the comparison fixed, different j now have disjoint independent donor digits. This step also explains why the old simultaneous observation hypothesis can be dropped.

## Character and rank estimates on one row

Fix a nonzero K-form H on this row. Use [the difference tests](narrowgrid.md#grid-positions), restricting to J. For constancy of the recombinations use two draws with at least one nonzero mask difference on each pair, costing at most 10/L². Every nonzero mask difference is a unit on both factors. At each j after the first, the four prime pivots for H cost 16⁻⁴. Including the square root and external charge gives less than 2⁻²³⁸.

For split recombinations use the four-draw test on a rectangle in J. For each bipartition of the seven axes use the best complete a by b rectangle found by [narrowgrid.rectangle](narrowgrid.py) on these vertices. If all four draws split, the three differences have column affine rank ≤4 in K^(3a). The direct-sum mask test excludes at most 10((Q−1)/(p−1))9⁸/L² per draw. At least b−5 stalls are necessary after the first column, each costing at most 16^(−4(3a−4)). Include the binomial choices of the four increases. Taking fourth roots before summing over the partitions gives less than 2⁻⁶⁸ with the selection charge. No unobserved entry of a split rectangle is used.

For each subset of m pairs require affine rank at u₀ at least nₘ, where

    m    1  2  3  4  5  6   7   8   9  10  11  12  13  14  15  16
    nₘ   2  3  4  6  7  8  10  11  12  14  15  16  17  18  20  20.

If three draws all fail, the two stacked differences have affine rank at most 3(nₘ−1) in K^(4m). Use the two-by-two invertibility test on every donor pair in both ring factors as in narrowgrid, at cost 20/L per draw. With h=4m−3(nₘ−1), t=63−4m+h, the simultaneous price is at most binom(63,t)16^(−4ht). The cube root, mask cost, union over subsets and external price give failure probability below 2⁻⁷¹ for this row.

Define E separately for each row, independent of v, as in [lastcells](lastcells.md). On rank success take the roots of a maximal nonzero minor over K(u) of the vertex differences for every pair subset. Thus |E|≤e=32·2¹⁶. Include the empty set convention on failure. Off E and apart from a possible constant low slice, [projective cancellation](../terminal/projective.md#cancellation-on-the-high-axes) bounds the signed expectation for H by

    2/Q^(3/2) + (10⁶+6e)/Q² + 7·2⁻⁶⁸/Q + 2⁻²³⁸ + 2⁻⁷¹/Q < 2⁻¹⁹⁰.

Indeed on rank failure the constant-slice term costs at most 1/Q unless fully constant, already charged. The estimates are for a specified H and require no union over frequencies.

## The twelve-cell range charge

Use [the single-cell calculation](narrowgrid.md#single-cell-comparison) on all four rows, treating every row as the one with arbitrary translations. The prefix ranks above dominate 5m/4. With the size-20 minor in each row, at most two removed values per row can have rank at most eleven by multiplicity. Pay eight whole ceilings, then use the 48-word cost on the other removed values. The two low Boolean faces retain their original cost.

Each of the fourteen single Boolean faces of v contains at least sixteen vertices in J. Test the twelve double-weight pairs there at u₀ for affine rank at least eight. On failure in two draws their difference has rank at most fourteen in dimension 24. Require all active mask differences nonzero, charging 5/L. On sixteen samples the remaining event needs at least one stall at codimension ten or more. Its probability is at most 15·16⁻⁴⁰ before the square root. On success the minor loses rank for at most eight values of u. Across all four rows this totals less than 2⁻⁴⁸ on the face. At other values select 32 independent prime word functionals, all double weight. For an energy threshold of 200,000 apply [the word estimate](lastcells.md#removed-low-values-and-boolean-faces) with weight 64 and charge 160·1024 for the rest. The union over the twelve cells, including the failures on this face, is below .003807.

The [lastcells checker](lastcells.py) uses these prices in the separate calculation. The resulting cost below the energy threshold in units of 2⁻¹³³ is below .508. This includes the point discard and the odd-column exception. It uses no rank test combining two different opening rows.

## One-row energy on the regular part

Let U be the total energy of the four openings. Bound U≥x by a union of the four single-row tails at x/4. For each row use the middle and upper word envelopes g of [listgrid](../terminal/listgrid.md) with center ν and its constants A,W. Use V=760² and 690² respectively for the second moment of g−ν. [separate4.design](separate4.py) checks these against the exact histogram with the .07 error in norm. Set Z=Σ w(g−ν)/7000 over this row's 128 words. At the indicated event Z≥(x−896(ν+4))/28000.

For the possible constant slice at an unspecified u outside E, retain the hit counts of [lastcells](lastcells.md#the-constant-low-slice). Order the occupied pairs by decreasing hit count. For l hits in one pair use prices 1,bₗ,cₗ for zero, one or two independent K constraints. Use the same moment convolution for cₗ, replacing the largest coefficient bound by W/A on the normalized measure. In detail with d=1/(5A), at one hit use c₁=max(d,W/(8A)), b₁=max(1/8+d,W/(4A)). At two hits and beyond use bₗ≤(1/8+d)²+V/(4A²). These are upper prices, with running minima for convolutions of subprobabilities.

Write rᵢ for a pair's rank increase in the chosen order at generic u. Its prefix sum must meet nᵢ. For a fixed sequence of increases let aᵢ be the corresponding price. The reverse membership tests in lastcells imply the following upper bound on the mass of the normalized frequencies with a constant slice somewhere outside E,

    ∏ aᵢ + Σᵢ (1+Σⱼ<ᵢ rⱼ) ∏ⱼ≠ᵢ aⱼ.

For the first term each test is an identity over K(u), so evaluation anywhere outside E suffices. Otherwise at the first failed identity in reverse order, the rank of the preceding design is r=Σⱼ<ᵢ rⱼ. There are at most r+1 candidate values of u from a nonzero augmented minor. That pair incurs no other restriction in the upper bound. For each candidate, continue with the remaining frequencies, still independent and subject to their fixed-value prices. No term depends on an order chosen using those frequencies.

[charges4.py](charges4.py) computes this by retaining upper bounds a,b on the product and the whole expression at each attainable prefix rank r, initially (1,1). Appending price y sends them to (ay,by+(r+1)a). Maximize each component separately at the new rank and delete ranks below the prefix requirement. Cap at one and average over the multinomial counts on four pairs of weight one and twelve of weight two. For u pairs with equal largest count j among n occupied pairs, k of them single and w of the n single, choose them in binom(w,k) binom(n−w,u−k) ways. On t remaining labeled hits the assignment factor is

    t! · 2^(j(u−k)) / ((t−ju)! (j!)^u).

Recurse on the remaining pairs after selecting the occupied sets. The total unpriced weight is checked to be 28ᵗ at every order. Denote the resulting prices by hₜ.

Thus for a polynomial square P(Z)² on the regular part the bound is the independent moment plus

    Σₜ |[zᵗ]P²| (224A/7000)ᵗ (2⁻¹⁹⁰ + hₜ/Q).

The independent term uses the histogram norm estimate of listgrid with 32 single weights and 96 double weights. The checker uses degrees 3,7,12 for the middle envelope and 21 for the upper, verifying positivity of the shifted coefficients at the start of each interval before using the value at its threshold. Take the least applicable bound and one.

## Removed values for energy

On rank success at u₀ every pair has rank two. In a given row at most 32 low values can lose a pair rank, by the sixteen order-two minors. At the other removed values the eight physical words of each pair admit the [eight-word bound](../terminal/finish5.md#exceptional-tails-and-sum) T₈(x), with Jensen over the equal-size pairs. Use the entire remaining v grid in each such bound. A pair at rank one has at most one constant physical word. Indeed two such monomial kernel vectors would violate the alternating product identity of [finish5](../terminal/finish5.md#ratio-exceptions-and-boolean-faces). The other words can be split into two independent sets of capacity four by the same argument there. Price the constant, if present, at 5124 in place of 1711.5. Thus with no zero-rank pair one can use T₄(x−112(5124−1711.5)), taking one up to the centered mean. At u=1 even a constant word is a packed high digit of magnitude at most 32, below the base in energy. Charge that value by the same last bound even at rank zero. At u=1 apply Jensen across all 64 pairs jointly before the union over rows. This accounts for one exceptional value in total.

It remains to justify this treatment when a pair could collapse at a finite ratio R=u/(1−u). If it collapses at all, at least one of its two B lanes varies with j, since otherwise the pair would also have zero rank at u₀. Hence R is a ratio of two differences of four-component lanes, with at most 63⁸ choices. This uses both actual digits on passage, each on −16,…,15.

Fix such a ratio and a pair. Take two prospective draws differing on each active row, at forbidden price ≤5/L. If both pass with a collapsed pair at this ratio then their **first** logical lane has a constant difference in the corresponding low-plus-R-high combination. At one vertex let d be the four raw response differences in this lane and k the four high-digit differences. The tested value is

    d + (R−32) k   in K,     |dᵢ−32kᵢ|≤31.

Here d uses only active entries, even though k might depend on all translations. At the first vertex there are at most 2⁴ choices for k at fixed d. For every subsequent vertex choose four invertible prime pivots in one donor for d. They exist by the unit property and invertible packing. Each integer entry of the four-column submatrix has magnitude at most four since a mask difference has magnitude at most two and packing adds at most two sites. The range length of dᵢ at fixed nonpivots is at most 4·4·15=240. Thus at most ten integers kᵢ are possible. For each choice, the required d is fixed in the four basis coordinates modulo p, leaving at most one pivot assignment. The resulting independent count is at most 16(10/16)^(4·63). This upper comparison uses no translation after listing possible k. Apply the square root and sum the prices on the fresh u grid. All finite collapses on rank success together cost at most

    4100 · 64 · 63⁸ (5/L + 4(10/16)¹²⁶) / Q.

## Putting the prices together

Let b=max(x,1700000)−1700000. At U≤x the pointwise upper bound for energy excess after the common endpoint discard is

    min(1, (200/4096) exp(−max(96.99−.000080b, 86.53−.000060b, 64.25−.000040b))).

Use [point4](../terminal/point4.py) at the nominal opening ceiling 1,700,000 before increasing the ceiling as in [finish4](../terminal/finish4.md). Each list pays at most its largest tilt times b. Keep the exponential even when the displayed maximum is negative, before imposing the cap one. The geometric selection multiplier 200 applies on the original event p₄≥1/200. Integrate the tails against successive price increases in steps of 2,000 from 1,534,000 up to saturation. The first step pays the whole price. In units of 2⁻¹³³ the upper bounds are

| Term | Price |
|---|---:|
| Endpoint discard | .001954 |
| Ordinary energy comparison | .079262 |
| Removed values with full pair ranks | .077357 |
| At most 32 further values per row and the high endpoint | .144590 |
| Finite collapses | .000160 |
| Total energy | <.304 |
| Remaining exhaustion | <.508 |

Run the last_bits and mask_differences sections of [replay.py](../replay.py) after the checks of narrowgrid. These verify the arithmetic of the written estimates. The proof leaves the four marginal laws and the later affine hypotheses open at the unrestricted quantifier.
