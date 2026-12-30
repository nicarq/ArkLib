# Conditional prices across columns

The remaining sufficient hypothesis at `a2d3d36bf` is [E[M] ≤ 4054/2¹⁵⁰](joint_tilt.md). It stays open. The method below removes the charge at affordable sign prefixes. A new obstruction concerns the cost of forgetting shared signs within a label. It is possible for **every** one of 2¹⁸⁶ labels to have an expensive relaxation even with a small observed price on a genuine completion.

## What is counted

Fix the original tape, points, earlier attempts through X₂, pairing data and fresh L₂ supports as in [the sign experiment](movement.md). The remaining 930 signs are independent before passage. At a prefix write Y = y₀ + Cε for the remaining signs, with the original wrapped taps. At stage two [Stock.masks](../StockSampler.lean) uses the unfiltered candidates and Stock.admits tests all 131072 raw letters for the interval [−2184,1911]. For each passing letter write Y = ℓ + 16m + 256h, all digits in [−8,7]. With weights (1,2,2,2) repeated 32 times, their squares go to columns 3t, 3t+1 and 3t+2 modulo 512. Denote their column totals by R. A charge needs

    U = ∑ⱼ Wⱼ(ceil(Rⱼ/50)) > T = 499200000000

with the [original offsets and saturation](band_rows.md). It also needs a hit on an enabled edge of the original minimizing graph. Use its actual charge after all earlier restrictions. Dropping necessary conditions in an upper count never changes the graph or the event.

### One rule for counts and projections

At each prefix p choose any [five-basis label](joint_tilt.md) Z of the remaining signs. The empty label always works. For a single edge let X ∈ [0,1] be its charge before this schedule. For a common schedule use the sum of charges divided by 512·511. On label z choose a vector u and price a ≥ 0. Count a residual H ≥ 0 such that

    X ≤ H + a exp(⟨u, ε⟩ − ‖u‖²/2).

Then c(p) = E[H] + E[a] bounds E[X | p], where these expectations average the same suffix, including all the label weights 2⁻ʳ. This follows by (A) on each label. A sum of such exponentials works by linearity. For a halfspace ⟨u,ε⟩ ≥ t take a = exp(‖u‖²/2−t). The residual may charge the other completions at full price or a certified fractional cost. Take a = 0 for pure counting. For example [04](prefixes/04.md) certifies four simultaneous site excursions on the first tape below 2⁻¹⁸⁷. For this event use the appropriate cost on each orthant and H zero on the detected event, retaining a bound for everything else. This does not price the entire hit by the four-site estimate.

Use the [existing adapted score](movement.md#a-test-with-an-optional-stopping-time) S starting at zero. Stop at the first p with

    c(p) ≤ exp(S(p)) / 2¹⁸⁶.

The total expected charge collected at those prefixes is at most 2⁻¹⁸⁶ in normalized units. At a stop use the local inequality. Else average the two child estimates and use the supermartingale inequality for exp(S). At uncollected leaves the payment is zero. No factor for the number of depths or labels occurs. The threshold 2⁻¹⁸⁶ is used directly here. It covers the earlier S ≥ 129 test by clipping c at one. In particular one may improve each of the existing stopped schedules with this rule without losing its earlier crossings. Choose the rule using the prefix only. Recalculate suffix labels on that prefix, without first conditioning the score process on future observations.

Use the [existing allocation](joint_tilt.md#less-extreme-projections) of 30400 common schedules, 1993 per edge, one weighted-residue and two lots of 187 tests. The count is 32768, each costing at most 512·511/2¹⁸⁶ across all edges. Integrate on the earlier good submeasure without dividing by its mass. With these tests selected, the remaining E[M] ≤ 4054/2¹⁵⁰ suffices for E[K] ≤ 4056/2¹⁵⁰. There is no requirement that the residual have the same conditional law as K. No new application of a core or graph argument to the residual is made. The earlier coverage, q₀, shared setup, first passing nonce, (33) and L4 through L6 remain as before. Image rank is unrestricted. The results below concern these count bounds before the other gates.

[PrefixCount.lean](PrefixCount.lean) checks the finite weighted implication `count_and_tilt` under pointwise domination and normalized exponential means, `first_count` under local cost bounds and a nonnegative supermartingale, and `exact_decision` under the integer comparison hypotheses below. The correspondence to the stock experiment and the choice of schedules are written deductions.

## A conditional count that works late

At each label split every 16 consecutive sites within a cell into two eights by one of the four binary index bits. For each digit plane separately, maximize the weighted sum on each eight over the same label fiber. Add both maxima and take the smallest sum among the available splits for that window. This dominates the true contribution pointwise, so there is no charge for the choice of split. Sum the results into R and evaluate the monotone prices. For any label passing this upper price test U ≤ T, the conditional charge is zero. Otherwise one can count the remaining completions or bound their fraction. This argument works with any finite collection of partitions, any coefficients and any rank.

On the first rank-zero replay, fix the first 920 signs from the [usual words](movement.py). Group the remaining ten signs into consecutive fives and use their two parities. Each choice of one coordinate in each group gives a basis. The 256 completions per label were exhausted. Use splits in order of bits 3, 2, 1, 0.

| Splits used | Ignoring labels | Smallest cap across labels | Largest cap across labels |
|---:|---:|---:|---:|
| 1 | 623528053300 | 507228136239 | 509627059207 |
| 2 | 570154214723 | 460554157964 | 461980403004 |
| 4 | 531242764540 | 427043925120 | 428552271443 |

Thus two splits with the five-basis labels clear all completions. Even four without labels leave a gap in this price comparison. Full enumeration of the true joint prices gives a maximum of 76297286816. The highest individual R on any completion is 23116, so no hit is possible on this prefix. This tests the precision of maximizing over small groups. It does not give the mass of prefixes where such a comparison works.

## An obstruction at the root on all 186-bit labels

Keep the first replay's actual earlier folds and fresh supports. At the root, in natural row and increasing tap order, group consecutive fives and observe the parity of each, giving 186 bits. Each label is uniform and has 2⁷⁴⁴ completions. On **every** label each of the 65536 tested low blocks of eight sites can simultaneously attain its eight largest squares, even restricting that block's witnesses to raw in-range completions. This is a separate witness per block. The tested windows and splits are those above.

### Why all low lifts are possible

Form two disjoint pairs in each quintet, leaving one sign alone. Toggling both signs of any pair preserves the label. Partition each label into orbits of these 372 toggles and work on an arbitrary orbit. After absorbing starting signs, the raw vector on the eight sites is a constant plus a sum of 372 independent signs with coefficients equal to signed pair sums. Modulo two the coefficient columns are simply the XORs of the two tap columns, independent of orbit. Each block admits a pairing with **40 disjoint binary bases**. The [integer checker](prefix_blocks.cpp) greedily extracts the bases. Of 16384 blocks per split, in bit order 0, 1, 2, 3 respectively, 5, 8, 5 and 61 required rotating the pair choices. The chosen pairing may vary by block.

On each site's parity class, subtract a fixed representative and divide by two to get residues in ℤ/8. A frequency y in (ℤ/8)⁸ has absolute character mean

    ∏ₖ |cos(π⟨y,C′ₖ⟩/8)|,

where C′ has the signed pair columns. Discard all but the 40 bases. For each y the product of the 40 block factors is bounded by the average of their fortieth powers. Each binary basis has odd determinant and thus acts bijectively modulo eight. Summing over y gives the upper bound, **including the zero frequency**,

    L = (1 + 2(cos(π/8)⁴⁰ + cos(π/4)⁴⁰ + cos(3π/8)⁴⁰))⁸ < 1.92.

Use 0.924, 0.708 and 0.383 respectively as strict upper bounds. Inversion gives probability at least (2−L)/8⁸ > 2⁻²⁸ for each eight-letter low pattern on every orbit, hence on every label. In particular use −8 at even sites and ±7 of a prescribed sign at odd sites. By (A) on the whole label the chance of any raw letter out of range is bounded by

    2¹⁸ exp(−1912²/(2·32586)) < 2⁻⁶⁰.

Here 32586 is the maximum squared tap norm and all out-of-range values have magnitude at least 1912. Subtract the exception **after averaging the orbits**. This proves the claim without assuming the entire set of lows is uniform.

### Even keeping the actual joint middle and high digits

Replace only the low contributions by their separate eight-site maxima. On every label the resulting low sum Lⱼ in each column is the sum of the parity maxima, irrespective of the chosen splits. Keep the full true joint distribution of middle and high letters conditional on that label, discarding out-of-range completions without renormalizing. In this relaxation,

    Pr[raw in range, U > T and at least 22 minimum enabled hits | label] > 1/30.

To see this, first work before the range restriction. For a site let cₖ be its signed tap coefficients. At frequency h on the parity class modulo 256 the unconditional character factors have angle xₖ = πhcₖ/128. Conditional on a quintet parity the factor is a phase times the product of cosines plus a phase times the product of sines. Its modulus is at most the sum of the two absolute products. Hölder on these two terms bounds it by the product over the five taps of

    (|cos xₖ|⁵ + |sin xₖ|⁵)^(1/5)
    ≤ (1 − sin²(2xₖ)/2)^(1/4) ≤ exp(−2 dist(hcₖ,64ℤ)²/128²).

The first inequality compares the fifth and fourth norms. For the second, use the chord of sine on [0,π/2] after reducing to the nearest multiple of π. Quintets are independent conditional on their respective parities. In fact the same bound holds for any label with five disjoint bases. Use the character expansion in (A), apply Hölder over the five basis products and bound each unused factor by its two-entry fifth norm.

For h = 1,…,32 the exact sums of squared distances are at least 21280 at 1 and 85120 elsewhere. Reflect and repeat modulo 64. Frequency 64 has zero coefficient in the function m² since each middle residue occupies eight consecutive values on the parity class. Of the other 126 nonconstant frequencies four therefore cost less than 1/12 each and the rest less than 1/12⁴ by exp(5/2) > 12. The mean of m² on a uniform parity class is 43/2. Each Fourier coefficient has modulus at most that mean by nonnegativity.

Consequently on every label the expected average column middle energy exceeds 6300 since the total weight per column is 448. This average is at most 28672. It exceeds 5500 on a fraction greater than 1/30 even after subtracting 2⁻⁶⁰ for the range exception. No independence between columns was used.

On this event take rⱼ = Lⱼ plus the middle energy, dropping the nonnegative high energy. The actual Lⱼ have minimum 24712 and sum 12957149. Testing every integer in [21952,57344] against the direct tables gives

    ∑ⱼ Wⱼ(ceil(rⱼ/50)) ≥ 150000 ∑ⱼ rⱼ − 1768803794624 > 597168555376.

At least 22 columns have middle energy at least 4439 since 21·28672+491·4438 < 512·5500. Each of them hits the others by 2(24712+4439) = 58302. At argument 1167 the 22 smallest price differences sum to 509458709019, exceeding the remaining 498078549743. Hence each of these rows requires at least one enabled hit by the [row characterization](band_rows.md). Feasibility depends only on the earlier offsets and is checked on this tape by [the earlier replay](joint_tilt.py).

This isolates a loss of shared information. Even perfect counts for the other two planes cannot repair independent maximization inside those low blocks at the root. The relaxed combinations need not come from a common sign vector. The bound concerns price and minimum rows before the other gates. It implies **no lower bound on M or exhaustion**, and does not exclude other label choices, larger groups, or estimates that integrate the earlier mass.

[PrefixBlocks.lean](PrefixBlocks.lean) checks `forty_blocks` for 40 permutations on the eight-coordinate residue cube, `atom_survives` given the inversion inequality and discarded mass, and `middle_forces_mass` given the normalized weights, conditional mean and cap. The same file checks `forced_rows` from the linear price bound, low minimum and sum, and middle average and cap. It checks `counted_columns` when the 1167 row inequality holds and the 22-column weight exceeds the room. Each row omits itself, so the enabled column this gives in the set is a different endpoint. Binary invertibility, Fourier inversion, the trigonometric estimates, the original tap calculation and the price and graph applications are written or computational steps. The split into groups of five is a choice of test. The obstruction does not cover every possible five-basis matrix.

### A necessary mass bound for this relaxation

Suppose a proposed upper bound pays the relaxed price and minimum row count above on a set of earlier data and supports of original submass q. Require the same lower estimates there, including the same label coverage, and no further discount for the other gates. Integrating the conditional lower bound gives cost at least q·22/30. Therefore fitting that upper bound into 4054/2¹⁵⁰ requires

    q ≤ (4054·30/22) / 2¹⁵⁰ < 2⁻¹³⁷.

`retained_mass` checks the strict comparison from those cost hypotheses. This is a necessary condition on a specific upper-bound method. The calculation supplies neither a lower bound on q nor a restriction on histories costed using the actual joint signs and all the gates.

## An exact price count for 31 shared signs

Use the [dense lift](joint_gate.md) with fixed images, the same supports and the other 899 signs fixed as drawn. Row 25 is constant −8 on **882** cells, including 281 with other contributions. It vanishes elsewhere. With aₜ indicating activity, each letter is

    Yₜᵢ = bₜᵢ + 8 aₜ uᵢ,      uᵢ = ∑ εₖ − 2 ∑_{tap k ≤ i} εₖ.

The bₜᵢ include the other signs. All letters are in range. Label the first 30 signs of this row by the six successive quintet parities of their positive bits, least significant group first. Each label has five disjoint bases and 2²⁵ completions.

Let Z be the weighted middle energy of the bare walk 8u. Column j has Rⱼ = nⱼ Z + Bⱼ where nⱼ counts active middle cells. For each site and each odd u between −31 and 31 subtract aₜ times the bare middle square from its middle square. Sum the separate minima and maxima for this difference, the actual low square and the actual high square with the usual weights into lⱼ and hⱼ. These deterministic limits on Bⱼ give two monotone comparison prices.

* For Z < 2401 the upper price is at most T. For Z ≥ 3225 the lower price exceeds T.
* Any crossing therefore has R ≥ l + 2401 n. On this vector the lower and upper [minimum row counts](band_rows.md) both equal 101714. Every feasible graph counts at least as many hits on a larger vector, since each fixed graph does and feasibility is unchanged.
* Between these two cutoffs use r in [lⱼ+2401 nⱼ, hⱼ+3224 nⱼ]. Take the integer floor of the endpoint slope of Wⱼ(ceil(r/50)), or zero on singletons. Subtract this slope times r and take both extrema over every integer in the interval. The resulting affine bounds sum over columns. If they straddle T evaluate the original table exactly.

For the count split the taps after 15. With a and b positives in the two halves the integer state (u+31)/2 starts at a+b and at the midpoint is 15−a+b. A positive tap decrements it and a negative tap increments it. The first tap is at zero. Precompute the vector contributions on each interval for each state. For fixed a,b the two half vectors add exactly. Pair all half paths once, XOR their labels and apply the price comparisons. The second run traverses the taps in reverse, flips signs, reads states before each reversed step, splits after 16 and converts labels back. All counts agree. The two Z cutoffs are independently counted by [the scalar calculation](movement.py).

| Count among 2147483648 paths | Number |
|---|---:|
| Forced by Z ≥ 3225 | 296772550 |
| Possible from Z ≥ 2401 | 524991990 |
| Needing a full table sum after both comparisons | 36957858 |
| Actual U > T | 358375861 |
| Least crossings on one label, label 34 | 5405193 |
| Most crossings on one label, label 12 | 5724793 |

The table counts the price event, which here forces the stated minimum graph count. The method still visits all pairs of half paths. The affine test saves full table evaluations and does not remove exponential scaling. The minimum graph is evaluated before the exclusions. The [601-cell bound](prefixes/09.md) forces fewer crossings but holds for every choice of the other signs. This earlier grid is already excluded, so neither count contributes a newly discharged probability on the remaining prior.

## What remains and how to reproduce it

A sufficient proof still has to control the sum of the **unstopped** charges under the earlier good submeasure. The two demonstrations disagree sharply about how much local maximization costs at different depths. The next estimate should keep one sign assignment for **several low blocks and their middle carries**. In particular, bound the fraction of completions with many simultaneously high blocks, weighted by the actual row price differences as in [01](prefixes/01.md). Count the joint event on the same label instead of summing separate maxima. The root obstruction rules out trying to finish with the tested low maxima and merely improving the other two planes. The 31-sign count also shows why passing to a uniform estimate on every fixed earlier observation would discard information needed from the earlier tests.

From original with NumPy, a C++20 compiler and the existing stock replay dependencies run the following.

```sh
python3 -B diagnostics/prefix_blocks.py
python3 -B diagnostics/prefix_count.py
python3 -I -B diagnostics/prefixes/replay.py
```

The two drivers regenerate the [rank-zero fold](residual.md) and the second also regenerates the dense fold. The ten isolated checks and [discovery log](prefixes/discovery.tsv) belong to the [method ledger](prefixes/README.md). Their alternatives are not cumulative budget deductions.
