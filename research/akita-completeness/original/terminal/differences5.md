# The terminal response with all 24,576 binary entries unrestricted

**Which hypothesis does this eliminate?** Remove B₃, the joint rank for the reduced B₃,D₃ readings, from the entire [terminal estimate](latefree.md). This leaves F₃, d₄=0 and C₅≤0 for that estimate. It does not price their failure, remove B₃ from the fifth-stage argument or establish [the unrestricted theorem](../unrestricted.md).

Fix any permitted input and query before the original setup. Under the same first-passing experiment,

    Pr[reach X₆, F₃, d₄=0, C₅≤0, E₆≥36,624,205]
       < 2.7 · 40.96 exp(−96) < 5 · 2⁻¹³⁴.

Here F₃ gives full rank for the 96 T₃ products before that measurement in [earlier](earlier.md). The last two conditions refer to T₄ and T₅ in [terminal](terminal.md). E₆ is the terminal source energy in physical coordinates. By [the original admission comparison](../uniform/range5.md) this supplies either terminal field of [TierBudget.lean](../TierBudget.lean) on a retained law implying these three conditions when reached. Neither of the two preceding admissions needs a floor.

This is a written argument with exact arithmetic checks. Use the same later comparisons and prices as in [latefree](latefree.md#retaining-the-later-comparisons), including the common endpoint charge. They use d₄=0 and C₅≤0. They leave estimates of U₅ on the actual subprobability μ of reaching X₅ with F₃, and a fresh point with seven independent coordinates in K of size Q=p⁴, p=2³²−99. No extra attempts or coins are introduced into the prover.

## Taking differences before selecting the mask

Use the [recombination](combine.md) and [paired geometry](finish5.md#earlier-grid-and-paired-geometry). Write u for the low axis. The other six axes interpolate columns indexed by j=0,…,63. At row r=0,…,3 the two entries of X₅ at 2j and 2j+1 are P L and P H, from the two balanced radix-64 digits of Z=z₄[64r+j] on passage. Hence at u₀=64/65 the interpolated column multiplied by 65 is P Z in each row. Use linear response directly to define this recombination even off passage. A pair indexed by k<16 in row r consists of two K lanes, or eight physical words of weight one if 4 divides k and two otherwise. Before P these are the four basis sites starting at 4k and those starting at 64+4k. There are 64 pairs.

For upper bounds on positive events in μ take the union over 4096 attempted L4 draws. Work just before T₃ on F₃, fixing the past. Use the full grid of [images](../images.md) for T₃ at cost η^(96·128), η=2³²/p. Cells [1108,1780) of X₄ before packing have groups of seven with six independent uniform radix-32 digits followed by a four-way lift depending on those digits. The 192 following binary cells in this remaining integral, after the later comparisons on the original observation tree, can be an arbitrary function of all setup data, including T₃. They are common to all auxiliary draws below. One can extend their conditional law arbitrarily at additional grid values. Everything else in X₄ is fixed.

Only successful L4 pools contribute. Keep all but one or two mask rows fixed. By [aggregate](aggregate.md) and [the filter bound](../uniform/uniform.md), for the active rows dominate the accepted masks by independent draws from the full signed shell of size L₀=binom(128,31)·2³¹. Write

    Dᵢ = 4096 η^(96·128) / .7115ⁱ

for the total cost with i active rows. These multipliers apply only to the events bounded by this comparison. In particular the constant Fourier coefficient of a square uses mass at most one.

Condition on the setup including its binary entries. If a single draw meets the desired event with probability a, then d independent draws all meet it, with successive restrictions excluding mass ≤δ per draw, with probability at least (a−δ)₊ᵈ. Average using Jensen. For the upper bound on the simultaneous event take differences of recombinations from the first draw. In the positions used below these differences involve only T₃ and fixed entries. The common binary contribution cancels **before** averaging T₃. If the upper bound is w, the price on μ is ≤Dᵢ(δ+w^(1/d)).

## A fixed nonzero character

Write the prime character as a trace of a K-linear form with row components Jᵣ, and Yⱼ=ΣᵣJᵣ(P Z[64r+j]) in recombination notation. Choose the last nonzero row r. Use active masks 5 and 6 for r<2, or 4 and 5 otherwise, numbered from zero. Both have a T₃ cell at every position 64r+j. The only binary entries in either active row are in row 6 at j≥52 of r=3, where that mask is never active for a nonzero component. Entries in earlier components may be exposed first, with j=2 omitted. Indeed a top depending on the chosen cells can enter an earlier component of another active row only at j=2. Expose the chosen cells in increasing j. At the omitted j reveal any digits needed for later tops. The checks of these positions are in [differences5.layout](differences5.py).

If all Yⱼ agree in each of two draws, the difference is constant. Forbid the identical mask tuple with probability L₀⁻². Any changed mask difference is invertible by the two factors and ternary injectivity in [masklist](masklist.md#direct-sums-from-random-masks). Thus each required difference has four prime pivots. There are at least 40 samples where both donors are low. Hence

    μ[Y constant] ≤ D₂(L₀⁻²+32^(−4·39/2)) < 2⁻²²⁶.

This gives the small-U estimate of [masklist](masklist.md#one-character-at-a-time) with F₃ alone. It also handles an interpolation constant in the six high axes for every u.

A split is as in [projective](projective.md#what-a-split-costs). For a specified partition let the smaller side index a=2,4,8 rows and the other b=64/a columns of a table. Drop the column containing j=2. Use respectively d=4,4,3 draws. Require direct sum of the prime row spaces on the donors for the d−1 differences. The forbidden probability per draw is at most

    δ = ((Q−1)/(p−1)) 9^(4(d−2)) / L₀².

This is the projected count of masklist translated by the base tuple. For each nonzero prime functional on K the two multipliers on the chosen row are the same, so one nonvanishing factor suffices for both masks.

If each draw splits across this partition, the column vectors of the stacked differences in K^((d−1)a) have affine rank at most d. Each of the d original tables contributes at most one direction. Announce which columns increase rank after the first, at most d among b−2. Every dependent column is an affine combination of preceding basis columns. Use increasing j, which respects both individual orders. For a dependent column learn the coefficients by reading its components in row order, resolving the d−1 components at one site in fixed order. A component is free only if the corresponding equation on the affine coefficients adds rank. Otherwise its value is predicted from previous equations and the basis entries in that row, already seen. There are at most d free components per dependent column. At any site the predicted equations can be written with independent triangular left sides, so q predictions there have 4q prime pivots by the direct sum. The cost is ≤4⁻⁴ᑫ even at tops. Thus one may use

    w = (Σ_{i=0}^d binom(b−2,i)) 2^(−8((d−1)a−d)(b−2−d)).

Summing D₂(δ+w^(1/d)) over the partitions gives μ[split]<2⁻⁷⁵. The two bounds are per specified character.

## Ranks needed for a possible constant slice

A rank here is the affine rank over K of the selected pairs of the 64 columns at the specified u. Equivalently it is the rank of the coordinate functions modulo constants. The following bounds apply to any specified subset at u₀.

* For m≤26 pairs, rank below m has price at most

      B(m,M)=D₁(L₀⁻¹+(2·2^(−16(M−1−2(m−1))))^(1/2)),   M=61.

  Take two distinct masks in row 5 on j=3,…,63. All four positions for each j are T₃. At the new j no needed digit has affected an earlier reading, since all crossing tops are in the omitted positions. If both draws have rank at most m−1 then their differences have affine rank at most 2(m−1) in dimension 2m. Each new sample hits a specified codimension-h space at conditional cost ≤2⁻⁸ʰ by the invertible difference and the pivots above. Use the [stall count](combine.md#counting-failures) with final codimension at least two. The same claim holds with M=29 and m≤8 on j=3,…,31 only.
* For s=1,…,10 require rank at least
  R(s)=2,3,4,5,7,8,9,10,12,13 respectively, with R(0)=0. Use three draws on masks 5 and 6 over j=6,…,51, where all four positions for both masks are T₃ without crossing to earlier observed digits. Ask for the two mask differences to form an invertible matrix on both factors. At each step forbid probability ≤2/L₀ by projecting a line or point on each factor to one coordinate and using injectivity. The map from the two donor cells to the two differences is then surjective. The stacked differences have ambient dimension 4s. If all three ranks fail they have affine rank at most k=3(R(s)−1). The price is

      C(s)=D₂(2/L₀+(2·2^(−8(4s−k)(45−k)))^(1/3)).

  In both stall counts a rank ceiling k needs at least M−1−k stalls after the first observation. Extract the final codimension price for each of these. Summing the remaining factors for each larger codimension costs at most ∏_{i≥1}(1−256⁻ⁱ)⁻¹<2.

For m=1,…,26 let l(m) be the smallest t≥0 with j=m−t positive and j binom(64,j)≤2⁴⁴ binom(m,j). Set l(0)=0. Choose the following excluded low values E before sampling the fresh point. For each m and every j-subset of pairs having rank ≥j at u₀, choose one such order-j minor of differences, nonzero at u₀. Include every u where at least binom(m,j) of these chosen minors vanish. Also, for each s≤10 and each s-subset passing the second test choose one order-R(s) minor nonzero at u₀ and include all its roots. The entries are affine in u. Thus

    |E| ≤ e = Σ_m floor(j binom(64,j)/binom(m,j)) + Σ_s R(s) binom(64,s) < 2⁴⁷.

For any **fixed** ordered set of m≤26 pairs put the pairs with multiple frequency hits first. Let s count these. Require the first rank test for every nonempty subset of this set, and the second for the first min(s,10) pairs if any. The failure cost is at most

    b₀ = Σ_{i=1}^26 binom(26,i) B(i,61) + Σ_{i=1}^10 C(i).

There is no union over all ordered sets. On success, any subset of size k in this set has rank at least k−l(k) outside E. Otherwise all the chosen minors of its (k−l(k))-subsets would vanish. The multiple-hit prefix also retains rank at least R(min(s,10)) there.

## Averaging the slice over frequencies

Use the [cancellation on the high axes](projective.md#cancellation-on-the-high-axes), including the stated external Kloosterman estimate. For a fixed nontrivial frequency the whole error off E apart from the possible one constant slice on rank success is bounded by

    2/Q^(3/2) + (10⁶+5e)/Q² + (6·2⁻⁷⁵+b₀)/Q + 2⁻²²⁶ < 2⁻¹⁹⁰.

The rank failure term only applies to the one slice. On a split use the high-axis derivative estimate 6/Q including any one constant slice. If all slices are constant use the Y constant charge.

Use f=g−ν from [listgrid](listgrid.md) with A=13000 or 4090 and W=760 or 235. A normalized Fourier hit chooses a pair in proportion to its weight then one of its eight sites uniformly and a frequency of submass |f̂|/A. For one hit use a=.12525. For two or more use b=.022 or .066 respectively. If a constraint on the pair's resulting frequency has K-codimension r=0,1,2, its price is at most aʳ or bʳ respectively. In fact at r=1 at most one site vanishes on the line and at most two nonzero sites contribute to one prime line by [the pair geometry](../precursor/lastcells.md#the-constant-low-slice). With d=.2/A and V=760² the bounds for r=1,2 on a single hit are

    max(1/8+d,W/(4A)),    max(d,W/(8A)).

For two hits apply Cauchy and Parseval, giving (1/8+d)²+V/(4A²) and d²+V/(8A²). Further convolution does not increase the maximum atom.

Keep the first m=min(26,number of distinct pairs hit), ordered with multiple hits first and ties fixed. Fix all outside frequencies. At a prescribed u, process the pairs backwards. At each step the sum so far including this pair must lie in the span of preceding pairs modulo constants. The cost is the indicated power for the rank increment of that pair. Consequently if the first s have rank at least k and the full m have rank at least n the price is at most bᵏ a^max(n−k,0), since b≤a.

To allow **some** u outside E, choose a basis of the m pairs' coordinate functions over K(u) in prefix order, and a corresponding nonzero minor. Away from its at most 2m roots all prefix ranks equal their generic ranks. Put k=max(s,R(min(s,10))) and P=bᵏ a^max(m−k,0). Test first whether the outside sum lies in the full span identically over K(u). A failure leaves ≤2m+1 roots of a nonzero augmented minor, determined independently of the inside frequencies. On identity, test the pairs in reverse order over K(u). Each identity costs at most the fixed rank price by evaluation at a fixed ordinary value. At the first failed identity on pair i, the rank of the earlier prefix is at most 2(i−1), leaving at most 2i−1 roots. Forgo the cost of this pair and continue at each root with the remaining prefix. At all these steps the candidate roots depend only on already examined frequencies. Including all identities the price away from the chosen minor's roots is at most

    P (2m+2+s²/b²+(m²−s²)/a²).

At a root of the chosen minor outside E put j=max(s−l(s),R(min(s,10))), w=max(0,m−j), t=min(w,l(m)). The total loss below rank m summed over the roots is ≤m, by any order-m minor nonzero at u₀. A loss of h forces multiplicity at least h by constant row operations at the root. The effective loss in the exponent of a is at most t per value. By the chord bound for a⁻ˣ on [0,t], these roots cost in total at most

    bʲ aʷ (2m + m(a⁻ᵗ−1)/t),

with zero last term at t=0. This deals with the possible constant slice even when the selected pair coordinates cannot all be independent.

Cap the sum at one and round up at scale 10⁴⁰. For n hits let hₙ be its expectation, computed by [differences5.counts](differences5.py). The four counts track single and multiple hits in the two weight classes. The zero frequency of the entire polynomial uses only the independent expectation, by nonnegativity of the square. For Z=Σ w f/28000 this proves

    E_μ[1_{u∉E} P(Z)²] ≤ E_ind P(Z)²
      + Σₙ |[zⁿ]P²| (896 A/28000)ⁿ (2⁻¹⁹⁰+hₙ/Q).

Use the independent histogram and Taylor check of listgrid. The degree of the middle square here is 24, with the same starting point 1,780,000. The upper square has degree 34 from 1,900,000.

## Ranks on E and on the last face

For the positive tail on E group the 64 pairs into four homogeneous blocks of 16, also halved into eight blocks of eight. Use the first rank tests on every subset in each block and the second test on every single pair. Multiply the sum of their failure bounds by e/Q. On success, choosing an order-i minor for each subset of size i, all subsets in the four large blocks have rank at least their sizes outside at most 4·16·2¹⁶ values. For the eight smaller blocks the exceptional count is ≤8·8·2⁸. Outside at most 128 values every individual pair has rank two.

For a block of h=16 or 8 pairs passing all its subset tests at this u, at least 7h physical words can be partitioned into two equal sets of independent prime forms on the K-span of the column differences. Indeed take any subset of sites and order the pairs by decreasing numbers lᵢ of sites in the subset. The K-rank increments rᵢ have prefix sums at least the prefix lengths. In passing from the earlier span to the current one, the added prime rank for the selected forms is at least lᵢ for rᵢ=2, at least floor(lᵢ/2) for rᵢ=1, and nonnegative otherwise. In the middle case restrict to the directions in the span of differences projecting to zero on all preceding pairs. Their projection on this pair is a K-line. At most one site vanishes there and the [independent set calculation](finish5.md#earlier-grid-and-paired-geometry) of mat5 applies to the rest. Hence twice the prime rank is at least Σ rᵢ lᵢ−h ≥ Σ lᵢ−h by summation by parts.

To see the partition, offer each site its two copies in the direct sum of two form spaces and a choice of any of h common dummy basis vectors in a third summand. The candidates for every nonempty subset have rank at least its size. The independent representative induction in finish5 now applies. Drop dummies and any surplus. If one set is larger, move a vector outside the smaller span until equal.

Every nontrivial character on one independent set has mean bounded by 8/Q over the remaining axes by the derivative argument of finish5. Pay the other eighth of the weight at 5124 per word. Apply Jensen with weights proportional to the retained groups' total weights. For n=7h/2 homogeneous independent forms, use Z the average of f and P fitted from n independent histogram words. With c the first nonnegative integer having all Taylor coefficients of P positive there, the function equal to zero through c and P(z)²−P(c)² above it is convex, increasing and bounded by P². For threshold x take

    z = (x−112·5124)/784 − ν − 4.

If z>c divide the independent square bound with .07 Taylor allowance plus Σᵢ |[zⁱ]P²| Aⁱ 8/Q by P(z)²−P(c)². Otherwise take one. Use the least of the checked bounds for n=56 at e values and n=28 at 4·16·2¹⁶ values. At the 8·8·2⁸ values with all pairs still full use the ordinary n=8 bound of [rare5](rare5.py) on complete pairs. Each count is divided by Q.

On the ρ₆=0 fallback use the eight blocks of eight on j<32 with B(i,29). Pay failure at 1/Q. The ranks need hold only at u₀ now, because u itself is among the unrestricted axes in the derivative argument. Use the same n=28 bound.

## When a whole pair might be constant

At u=1 the high-only argument of [finish5](finish5.md) gives the four-word bound including any constants. For any other u write R=u/(1−u). If a fixed pair has rank zero then its raw lanes Lⱼ+R Hⱼ are constant over all j. For each draw it suffices to consider at most 127⁸ **specified** ratios. In a lane with a high-digit change the ratio is given by a quotient of two vectors of four digit differences in [−63,63]. The basis is the same in either lane. If there is no change use R=0.

Choose the same two mask rows as for the fixed character in this pair's row. In each choose the largest support class modulo four, breaking ties deterministically. Conditional on class sizes and the signed mask elsewhere, the class of size k≥8 is uniform on binom(32,k)2ᵏ choices. Require a change to have some residue t modulo 64 with

    1 ≤ |Δc[t]|+|Δc[t+64]| ≤ 3.

The only forbidden alternatives flip signs on complete double positions, at most 2^floor(k/2) possibilities including no change. Let δ be the larger forbidden probability bound of the two rows. Its expectation is at most twice the quantity called excess in [differences5.lostpair](differences5.py). This sums over the largest size and the four choices of class, requiring each remaining size to be at most k.

Given the frozen record, let x be the fraction of mask pairs with both passage and some rank-zero ratio. With independent alternatives in each row take the three draws (a,b),(a′,b),(a,b′). The chance all three qualify and both changes are allowed is at least (x−2δ)₊³/27. Indeed in the bipartite graph of qualifying pairs discard all vertices of degree fraction below δ+(x−2δ)/3 when x>2δ. At least (x−2δ)/3 of all edges relative to the full rectangle survive. From each such edge each alternative has fraction at least (x−2δ)/3 available in the original graph. Average by Jensen.

Conversely fix the three masks and three candidate ratios Rᵢ. Choose a nonzero vector g ∈ K³ with Σgᵢ=ΣgᵢRᵢ=0. At least one alternative coefficient is nonzero, say g₁. Write Δ for differences from the base draw. Across all j the following vector in the two raw lanes must be constant,

    Σ_{i=1,2} gᵢ (ΔZᵢ + (Rᵢ−64)ΔHᵢ).

This uses exact integer Z=L+64H on passage and cancels the base low and high digits. Each ΔZᵢ depends only on the respective changed donor. At a fixed ΔZ the difference ΔH has at most two choices per site since |ΔL|≤63.

Keep 54 columns where the first changed donor is low. Fix the other donor's relevant digits. At the first chosen column, once the two ΔZ are known, there are at most 4⁸ possible constant vectors. At each further column use the changed residue t above. The physical inputs with indices 4k′+l−t modulo 64 and their mates 64 apart, l=0,…,3, affect the eight raw sites at pair index k′ through four invertible two-by-two blocks. The determinant up to sign is Δc[t]²+Δc[t+64]². No other changed taps intervene between these inputs and sites since changes have one residue modulo four.

Hold the other physical inputs fixed. Each varied input has span ≤62. Each affected ΔZ₁ thus has span ≤186, so the corresponding ΔH₁ has at most five choices since 186+126<5·64. With the two ΔH vectors fixed the displayed equation determines ΔZ₁ uniquely by g₁≠0. There are at most 10⁸ possible assignments of the eight physical inputs. The average maximum atom for the varied inputs is at most (63/1024)⁸. A lone packed coordinate of a sum/difference pair, conditional on its mate, has mean inverse fiber length at most 63/32². For both together or a singleton use 1/32 per coordinate. The raw low digits are independent across these packing blocks and columns. Only necessary equations in these low cells are used, so the other top digits and any binary entries impose no conditioning. The other changed donor uses disjoint groups from these lows at the retained positions.

Thus the three-draw probability is at most

    W = 127²⁴ · 4⁸ · (10·63/1024)^(8·53).

The cost for a specified pair is D₂(4 excess + 3 W^(1/3)). On the successful individual test at u₀ there is at most one finite ratio of rank zero per pair, since every entry of the difference matrix is affine. Multiply by 64/Q and pay this entire case at probability one on the indicated slices.

## The remaining at most 128 values

Write Tₙ(x) for the ordinary centered even-moment bound on n words at average x/896 from rare5, taking one below the base β=1711.5. For a remaining value let λ be the fraction of physical weight in rank-one pairs. We have Σᵤ λ≤2 by the individual order-two minors.

* If λ≤1/16, pay the deficient fraction at 5124 and use T₈((16x−896·5124)/15) on the rest. Charge at most 128 such values.
* Otherwise use two groups of four per pair. Full pairs split freely. A rank-one pair has at most one constant word, and its nonconstant words split by mat5 into independent groups of capacity four. Insert a base term β if needed and pay at most λ·112(5124−β) separately. Use Jensen and T₄ including the centered padding as in finish5. On an interval (a,b] for λ the bound is at most λ T₄(x−112b(5124−β))/a. Use successive endpoints 1,4,8,12,14,15,16 divided by 16. Take twice the largest quotient, by the sum bound on λ.

Divide the total by Q, adding T₄(x)/Q for u=1.

## Reproduction

Run from the original directory with an unused output path. The section regenerates the histogram of all p words.

    python3 -I -B replay.py /tmp/akita-terminal --section last_bits

[totals5.py](totals5.py) integrates the tail prices as in latefree, with mesh 2000. The rank failures use the deterministic ceiling one for later success. The following figures round up in units of 40.96 exp(−96).

| Contribution | Upper bound |
|---|---:|
| Small U and common exception | .154834 |
| Failed rank tests on E or fallback, and rank zero | .088149 |
| Principal term off E | 1.279138 |
| Removed values with groups of 56 | .054013 |
| Groups of 28 | .000623 |
| Full pairs | .071815 |
| Remaining values and u=1 | .736028 |
| Fallback after rank tests | .000001 |

The replay proves the stated inequality by rational comparisons. The analytic estimates, including the Weil bound used through projective, are outside the Lean audit.
