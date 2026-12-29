# Physical response columns with repeated packets

Use the packet conditions of [fmissing.md](fmissing.md) or their alternatives there or in [fperiod.md](fperiod.md). Use the original stock experiment and arbitrary query. On reaching L3 impose these two conditions.

* The early T₂ images in each of the eight groups of [fimages.md](fimages.md) project onto all their words on the actual pre-image affine observation. The tests on X₁ in [fprior.md](fprior.md) suffice after the stated comparison exclusions.
* In physical column b, the opening energy plus H_{171(b−2)} is at most 5800 on [0,240) and 700 otherwise. Use the pair energies L,M,H of [fcharge.md](fcharge.md), with subscripts modulo 512.

The joint probability of satisfying these conditions and exhausting L3 is below **2⁻¹⁴³**. No probability of failing either condition is claimed. All estimates here use the physical scatter from [Stock.foldParts](../StockFold.lean) and [Stock.decompose](../StockSource.lean).

Alternatively drop both conditions, use the measured test of fcharge.md and replace its reference v_b by

    L_{171b} + M_{171(b−1)} + β_b + (5800 if b<240 else 700).

Use tilts 3/2, 2, 5/2, 11/4, 3, 13/4, 7/2, 15/4. Under this alternative, for fixed k∈{0,…,12} in the measured test, the joint exhaustion cost is below 2^(−143+k). Again the complement is unpriced. Add `--scatter` to the CSV command of fcharge.py for this variant.

## Keeping the observation order

Apply the T₂ comparison in fcharge.md, using the measured test in the second version. In the first version use all images in each group. The pointwise upper bound on the actual opening and high plane is applied on the real history before dropping its indicator. Let

    F_b(x) = K_{n_b}(x + β_b + (5800 if b<240 else 700), a)^(1/8).

Up to the same spectral, cutoff, retry and comparison costs, it remains to integrate

    2^(−64a·39/40) ∏_b F_b(L_{171b}+M_{171(b−1)}).

Use the F comparison with omitted chunks as in fmissing.md, after replacing **each** low and middle contribution from a missing side by 14336. These are pointwise upper bounds regardless of the unknown translation. The resulting integrand is well defined on the unrestricted digit grid using the two low digit formulas. Use the passing-draw multipliers of fmissing.md. The mask grades and omission counts determine the choice of tilt before T₂.

The fifteen F phases give 128 independent families indexed here by u modulo 128. Family u supplies both L_{171b} and M_{171b} for b≡u modulo 128. Multiplication by 171 permutes the residues. Each of four roles b in the family may depend on every other role, and within a role L and M can be arbitrarily dependent. Each retained pair has disjoint sides. The same **five** masks on rows 16 through 20 can be used on every side. Indeed the complete interval of rows [16,21) lies in the F stream starting at 15808 with length 60·128. The fifteen phase indices on the two sides of any pair are distinct by [fgrid.md](fgrid.md). A single-side estimate may condition on all additional unneeded donors on that side.

## The two one-dimensional comparisons

At a fixed translation, compare a single low energy against a refinement of the all-even law of [earlier.md](../l3/earlier.md) for increasing convex tests. The packing image contains all even increments modulo 16. It also has parity rank 80, from the 32 singleton and 48 paired blocks of [Stock.pack](../StockSource.lean). Multiplication by one odd-support mask is invertible modulo 16 by reduction modulo two and lifting. Choose 80 pivot parities. Given all parities the low digits are independently uniform within each parity. Replace just the 48 nonpivot squares by independent uniform-even squares using the convex comparison of earlier.md. The pivot digits then have independent uniform law on all sixteen digits. One may take all 32 weight-one coordinates as pivots for this upper bound. Indeed for independent uniform digit U and uniform-even digit E, the checker verifies that 2U²+E² is dominated by 2E²+U² for increasing convex tests by comparing positive parts at every integer threshold. Exchange any weight-two pivot with a weight-one nonpivot this way. Denote the resulting sum with 80 uniform and 48 uniform-even digits by the low comparison law.

For a middle energy use mean at most μ=5980 and variance at most V from the mask grade below. For increasing convex tests with nondecreasing second derivative the comparison law has atoms

    μ − V/(14336−μ), 14336

with upper probability V/(V+(14336−μ)²). To see this first move the variable a fixed fraction towards 14336 to attain mean μ. The variance cannot increase. Apply the quadratic tangent from earlier.md at the first atom, matching at the second. Unlike the two-plane estimate this needs no clipping. In both comparisons add two independent copies to obtain a pair law. On an omitted role replace the missing copy by the constant 14336. This is valid by the individual disjointness of the sides, without any independence across roles.

Here are the changes to [frequency.md](frequency.md) for the middle plane. The centered square d₁²−21.5 has the same nonzero Fourier coefficients as d₀²+d₁²−43 off multiples of sixteen, since the low function has period sixteen. At nonzero multiples of sixteen the middle coefficient vanishes by summing each constant run of length sixteen. Thus all the absolute amplitude bounds and all termwise covariance estimates there still apply. For the diagonal use constant coefficient 378.25 of the squared centered function and the same bounds on the other coefficients. The checker verifies the latter directly after multiplying the centered function by two. In the formulas for m(e), v(e) use constant terms 21.5 and 378.25. The chord now joins e=155 and 310, with weighted proportions 1/4 and 3/4. The bounds on the mean and summed diagonal are 5980 and 179000.

Reject overlap greater than 134 at displacement 64 and greater than 112 at other nonzero displacements. Each price is below 2⁻¹⁵¹ by the same cycle calculation with five masks. The high-frequency exponents in the joint terms are at least 21 and 43 respectively, giving total below 500. Use s,c as in frequency.md with the same formulas for X. At displacement 64 the dot product again vanishes. The diagonal, high-frequency cost and that displacement fit 185000. Thus use the variance estimate

    185000 + Σ wᵢ wⱼ X(s,c)

over the other ordered pairs. For the convex majorant and transfer calculation use s≤310, c≤min(224,(620−s)/2). Mix the resulting pointwise lower estimate for the exponential transfer weight with the constant one in equal proportions. The resulting weight still has expectation at most one for each ordered pair. This last step avoids an unnecessary loss at very small s or c.

## A mixed norm around the cycle

For fixed masks and other retained entries the four coordinates at vertex u supply low vector L_u and middle vector M_u as above. The b role of L_u is added to the b−1 role of M_{u−1}, using the cyclic convention also at b=0. Write G_u(l,m) for the product of its four F_b factors. The vertices are independent but their two vectors need not be independent. Set p=9, q=9/8. For an ordinary edge use

    N_u = [E_{L_u} (E_{M_{u−1}} G_u(L_u,M_{u−1})^q)^8]^(1/9).

To open the cycle choose one edge c with no missing roles on either endpoint of that edge. The checker verifies its existence in each pattern. Split the maximum of its four low coordinates into bins ending at 12000,13000,…,28000,28672. For a bin ending at t replace all four lows by t on this edge and retain the bin event at vertex c. The resulting product expectation is at most

    P(bin)^(1/9) · ‖G_c(t,M_{c−1})‖_{9/8} · ∏_{u≠c} N_u.

Start at vertex c itself, separating its bin indicator in L⁹ and G_{c+1}(L_{c+1},M_c) in L^(9/8). Continue in increasing cyclic order. At each following vertex the incoming function uses just the low vector and its L⁹ norm is precisely the preceding mixed norm. The last vertex gives the displayed factor for the opened edge. For each bin after the first, let s be its lower endpoint. The union bound and increasing convex comparison give

    P(bin) ≤ min(1, 4 E[(L*−s+200)₊]/200),

where L* is the sum of two independent low comparison energies. Sum over the bins. No conditional independence of a middle value from a low value at its own vertex is required.

## Computing the mixed norm

Group the four factors of an edge by their two omission flags. For a subgroup of h roles let G be their product. Hölder inside the middle integral and then outside in the low integral bounds N_u by the product of

    [ E_L (E_M G(L,M)^(9/(2h)))^8 ]^(h/36)

over subgroups. Indeed the weights h/4 sum to one. Replace each F_b^(9/(2h)) by the increasing convex spline majorizing the corresponding K^(9/(16h)) by the construction of earlier.md. The checker takes integer roots with upward rounding to 74 fractional bits directly at this exponent. Its splines have continuous first derivatives and nondecreasing second derivatives between and across knots.

For fixed low vector, apply the product inequality of [repeat.md](repeat.md) to these shifted splines in their middle arguments. The same scalar pair law M* works at every role of the subgroup. To recall the inequality, for factors fᵢ and arguments xᵢ≥0 differentiate the product with arguments min(t,xᵢ) and bound each undifferentiated argument by t. The resulting separate test of xᵢ is the integral from zero to xᵢ of fᵢ′(t) times all other factors at t. Its second derivative is nonnegative and nondecreasing. Comparison followed by the product rule gives the expectation of the product at one common M*. After this replacement expand the eighth power using eight independent M* values. With these fixed, the factors of each low argument form an increasing convex product. The same product inequality, now requiring only increasing convex tests, permits the common low pair law L*. Thus evaluate the displayed expression with scalar L*,M* common to all roles in the subgroup. The opened edge needs just the middle calculation with h=4.

The checker rounds each low contribution upwards in units of 10, then the pair upwards in units of 100. It uses ceil(V/(14336−μ))−1 as the amount subtracted from μ in the smaller middle atom. It computes the inner expectation rounded upwards, raises to power eight, averages and takes an upward ninth root. The fourth power of the full product charge therefore uses integer exponents h on these roots. Maximize over the permitted omitted positions at fixed counts, then choose the best tilt, then apply the convex majorant and the transfer estimate of frequency.md. All comparisons concern nonnegative products off the original selection event.


## Price

Run [periodcolumns.py](periodcolumns.py) with Python assertions enabled. In the ordering of [missing.md](missing.md) the resulting lower bounds in bits are

    148  124  99
    119   95  82
     96   82  72

Use the same A₁ and D₁ omission prices (0,26,57) and (0,33,61), add the comparison costs and exceptions as in fcharge.md, and multiply the nine terms by 2^k for the measured version. The checker verifies both bounds by integer and rational comparisons.

The integral calculation also applies to the eleven-phase arrangement of [repeat.md](repeat.md) with rows 24 through 28 and the omissions of missing.md. In that case use its own comparison hypotheses and exception budget in place of the packet tests. The only family properties used are independence across the 128 residue classes, disjoint donor cells between sides within each pair, five common masks on independent cells on each retained side, and fixed remaining translations apart from the specified omissions. In particular this calculation requires no independence between the two planes of a pair or between the four roles of any family.
