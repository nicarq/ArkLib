# Mixing earlier and late raw images across six bands

On the original fresh experiment of [keptsix](keptsix.md), fix the request, ordinary query, passing root proposal and fresh L1 point. Designate one r in 23,…,28. In each exterior band b=4,…,9, independently of the choices on other bands, request either no raw image or one T₂ image from a row in

    16,17,18,19,20,21,22,r.

Choose F as up to two earlier T₁ readings at indices below 65. Keep H, the two opening products from rows 12,13 on each exterior band. These choices are made before setup. There is a common submeasure with loss below **2⁻¹⁴⁷** on which every list separately has an upper comparison by the original joint marginal of F,H times independent uniform field vectors for its requested nonstructural images. Structural zeros remain zero. H can also be any one fixed collection of at most 256 scalar linear observations per band supported there.

This removes the requirement to price early and late exterior bands separately when there is at most one raw row per band and only one late row across bands. It needs no native rank, activity or position test. It leaves the L2 residual tail open. It permits neither two raw images in a band nor arbitrary late rows on different bands. It makes no joint assertion with the first four bands. Use [mixedsix.py](mixedsix.py) after [keptsix.py](keptsix.py).

## A common restriction before the band choices

Discard structural zeros from the list. For the moment fix r. Write T for its original touched native readings. For any subset of the seven earlier rows use Z for their full supplying T₁ readings, before restricting the endpoints to visible halves. By [grouped](grouped.md) these are fixed linear forms on P. Use Y and R as in keptsix for the nine readings of r. The big-slot matrix of Z is fixed even though its values are random.

In the rank scan of keptsix include Z with F in the fixed P observations, defining Wₛ, Sₛ and aₛ with these extra constraints. Use all six exterior bands for B. Remove all the scan prediction failures for this r simultaneously over F and the 2⁷ choices for Z. Remove the active zero slot exceptions too. Call the remaining event Gᵣ. Crucially this event depends **only on T**. Neither the rank proof nor the exclusion depends on which bands are assigned to a row. We will eventually take the intersection over r, but use only Gᵣ in proving an individual list comparison.

## Terms containing a late row

Take any nonempty sublist J containing an image of r. In this argument Z uses just the earlier rows actually present in J. For i in J let Pᵢ denote replacement of the i-th image by an independent uniform. On the measure restricted to Gᵣ, the joint law of these coordinates and F,H has a small signed part after applying

    ∏_{i∈J} (1−Pᵢ).

First suppose Y through T,F,Z,B has an axis on either big sign. Keeping these observations and the peers as in keptsix, the comparison of [axis](axis.md) makes all the late coordinates in J uniform and independent at variation cost below 2⁻⁵⁰⁰ per possible axis, averaged on the original setup. The early products are determined by Z,B. The signed part vanishes on the ideal comparison.

On the other leaves use x,y for the two big sign ranks of the **joint** readings (Y,Z) through T, and set τ=x+y. Given T, condition on F,Y,Z. The loss D on B obeys

    D ≤ 4 + τ + max(0,min(9,x)−1) + max(0,min(9,y)−1).

Indeed T,F,Y,Z cost at most Q+4+τ. The off-B rank is at least rank S, and the scan bound on Q−rank S uses only the increments aₛ of Y through T,F,Z,B. These are at most nine and at most the corresponding rank x or y.

We must rule out a relation with a nonzero small dual functional on **every** image in J, once H is also imposed. For τ>0 select source rows successively as long as a row increases either full sign rank over the preceding rows through T. Include one representative band in J for each selected row. Stop when the selected rows span both signs of all (Y,Z) through T. Make the selection deterministic at T. Write n for their number and h=max(n,x,y).

A specified tuple of the selected packed rows has conditional probability at most q^(−1024h) given T alone. For the n bound, each new row supplies at least one free big sign through the full preceding readings. Variation on a pure sign projects injectively even to one visible half, so it adds at least 1024 scalar ranks to the visible readings. For the x and y bounds use pure sign changes on that entire sign of the selected readings. Their projections preserve all their rank by the same injectivity. Inverting the packing and recomposing the visible digits gives the required atom bound. This step does not require independence across rows.

## Counting a relation using only the representatives

Restrict the pullback of a putative full-support relation to the n representative bands. The band supports are disjoint. On each such band, only the corresponding selected row occurs. The row of coefficients lies in the restriction of the annihilator on B, enlarged by the H measurements there. Before H this is a big submodule of scalar dimension at most 1024D. It is known at T alone, since the matrices of Y,Z are then known. There are at most q^(128n) tuples of selected nonzero functionals. No choices on other bands are needed.

For each tuple the number of possible arrays is at most

    2^(4096D + 8·256n).

Indeed split the representative bands by whether the small functional is pure or uses both signs. Write K for the scalar dimension of the projection of the big submodule to the pure bands before H. The pure restriction leaves at most K/2 dimensions by the big-position count of [keptsix](keptsix.md). This works with different prescribed signs since each big position belongs entirely to one band.
Let H cost m≤256n scalar dimensions in all, and let s≤m be the increase in the dimension of the projection to the pure bands before enforcing purity. There are at most K/2+s pure pivots, each costing eight bits after inversion to pairs of digits. For fixed pure coordinates, rank-nullity leaves at most 1024D+m−K−s dimensions. This allows an H row to cancel the pure projection of a row with components on other bands. Inverting both signs on the remaining bands costs four bits per pivot. The total is at most 4096D+4m+4s, proving the claim. These are the same packing counts as [heldbands](heldbands.md).

Since D≤4h+2, the word entropy beats the total count by at least 2047 bits. For τ=0 use just one source row. The annihilator before H is then fixed by the rows of T,F and D≤4. If an early row is present, it has the prior atom q⁻¹⁰²⁴ by a nonzero fixed multiplier. Otherwise use the marginal comparison and the packet 802 case of keptsix with their stated charges. The extra rank cost in this case is smaller than the 2047-bit price. The bound here is on failure of the test with Gᵣ retained, with unnecessary indicators dropped only for pricing.

With no full-support relation on the directions through T,F,Y,Z,H, some single coordinate is free. Indeed the annihilator on the output space is a union of at most six coordinate restrictions and must lie in one of them, since six is less than q. The output is uniform on its affine leaf and contains the full independent uniform of that coordinate. The signed part vanishes there. Thus its ℓ¹ norm averaged over all branches for J is at most

    2^|J| (18 · 2 · 2⁻⁵⁰⁰ + 2 · 2⁻²⁰⁴⁷ + 2⁻³²⁰).

Here each factor 1−Pᵢ costs at most two, and variation costs twice its value on the ℓ¹ scale. The two rank charges cover τ>0 and the prior estimate used at τ=0 separately.

## Returning to one common comparison

Expand the identity on the requested coordinates as a product of Pᵢ+(1−Pᵢ). The sum of terms involving a signed factor on a late coordinate costs at most 3⁶ times the preceding parenthesis. Indeed each such term uses the marginal for its own J, with independent uniforms in the complementary positions. The other terms together just replace all the late coordinates. By positivity this last measure is bounded by the same replacement on the **unrestricted** early law. We need no uniformity of that law conditional on Gᵣ.

For this last comparison first fix P. A nonstructural early source is determined by P and has atom at most q⁻¹⁰²⁴ before observing P. Its product on a high band is onto through H except at cost at most 2^(4096+8·256−32767) by the same one-band count with D=0. The bands are independent at fixed P. This preserves the joint law of H,F, allowing dependent components in H.

Finally restrict to the intersection of the Gᵣ. Its lost mass is charged just once, by 6·2146·2⁷ sign-paired scans and the short-slot exceptions. For each requested list the restricted measure is smaller than the one used in its individual comparison. Trim its remaining positive excess on output fibers as in keptsix, taking the minimum of the retained densities. The sum of these latter costs over at most 6·2146·9⁶ lists is below 2⁻²⁷⁷. Together the losses fit 2⁻¹⁴⁷. Later success indicators can be dropped on nonnegative tests as before. The checker verifies these costs and the rank arithmetic. The linear algebra and the signed measure argument are written proofs.
