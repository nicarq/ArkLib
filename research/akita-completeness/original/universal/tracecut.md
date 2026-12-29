# The constant response term with 48 missing translations

This supplies the constant term of [freepair](freepair.md) using [pin4](pin4.md) and no lift beyond T onto on [640,2560). In the paired trace of [linearphase](linearphase.md) at zero linear tilt use the same two outer image weights 0 and .12. The upper bound on the paired log is **8.70**. This also applies with the V multiplier in the response integral at the rates of [noM](../terminal/noM.md), charging the corresponding uniform-grid price of [tilt9](tilt9.md) separately. Use [tracecut.py](tracecut.py) with the checks of linearphase, [sharpfull](sharpfull.md) and [generaltrace](generaltrace.md). In particular the paired trace uses [affinepair](affinepair.md) for the seven image lists and the same opening and other early exclusions as in those proofs.

Here the actual positive integral follows the signed expansion in freepair, on the common prior of pin4. In the untilted case one may simply omit the expansion. Never retain a rank test on the late B₁ products in a signed integral. For the constant term restore the energy and per-frequency caps of [seedprice](seedprice.md#the-constant-term-and-the-energy-cutoffs) on all **45** Y products together, with the same thresholds 687165 and 128·22500 per product in the aggregate. The common marginal under the earlier tests suffices. The new exponents use 45 in place of 44 as checked by [freepair.py](freepair.py). These restrictions cost below 2⁻²⁵⁰⁰ before the deterministic weight bound. Preserve the preceding caps on F. The D part of X₂, rows 16…29, omits the first four whole T₁ products. Using the sums over the remaining 106 and the actual suffix allowance of [suffixcap](suffixcap.md), with no need for a separate bound on product 109, gives

    E_D≤76800000,      ‖A_D A_Dᵀ‖≤1000000000.

For the first 61 of those 106 products use [highraw](highraw.md) on the original paths with full marginals for nonzero fixed rows. Including cells not used by D in a partly used product only increases the sums of squares in those two arguments.

## Splitting the actual measure

Write C for rows 0 through 15, c,d for the prospective L2 masks in C,D respectively, and s=.096·54.25/10⁶. For each trace branch use the following parameters.

| image weight | a | w | h | z | r |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | .52 | .48 | .08 | .24 |
| .12 | .88 | .40 | .48 | .06 | .16 |

Take the L2 opening and image steps as in linearphase. In the response integral take the prior before Y of pin4, additionally holding the first 16 big slots. All C data, Y₉ and V are fixed. At fixed c apply Hölder **before substituting any suffix** over d and the remaining actual setup. Split with weights h/a, z/a and (w−z)/a respectively.

* For the high digit use the D restrictions and the Schur calculation of linearphase. The bound after integrating d is uniform for all remaining setup since A_C c is fixed. Only this factor needs the D restrictions.
* For the two lower digits at the 48 columns below use only the marginal of Y. This step permits arbitrary other setup-dependent translations.
* For the two lower digits at the remaining 976 columns use the partial donor retaining A₁[128:1920] and the two reduced late B₁ products. Here the translations other than the designated Y letters are held.

A column means k∈[0,1024). The 48 are [384,416) and the k∈[224,352) with residue 0 or 15 modulo 16. By [cut12](cut12.md) these are precisely the possible hits of the omitted upper cells, all in the first half. Include the late reduction rank indicator for the third factor before Hölder, with joint failure below 2⁻³⁴⁰⁰⁰ by pin4. Drop it in the other factors and after that substitution. Its failure and the aggregate caps together cost below 2⁻¹⁵⁰⁰ even after the deterministic weight 2⁸⁸⁷. The V exponential, centered when appropriate, is part of the earlier measure, unchanged in every factor. The Y digit density and prospective L2 factor are covered by .013 nats as in linearphase. The density is used in separate factors with powers summing to at most one. The L1 prospective factor can be paid as in linearphase. Even another 1.000000002 fits the slack in .013.

For the 48-column factor use [cohort](cohort.md) with n=48 on the centered two lower digits. All five chosen mask rows 24…28 supply joint independent Y grids on the marginal. Indeed at fixed earlier readings, for each frequency of the exponential expansion take the independent d-mask characteristics first, discarding the absolute values for all rows outside these five, as well as the fixed c phases. No conditioning on the other X₂ cells occurs here. The remaining bound depends only on the specified Y cells. The square-root replica estimate with R=.83 and inner split 1/8 costs, after the outer power,

    z·(revised(sR/z,2,48,1/8)+revised(s/(Rz),3,48,1/8))/2000

nats. This is uniform at each prior and c.

For the 976-column factor apply the five-row calculation of linearphase with w replaced by w−z and p=.08. The grid is extended on all Y so it includes the extra letters in rows 23 and 29 as well. At fixed masks and non-donor data integrate the five rows. Keep the four first-harmonic phases. Write b for the deterministic part after multiplication by w−z, and V′ for the sum of the remaining signed terms at that scale. The formula for b is low() in the checker, using 976 columns. In the separation step of linearphase use r≤w−z on V′. Thus the additional charge is r log E exp(V′/r), with the non-donor Y cells and d masks now inside that expectation. The remaining high price has v=a−r as before, since the 48-column bound was uniform. This is exactly the concavity and outer Hölder step of linearphase with (w−z)/a in place of w/a for the phase factor before reducing it to r/a. The high estimate uses generaltrace.high with operator bound 10⁹. Its coefficient on E_D is at least s·58.8/115000 since the chosen b in that calculation is at most 115000 and the positive resolvent function is at least one. This justifies the subtraction in main().

## Averaging the first harmonic

Let nᵢ be the number of donor taps meeting singleton packing sites at logical output i. With five donors there are 155 taps. For the four frequencies in question the modulus bound is G^(310−nᵢ), G=.993612. In linearphase the chord factor common to all four frequencies was (3G³¹⁰+G¹⁵⁵)/4. Divide the corresponding upper bound for the 1024-column coefficient by this factor and call the result K. Rounding upwards before dividing is valid since only these four frequencies contribute and each has this same power. Accordingly by Jensen across sites with weights wᵢ/224, then over those four frequencies with weights proportional to their coefficient bounds, it suffices to price

    exp(K G^(310−nᵢ) Σₖ cos(θ+2πν Tₖᵢ/256)/(1024r)).

Here k runs over the 976 columns and T uses non-donor rows. The phase θ may depend on the five masks. A missing part of a coefficient bound is filled by a zero term. The envelope below is at least one and uniform in θ. All of this is at zero linear tilt.

For each k take the rows j<12 on which 64j+floor(k/16) is divisible by three and c′=(64j+floor(k/16))/3 lies outside [129,141), {151,152} and [184,195) except that 191 is allowed. These are low Z₁ letters avoiding both root quotients in question. When the row set is (0,3,6) discard 6. Group by the resulting row set. The table classes in the checker gives for each group its row count n, size N, number m of extra Y positions and a Hölder weight f in thousandths. The extra positions are k<192 or k≥576, as in linearphase. Apply Hölder across groups at those weights. Conditional on the five masks the frequency expansion and non-donor sign argument of [phasegrid](../terminal/phasegrid.md) and linearphase gives the same unlogged phaseprice bound for a group with

    t=K G^(310−nᵢ)/(1024 r f),      N−m ordinary and m extra positions.

Indeed each extra Y letter in row 23 or 29 is independent of all needed offsets on this partial comparison. One first expands the tangent factors and integrates those letters. Other contributions of those rows have unit phase, and the n other rows use only clean low Z₁ positions. The root marginal needed for [lowgrid](../terminal/lowgrid.md) retains V. Use the high correction of pin4 to substitute B₀ at fixed first 256 slots, Y₉,V and earlier readings, drop the restrictions, and use T independent of the first 640 slots. D₀ can be forgotten since none of the selected Z₁ positions uses it. The same is true of A₀. This gives the low-grid density with .07 nats as in linearphase. The omitted cells play no part in any phase in the group.

Average the unlogged bound over the five masks **before** taking the group log. As a function of t the exact envelope is a power series with nonnegative coefficients, including the exponential remainder after degree three. For each power j its nᵢ dependence is proportional to G^(−j nᵢ). The inclusion bound .246 in [shape](../l3/shape.md) therefore allows replacing nᵢ by a binomial count on 160 trials of probability .246. Indeed each of the five independent masks has 32 possible incident singleton sites, and expanding the product with coefficients G^(−j)−1 is nonnegative. This justifies phase() even for colex supports. Only after this comparison do we round t and all moment factors upwards in envelope(). Its product is precisely the sum of the two convolutions in phaseprice with the same weights mass(). The common density .07 remains multiplied by r.

Finally the C-bin comparison with the V tilt still uses the original prefix average in tilt9. In the Z₁ low and middle energy calculation retain absolute characteristics of only native digit slots, with T independent of the first 640 slots. The Z₁ high comparison and O₁ price are uniform on the earlier restrictions. The five raw energy caps and marginal restrictions used for C can be charged on the original law. Thus the high and phase factors each multiply their earlier upper estimate by at most the unrestricted prior mean of the V weight, with the internal Hölder powers adding to one. In particular no pointwise V ceiling is used to calculate bin masses.

With the old center, image and opening prices, the two branch logs without the separate V allowance are below 7.857 and 9.386. Their mean is below 8.70. These conclusions concern the trace at zero linear tilt only.
