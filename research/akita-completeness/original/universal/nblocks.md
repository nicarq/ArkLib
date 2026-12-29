# Grouping Z₁ by the row of its high plane

Use the actual weak-lift experiment of nprior.md and the additional marginal wholelow.md. Either donor assignment and any fixed returned root proposal are allowed. The following restriction can replace the nprior restriction. Run nblocks.py, nblockcert.py and nblockjoint.py after the nprior and nquart checks. The same omitted-mass budgets apply. In particular retain by profile and assignment before recording moments, and charge failures on bounded events before inserting exponential weights.

These are upper bounds for log₂ E[1_retained 2^(sZ)] with base comparisons through L1 as in nweighted.md. Include stopping at L2 separately.

    profile 1 (4,1.5,.75)
      s     100   150   200   250   300   325   340   350   360   370   380   390   400   410   420
    bits   1.38  2.04  2.75  3.51  4.34  4.80  5.09  5.29  5.49  5.71  5.94  6.19  6.68  8.52 12.10
      s     430   440   450   460   470   480   500
    bits  16.08 20.10 24.12 28.15 32.17 36.20 44.26

    profile 0 (1,1,1)
      s     200   300   400   500   550   575   600   630   650   675   700   725   750   775   800
    bits   1.77  2.67  3.65  4.74  5.35  5.68  6.03  6.56  8.19 13.81 20.10 26.41 32.72 39.03 45.34

## Additional marginal tests

Use the same prior bins, p=(i+4) log 2. Keep nprior's tests and intersect them with five tests at cost exp(−p) each. Its union used at most eight such units. The larger total still fits 2⁻ⁱ.

First control the regular low spectrum from wholelow using the direct independent-cell spec price and tail exponent p+6 log 2+.001, the .001 covering the additional density. Second, control the affected low spectrum on its own marginal by the low-cell comparison of nshift. Take Hölder weights proportional to the cell weights, so one common single-cell tilt prices the weighted mean. At the same exponent this gives the bound lowbad on twice its maximum frequency sum. This requires no joint low law on affected cells.

The other three tests repeat nprior's high-plane calculation, separately for the columns c with

    floor((48c+32)/1024) ≡ g mod 3,     g=0,1,2.

All sixteen high cells of a given column belong to a single group. The argument is identical after restricting wc, the trace and total high-cell weight to each such set. Use H for the largest of the three resulting bounds on weighted physical energy. The three extra operator and trace prerequisites cost at most 3·129 exp(−122).

For the regular lower-plane trace use the independent low price logd at exponent 115.001 by wholelow. Separately, before conditioning on any good indicator, take the conditional exposure of center.md as in rawcaps.md for the middle digits. The sum of the two scalar second moments there is at most 50.191. The low square has expectation at least 21.499 by the same Fourier bound, since its nonconstant harmonics are nonzero multiples of 16, each characteristic ≤10⁻⁹ in that exposure, and each coefficient at most 64. Thus the middle square has mean at most 28.692 and range at most 64. Use read count 31 and the exact middle weights at exponent 115. Replacing the old joint energy ceiling by the lesser of it and the sum of these two ceilings proves the gain in T. Neither marginal must preserve the other test. The wholelow mask exception and two further exp(−115) terms plus the high prerequisites fit the omitted mass of nprior.

## Three row groups

Let A,B,T,V denote the four prior ceilings, adjusting A and T as above. In nblocks, az bounds the regular low and middle contribution to A. The adjusted A covers rawcap+az up to two units due to the upward reconstruction of az, compensated below. Let fo be the earlier exceptional part outside Z₁. In the new tests mixed bounds the affected low and middle operator charge, using either the old mixed bound or the new low one plus the deterministic middle bound. Separately, spect bounds twice their summed squared evaluations at each frequency. For spect use the earlier spectral result only when its ceiling is strictly below the old deterministic bound, and otherwise use lowbad and the per-frequency bound 818745 on each middle cell from suffixcap.md. Thus ordinary=az+spect bounds twice the frequency sums on all low and middle cells in rows 0 through 11.

At output k in [0,1024), group the twelve mask rows by r mod 3 and group the outputs by (2−floor(k/16)) mod 3. The plane at global physical cell 1024r+k has index floor(k/16)+64r mod 3. Consequently the high cells are exactly the diagonal blocks. All lower cells are off the diagonal. Put R=ordinary.

For one quartet take unit input and output vectors in the signed frequency basis, applying the output weight square root to the second and dividing it by √2. Write u_f,v_f for the resulting vectors with total squared norms ≤1 each, and u_fi,v_fi for their restrictions to group i. Define

    a_f = ‖u_f‖ ‖v_f‖,     b_f = Σ_i ‖u_fi‖ ‖v_fi‖,     x = Σ_f b_f.

Then 0≤x≤Σ_f a_f≤1. By the Frobenius estimate on off-diagonal blocks at each frequency, including the factor √2 back, the absolute contribution of all lower cells is at most

    √R Σ_f √(a_f²−Σ_i ‖u_fi‖² ‖v_fi‖²)
    ≤ √R Σ_f √(a_f²−b_f²/3)
    ≤ √R √(1−x²/3).

The last step uses the concavity of √(1−t²/3) with weights a_f and a zero filler. Each high diagonal block has squared operator norm ≤112 H by the quartet calculation. It also has pre-weight squared norm at each frequency ≤64 H by Parseval and conjugacy. Hence the high contribution is bounded by min(√(112 H), x√(128 H)). The two bounds are valid simultaneously. For 128 H≥R, adding the lower estimate gives its maximum at x=√(7/8) by differentiation on either side. The resulting squared operator bound is

    (√(112 H) + √(17R/24))².

Otherwise keep nprior's estimate with the new mixed ceiling. No cross-block independence is used. All remaining input masks are disjoint from these twelve and add positive summands on the output side. This justifies the new B, allowing four units of slack for rounding. In the code oldlow re-evaluates the old regular low test and gain re-evaluates the old trace term. For each subtraction the downward rounding and two further units dominate the Decimal error. Indeed the only order change in oldlow is when applying the 16 multiplier to the tilt, whose relative rounding error is below 10⁻²⁸. All denominators in lower remain above .009 and the resulting absolute error in these ceilings is below 10⁻⁵. The caps on the trace excess above A continue to hold from nswap's proportional splitting, since the test for az uses ordinary cells only. V need not decrease.

## Mask comparison and integration

The script nblockcert follows ncert. It may separately take a colex ratio δ on all twelve Z₁ rows with prefactor K¹² by ncurve.md. For the operator charge only the part of B above ceil(fo) is multiplied by this ratio. This is valid since the Z₁ contribution occurs in separate mask rows, its regular A contribution is still paid in full, and the positive comparison after the directional estimate scales all twelve together. The trace and excess charges can likewise retain all earlier terms for these rows. When a slope is admissible for the original unit ratio as well, take the lesser with that unrestricted moment, without changing the retained threshold. All calculations for a given profile use the same restriction.

## Joint prices

Use the same retained measure and local choices as nquartjoint with nblocks and nblockcert replacing the nprior bounds. Here the synchronized prior index rounds q+8 up to even, with −4≤q≤154. The earlier likelihood maximum has mean at most 1.10(1.04+81·1.01/256)<1.50 at each fixed endpoint. Indeed the prior likelihood terms at the same even index are bounded by the larger of their two deterministic multipliers and the unrestricted prior test fails with probability at most 2^(−index). The existing overflow bound using two bits of slack therefore also applies. The separate choice of ratio for each local bound uses just the original nswap scaling on the endpoint and possible mixed row in its global determinant. The ratio on all twelve rows is only for the global retained moment used in the overflow. Run nverify.py for supplementary checks on the geometry and scalar bounds.

The table bounds log₂ E[1_retained 2^(sZ) 1_{N>n}] above as in nquart. Retain the global measure for the entire table of a given profile and assignment and drop the usual additional <2⁻¹⁵⁸ for local tests on bounded events.

    profile    s      n      fixed    all 512    first 80 j
        1    100   12000     −24.81     −18.71     −21.80
        1    100   15000     −43.19     −37.58     −40.86
        1    100   16000     −49.69     −44.13     −47.39
        1    100   20000     −75.58     −70.19     −73.50
        0    200   12000     −22.37     −16.20     −19.24
        0    200   15000     −39.62     −33.93     −37.12
        0    200   16000     −45.71     −40.06     −43.23
        0    200   20000     −69.55     −63.98     −67.14
        1    150   12000     −19.65     −13.40     −16.40
        1    150   15000     −35.56     −29.77     −32.90
        1    150   16000     −41.17     −35.40     −38.52
        1    150   20000     −62.88     −57.23     −60.33
