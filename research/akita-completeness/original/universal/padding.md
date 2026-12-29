# L3 with structural zeros and any rank of the first 65 rows

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Fix any original input and query. Consider the event of the two root tests and both tests of [arbitrary.md](arbitrary.md), with the pre-mask condition of [gram5.md](gram5.md) on every pair. On this event the joint probability of reaching L3 with score below 1/40, plus the joint exhaustion cost on its remaining part, is below **2⁻¹³⁹**. This includes the loss from failed projections after those tests. It gives no probability bound for the complement. In particular the test that the fixed 65 positions span the image of F is still needed, even when that image is small.

Use the seven groups of [together.md](together.md) and an eighth empty group. Each column uses n=4 real or zero image planes at columns 80 through 239 and n=5 elsewhere. Only rows 12,13,16,…,22 can be structural zeros here. At most two of the planes in each column can be missing. Put m equal to the number remaining. All missing positions are known before varying T₂. Preserve the actual X₂, L2 response and L2 opening. The exact projection in each group gives independent uniform field words within that group on the successful earlier leaves.

## Column prices

Let D be the universal [Fourier price](../l3/review.md) and C the [conditional price](../l3/spectrum.md). Evaluate both with the energy rounded up to a multiple of 50. With m≥4 use C, with the original high-frequency exception. The second-moment argument uses only four real planes, with the other factors bounded as in that proof. With m<4 use D. All energies here use the actual passed L2 response and the original bits.

Use the [energy cutoffs](../l3/tiles.md) tᵢ. First require the m images to have energy at most tₘ in each column. For the 40 openings of donor rows 24 through 28 require in addition that their column's m images and the opening together cost at most tₘ₊₁. These columns all have n=4. The exceptions have the same prices as for the full grid. For the latter use the [protected face](../terminal/early.md) with just m images on the independent side. The first cutoff ensures that when m<4 the entire energy v, including the six response planes, an opening and a binary cell, satisfies

    v ≤ t₃+7·14336+224 = 125671.

For each missing plane add a separate variable Y in the analysis, independent of all earlier data and of the other additions. Give Y the energy law of one independent digit plane restricted to energy ≤6200 and normalized. Write ρ for the reciprocal of this restriction probability. For every integer v in the displayed range,

    D(v) ≤ E C(v+Y) + 1/20000.

Indeed [padding.py](padding.py) uses the exact polynomial counts, rounds Y down to a multiple of 50 and compares the two tables for every bin. The greatest gap in this calculation is less than .00004767. Since C is increasing, additional planes can only improve the inequality. For m≥4 monotonicity alone suffices. The increments tᵢ₊₁−tᵢ for 1≤i≤4 all exceed 6200. Both cutoffs therefore imply the original n and n+1 cutoffs on the enlarged columns, respectively. This is only a comparison of prices. An extra digit cannot be used to certify the real Fourier event.

## Integration

Work at a fixed earlier history and variance grade, with tilt a as in gram5.py. On the event that the score is below 1/40 and the real cutoffs and spectral bounds hold, the **expectation over the additions** of the sum of C is at least 512(.975−1/20000). Apply Jensen to the exponential of that sum times a/8 in base two. Keep the enlarged cutoffs on each factor, as they hold for every addition on this event. After this step one can forget the real cutoffs and the score. Apply Hölder to the seven group factors and one constant, with equal powers eight. Group lengths need not agree. Each group now uses its own field comparison and independent additions. Replacing the restricted law by unrestricted planes costs at most ρ for each missing plane before the eighth root, with the enlarged cutoffs retained. The field density on each group is bounded by the density for all 300 products, below 1.001. There are at most 720 additions. The overall extra factor on the main price is at most

    ρ^(720/8) · 2^((9/2)·512/(8·20000)) < 1.05,

since the largest tilt is 9/2. The kernels now have exactly the original numbers of image planes. The response, augmented-opening, shape and grade integrations of gram5.md apply without modification. In particular no comparison of the score itself on an altered witness was made.

Run [arbitrary.py](arbitrary.py), [gram5.py](gram5.py) and [padding.py](padding.py). The last script includes 2⁻¹⁷¹ for the projections, 2⁻¹⁸² for the earlier donor comparison and the original last-atom, cutoff, overlap, endpoint, density, norm, grade and retry charges. Their sum is less than .442 times 2⁻¹³⁹.
