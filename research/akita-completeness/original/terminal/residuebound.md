# Residue energies in the original L3 input

Use the original weak-lift law and exclusions of [countlift.md](countlift.md), with precisely the 126 guaranteed T₂ substitutions of [outerplane.md](outerplane.md) and the actual column weights of [spectrumcap.md](spectrumcap.md). This note prices the bounded events used to eliminate the diagonal hypothesis in [periodicrow.md](periodicrow.md). No extra rank test is needed. Run [residuebound.py](residuebound.py).

## Physical residues

In each row of X₃ let Eᵣ be its sum of squared physical coefficients at positions r modulo four, multiplied by the column weights. These weights are between one and 1.027 since at most two extra images are integrated in a column, all off M. For a row put

    mᵣ=(Σ Eₛ)/4−Eᵣ.

Use the same notation for portions of rows. At prospective mask site i the weighted response diagonal before the negative projection uses 2Σ Eₛ−E_{−i mod 4}. Its variation around the row mean is therefore m_{−i mod 4}. The unweighted scalar subtraction is constant on a row.

By Stock.pack in [StockSource.lean](../StockSource.lean), for logical position i put wᵢ=1 for 4|i and 2 otherwise. Its entry contributes wᵢ times its square to physical energy at residue ⌊i/4⌋ mod 4. Indeed the paired sums and differences are in the same residue, cancelling the cross products. Thus a cell's contribution to mᵣ uses coefficients

    bᵢ=wᵢ(1/4−1{⌊i/4⌋ mod 4=r}).

They sum to zero with positive sum 42 and squared sum 78. On every translated singleton set, the sites with index mod 64 less than 16 up to translation, positive and negative absolute sums are each 42/4. For a radix-16 cell the largest mᵣ before column weighting is at most 2688 and its range is at most 3584, by the range [0,64] of a square and total logical weight 56 in a residue. For a binary cell the bounds are 42 and 56. A packed logical mean contributes zero to m.

## Response cells

Use [ColumnLayout.lean](../ColumnLayout.lean), specifically next_two_plane for k<1024, d<3, i<128. Each digit plane occupies 1024 cells in the first six rows, at most 171 in a row. In the following bounds take actual column weights divided by 1.027 so their maximum is one. The low plane has sum over rows of maxᵣ mᵣ at most 190000 and each |mᵣ| at most 90000. The middle plane has corresponding bounds 1205000 and 370000. These statements hold off the bounded-event charges below.

For the two sums fix one residue in each of the six rows and pay for 4⁶ choices. For an individual row take either sign and pay for four residues. Use the fresh L2 mask and 45-product comparison in [linearphase.md](../universal/linearphase.md), including its weak lift and earlier exclusions. Keep passage through the balanced digit identities, then use the residue extension. The five full donor masks on X₂ rows 24 through 28 use 155 taps. Conditional on the masks, earlier data and all non-donor letters, columns of this grid are independent with fixed translations. Each comparison below uses only its own marginal.

For the low plane condition on all parities. By [column4.md](column4.md) the low digits are independent and uniform within each parity class. The means of their squares are 21 and 22. A column's conditional signed mean is at most 42. Hoeffding's inequality with square range 64 on n columns gives log tail at most

    −(l−42n)²/(2·1024·78n)

at threshold l, before the residue count.

For the middle plane take t=.00033 for the sum and .00091 for one row. By convexity one column's exponential is bounded by the weighted average of the individual scalar exponentials at slopes ±84t with weights |bᵢ|/84. Center each square at 21.5. As in linearphase.md, amplitude() bounds the scalar Fourier magnitudes before applying the length-sixteen window. At n singleton taps wave() supplies the window and characteristic bounds on the nonzero harmonics. Add both values of its phase flag to include every such harmonic. The term at zero is separate. All these bounds are convex in n as sums of nonnegative multiples of exponentials and constants. Within each coefficient sign the weighted mean n is 155/4 by the translated singleton identity above. Use the chord with weights 3/4 and 1/4 at 0 and 155, then average the two signs equally. This gives expected() averaged at t and −t. Either direction has the same bound. A reduced column weight costs no more than the maximum of this price and one by convexity from zero. Multiplying over columns proves the two middle estimates by Chernoff. Each low or middle test including its residue count costs below exp(−110) before the earlier density factors.

For the high plane use its unweighted physical energy H. Off the additional charge below,

    H ≤ 7820000.

Use the earlier original-path exclusions and bins of [rawcaps.md](../universal/rawcaps.md), the D operator and energy limits of [generaltrace.md](../universal/generaltrace.md) at full native rank, rounding 80.3 up to 81 million. At bin k with bounds Hₖ,Sₖ there the weighted raw L2 response map A satisfies

    ‖AAᵀ‖ ≤ L=Sₖ+112Hₖ+4422·10⁶,    tr(AAᵀ) ≤ T=224(Hₖ+181·10⁶).

This adds squared operator bounds 3170 and 1252 in millions on O,D and energy bounds 58,41.8 and 81 on Z,O,D apart from Hₖ. For fresh L2 masks at fixed source use the .2625 linear proxy of [shape.md](../l3/shape.md) and Gaussian linearization. At tilt v/(.525L) on the squared weighted raw norm N, 0<v<1, the log cost is at most T log(1/(1−v))/(2L) by the determinant chord on [0,L]. This bound is uniform given the earlier bin. Use its mass exp(1.694−k) by rawcaps.md. Only that earlier marginal is needed after the uniform bound. On passage bH≤224·1024 hconst(b)+N by the digit identity there applied at width 128. The checker minimizes the sufficient threshold for N and then for H, charging exp(−111) per bin before selection. This step requires no condition on the fresh masks after imposing passage.

## Image cells and total charges

On the 174 retained T₂ products use [outerbands.md](../universal/outerbands.md) and [together.md](../universal/together.md). For either sign the sum over the last six rows of maxᵣ(±mᵣ) is at most 270000 with weights divided by 1.027, outside the following charge. Take all 4⁶ choices as before. Use equal Hölder weights over the seven lists at slope .00090 with either sign. In each independent cell the two sets of digit weights 1 and 2 give, at each weight k, respectively 8 or 24 coefficients −3k/4 and three times as many k/4. Use the independent centered square moment at these coefficients times seven times the signed slope. Reduced column multipliers cost no more by convexity from zero. Structural zeros contribute zero to the contrast so the independent upper value still applies by Jensen. The checker sums this price over 1392 cells with Hölder factor 1/7. The result after Chernoff and the residue count costs below exp(−110) per sign before the common density allowance.

All these bounded-event exclusions are on the original reached paths, before the signed comparisons. They use the same earlier assumptions as countlift.md. In particular use the uniform L2 first-passing factor below 1.01 of [the carry estimate](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) as in linearphase.md, [complete.md](../universal/complete.md) under the weak lift for the 45 products, and the same earlier bin, rank and seven-list exclusions. Those earlier costs are still required once. The response exclusions involve no image variation. The image exclusions use only the 174 retained readings, leaving the outer integration intact. Neither comparison needs the true binary values, the two independent B₂ fields or any later score. Keep the new restrictions only through their use in the positive mask bounds.

For the rate-dependent tests pay at most 256 choices by the schedule check of roleprice.md. At each rate count two response sums, 24 single-row tests including both signs on both digits, and two image sums. Their density allowances exp(.013) and 1.001 give a total multiplier below 32. For the 110 high tests allow a factor two including selection. The checker verifies the combined additional charge

    256·32 exp(−110) + 220 exp(−111) < 2⁻¹⁴⁰.
