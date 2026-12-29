# L4 opening into L5, and separate tail bounds

Use the notation and comparison of opening.md, now with the physical rows of X₄ and the L4 opening. Write Pᵣ for the contribution of row r of this opening to L5 energy, U₄=P₀+⋯+P₃ and C₄ for the signed correction in original/images.md for T₄. Work on the same setup with the fixed request and original first-passing searches.

## Order and additional rank tests

Start with the affine observation tree of original/images.md just before T₃, with earlier coins and state fixed. Require T₃ to have full scalar rank 96·128 there. After observing T₃, the multipliers of B₃ and D₃ in original/StockFold.lean are fixed. Require the reduced pair to have full joint scalar rank 512 on the remaining fiber. After recording it, negative-bit formation fixes the two coefficient lists for the first compression products. Require their two reductions to have full joint scalar rank 256 on the new fiber. Call these three tests F₃, B and V. Whether each holds is determined before observing its own output. No product discarded by suffix has to be tested. In particular the last two bits-of-products arrays themselves need no further product readout.

For nonnegative integrals integrate the corrected T₄ charge first, as in original/images.md, then bound the L4 selection by a single-proposal charge whenever the response is needed. L4 selection needs no T₄. Apply the last comparison V, drop its indicator, then B and finally F₃. At each positive leaf the tested output is uniform by the equal-fiber argument. In the resulting reference law the 768 binary source words are independent uniform 32-bit integers after density η^768. This uses that negation permutes the prime field, and retains the original bit order and signs. The separate density charge for T₃ is η^(96·128). None of these replacements asserts a conditional law given success of a later rank test. In the original process these rank hypotheses may fail. Their frequencies are not estimated here.

The 1,972 occupied cells of X₄ are 1,024 response cells, 84 opening cells, 672 T₃ cells and 192 binary cells. Row 7 starts at cell 1,792, hence uses 180 binary cells and 76 scheduled zeros. In the reference law its 180 occupied cells have independent fair bits across all coefficient positions. Row 6 also has 12 binary cells. These can all be fixed when charging the T₃-fed openings. The last branch subsequently integrates the row 7 opening with no restriction on the 12 earlier cells.

## Four opening rows

The point has eight independent K coordinates. For each r=4,5,6 take complete groups of seven T₃ planes in [128,244) of that row, or in [96,128) when ρ₇=0. The absolute protected cells are

    row    principal          fallback
     4     [1157,1262)        [1122,1150)
     5     [1409,1521)        [1381,1402)
     6     [1668,1780)        [1633,1661).

As in opening.md use all positions of the principal face [128,256), or [96,128) on the fallback, marking unreserved cells unavailable. Here T₃ has six independent low radix-32 digits and the high sign choice. Expose the highest nonzero digit from place 5 downwards. Retain positions 0 through 4 of each group using the same Boolean inequality with 1/32 instead of 1/64. At an available position the four-coordinate replacement characteristic has mean over K* at most (1/32+31/32²)^4<2^−16. For row 7 each available position has mean at most (1/2)^4=2^−4 by independence of the four bits.

Use the same moment recursion as opening.md. For row 7 with no axis lost, reverse the eight-bit index of every vertex before the recursive halving. This is a relabeling of the independent endpoint axes in that row’s bound, not a change to the point shared by the four rows. In all single-axis losses use natural order after deleting the fixed coordinate. four.py gives conditional score means E Dᵣ≤2^−170 without a loss and E Dᵣ≤2^−38 with any one Boolean axis. Thus the union of two or more losses and 32 Σᵣ Dᵣ>2^−12 outside them costs at most

    binom(8,2)·4/Q² + 128·2¹²(2⁻¹⁷⁰+16·2⁻³⁸/Q) < 2⁻¹⁴².

On all other points use the same lane-pair Cauchy bound as before. Opening outputs are now radix 64. Only the source digit alphabets in the characteristic estimate changed.

## Including the selected L4 response

Use the actual selected-mask distance test d≥20 of [l5.py](l5.py) and its response proof, and L4 admission at least 1/40. Require F₃,B,V. Then

    Pr[reach L5 with these tests, U₄+C₄≤1,700,000,
       L5 source energy ≥47,009,140] < 2⁻¹³⁸.

This conclusion uses the separate response calculation and its hypotheses. The L5 range criterion is separate. As in opening.md one can instead test U₄ alone and subtract C₄ from the charged energy. Use s=.000080. Treat U₄+C₄ by its ceiling, charge the corrected T₄ factor and first success as above. Apply equal Hölder weights to rows 4,5,6 with exp(sP₇) and the response common in every branch. At fixed compression bits and point the response split leaves the reserved T₃ groups for that row. The comparison for exp(3sPᵣ) is uniform in every other entry of that row. After all three T₃ branches are charged the bound depends on the compression bits only via exp(sP₇), which is integrated at the same point. There is no selection price on the exceptional endpoint set.

The response computation includes η^(128·8) M(s)^8 as reference opening cost. Replacing three of these M(s) factors by M(3s) costs ≤exp(3.88). The U₄ ceiling in place of four M(s) costs ≤exp(11). At each tilt s,3s and physical weight 1,2, the ratio √(η⁸ F(2tw)^8/F(tw)^16) is below three. The combined logarithmic lane error by Cauchy is thus at most 3√(3·2⁻¹²·(16+48/9))=.375<.38, counting the 16 row-7 pairs with weight one and the other 48 with weight 1/3. The extra η^768 costs less than exp(.00002). The response exponents in l5.py at the chosen tilt, beyond 96, are 15.54,15.40,15.12 for the principal branches and 14.14,14.28,13.72 on the fallback. With a=15.35333… and b=14.04666… their two averages, and l=3.88+11+.38+.00002, the total is bounded by

    2⁻¹⁴² + exp(−96−a+l) + exp(−96−b+l)/Q < 2⁻¹³⁸.

## Tails without any response comparison

These separate estimates do not require the distance or admission hypotheses. For each line, reaching the indicated source with the given tests and the listed opening sum at least the first threshold has joint probability below 2⁻¹³⁸. The same bound holds for that opening sum plus the indicated 56-image corrected block at least the second threshold. These are separate events.

| Source | Opening rows | Required rank tests | Opening | Opening plus corrected images |
|---|---|---|---:|---:|
| L5 | 4,5 | F₃ | 1,065,000 | 23,710,000 |
| Terminal | 4,5,6 | d₄=0 from opening.md | 1,500,000 | 24,100,000 |
| L5 | 4,5,6,7 | F₃,B,V | 1,935,000 | 24,500,000 |

To prove them, first integrate the corrected T₄ or T₅ if present. Now omit any later pass requirement before integrating the openings. The openings themselves use no mask chosen at their own stage. When retaining only L4 rows 4 and 5, neither uses a binary cell, so B and V are unnecessary. The protected groups are disjoint and can be varied simultaneously since no response remains to be charged. Use the endpoint price and lane comparison for n rows. At s=.000500 on the opening alone or .000128 with the images, use nine in place of three in the Cauchy ratio. For k=0 or 56 corrected images this gives the bound at threshold h

    2⁻¹⁴² + η^(128(n+k+96)+768) M(s)^(n+k)
            exp(9√(3·16n·2⁻¹²)−sh).

The exponent of η overpays any unused density comparisons. Run python3 -B four.py beside law.py for all these inequalities. The response constants are separately asserted in [l5.py](l5.py).
