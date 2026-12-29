# Including source 14 on every cut before T₀

Use the Late change of [cut21.md](cut21.md) and the construction in [open12.md](open12.md). Write O for just the eight products of sources 12,13, and Y for the four products of source 14. Use rank at most 20 per big sign for F. The following conditions use the fixed input, ordinary query, root mask and L1 point. In [open14.py](open14.py) use the six outputs of geometry(D) for every cut.

1. On B require the full L image as before.
2. On EH, and separately on the fourth and fifth returned sets, require the full product image of L and Oₕ.
3. On each EL band require its full intrinsic Oₗ image.
4. On the last set require the full product image of L and O.

Then except on original joint mass below **2⁻¹⁷⁴**, on all 924 cuts the image of (A*,O,Y) is the product of the unrestricted L and O images and the full ranges of every other reading. The only remaining P* products of [beforef.md](beforef.md) are the 48 response products. This estimate leaves the fixed tests unpriced.

## Simultaneous high openings

Move the anchor to 107 and remove big positions 214,215 from C as well. The anchor has no effect on Y. Take 220 intact chunks for B and at least 350 cells for EH. The endpoint and finite-part construction of open12.md now gives m=62 up through r=240. Write X=B∪EH. First prove freedom on X of formal D₁ and both Yₕ products through (L,Oₕ). Projection Π vanishes on X at these ranks. Use the same comparison on the 43 interior openings for the entire estimate, before any L1 selection and with full independent radix-16 digits. In this calculation the earlier fixed restrictions do not depend on those opening digits.

If both Yₕ duals vanish, use the shortened estimate on B corrected through EH as before, now with 220−8·20=60. Otherwise:

* If the band 3 dual is nonzero, vary the opening digits corresponding to the 100 cells w of geometry(D) on that band. They are drawn from rows 66 through 95. The only possible other appearances are in band 2 at w−1024 for both D₁ and Y. These positions are frozen. The chosen increments at w can be prescribed freely through the fixed maps with corrections in the fifth returned set. D₁ uses other openings or padding at w itself. Thus there are at least 100·64 scalar pivots at four bits each, against at most q^(511+256) choices of dual.
* Otherwise the band 2 dual is nonzero on h small signs. Vary the 100 complete degree-256 chunks beginning at v on that band, corresponding to interior rows. Correct the fixed maps on the fourth returned set. There is no other occurrence with a nonzero dual. Here D₁ and Y₂ use exactly the same opening digits. For D₁ dual of Hankel rank k the equation rank on one chunk is at least max(|128h−k|,64h−12) by the mixed calculation of [opening.md](../rank/opening.md). Indeed the direct sum of the two packed small-ring matrices has rank 128h, giving the first bound. Subtracting the order-four shifted submatrices cancels the Hankel part and leaves multiplication by X−X⁴ in each block, losing at most 12 from row and column truncations per block and costing a factor two in the displacement rank. This gives the second bound. Against at most 8q^(64h+2k) choices the surplus before the constant exceeds 7000 bits.

For each low band use EL, at least 16 cells in rows 66 through 95. The Y product is free through the local O equations with at least 64h·16−256 scalar pivots per dual on h signs. Correct other readings on high after this low choice. No mutual independence of high and low rank events is used. All these opening tests fit the common grid price and opening error.

## Remaining tests

For 65 remove 194,195 from high during its test, avoiding the only high appearance of its opening in Y. Pay 1790 scalar constraints beyond F and Π on that region. For 109 pay 768 on low beyond Π. For the 42 interior rows in the first range remove at most eight big positions each during its individual test, accounting for all four Y copies of its opening and the D₁ pair. For rows through 95 the D₁ pair is exactly the band 2 copy. The auxiliary pure-space tests omit Y throughout. Charge 1536 scalar constraints for O and Y at the true first-range interior steps beyond the earlier costs of cutupper.md.

At the anchor use the following table. The first line uses the just-proved corrections, the second charges O and Y directly, and the last three include O in the preliminary and auxiliary tests while charging Y directly. In the last line release complete positions, so there is no divisor union. For the other ranges use the projections of the preceding notes.

| r | m | direct scalar cost |
|---|---|---|
| 1…240 | 62 | 0 |
| 241…600 | 60 | 6143 |
| 601…850 | 40 | 5119 |
| 851…1100 | 33 | 5119 |
| 1101…2048 | 30 | 5119 |

There are at most 22r top columns in the first two lines. In the last three at least nine positions contain no top. The script checks the preliminary estimates with threshold 240 in place of 500 and the new counts of folded cells, high cells, unpaired B cells and fixed rows. The high-end test with no divisor union still has 258 bits before the step and cut counts. All aperture choices are made before observing T₀.
