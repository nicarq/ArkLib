# Using eight joint bands in the unrestricted L3 test

Keep both scores of [vectorprice](vectorprice.md). The following adds a third choice to the same **open** sufficient bound, for every fixed input and query. No measure on inputs, alteration of a mask, extra proof byte or change of nonce policy is used.

**Which hypothesis is eliminated?** When the local eight-band and remaining half comparisons apply on the eight indicated rows, this deletes all their 80 image values from the L3 residual. It even suffices that the 128 packets on C have independent multipliers on both large factors, separately for each row, regardless of any global rank or exterior failure. On other rows keep the values that cannot be deleted. This removes no response hypothesis. A common tail bound is still needed.

## One additional selection

On each row r=0,…,5,10,11 choose once from the following primary lists, independently of the setup and all draws.

* Where applicable, take the eight bands of [eightbands](eightbands.md). Nine or ten are permitted if the proof there gives both exponents of at least 180 after the dual counts, using the largest **actual** drop in the chosen order. When using an actual drop for one sign include the shift enlargement before measuring the drop.
* Otherwise use the procedure of [endtriple](endtriple.md) with its three bands. Fix the choice of procedure before all draws, and use its own actual selections.

Keep the other thirteen primary lists and all the prices, including the 21-list fee, of [tier174](tier174.md). In each row one primary comparison still suffices for all its assigned images, with the original normalization at the smallest possible tilt on that row. For secondary positions use any subset of the remaining response bands allowed by [halfbands](halfbands.md), along with any subset of the 19 selected late bands of vectorprice. The substitutions are simultaneous, so minimizing over secondary subsets is permitted. No primary list can be chosen by minimizing over observed costs.

Use the true six response energies and the opening prices of vectorprice. Call the resulting score A. With S the three fresh successes as in that note, require

    Pr_fresh[S and min(V₁₇₇,W₁₄₅,A)>39/40] ≤ .975·2⁻¹³⁶.

If all eight rows allow the eight primary bands and the comparisons for both halves of each remaining product, this single A can use just 94 actual images, or just 75 with all the late substitutions. There are 40 image values on rows 6–9, 20 on rows 14,15, ten on row 29 and 24 or five on rows 23–28. In either deletion test use the prescribed positions. A diagnostic maximum over other placements can read more entries.

## Probability cost

For [third_of_scores](../DrawLaw.lean) use the union P of the three primary tests with **actual** nonprimary and opening energies. This allows one normalized penalty tail for each, since every secondary alternative for A uses the same primaries. For all the tests the number of primary contributions in a physical column is at most four, by the actual tile count. The primary cost stays below 2⁻¹⁴³ even using the following upper bound.

    59·2⁻¹⁴⁹ + 2·2⁻³¹⁹ + 2⁻¹⁴⁸ + 2⁻¹⁷²
      + (3.003·1200+1.001·640)·2⁻¹⁶⁰ + 3·3.003·2⁻¹⁵⁴.

These are the common exclusions of tier174, the new eight-band rank exclusions, the plane cutoffs and the normalized penalty tails. Only the new procedure can require extra primary cutoffs, at most 640. For this procedure each row is one fixed list, and the grid extension for up to ten products costs less than 1.001. No L1 selection factor enters its fresh comparison.

The auxiliary and opening costs remain below .005 and .004 in units of 2⁻¹³⁶ even with the extra half comparisons, by [halfbands](halfbands.md). Thus the stated implication holds with the same ordinary allowance.

## Diagnostic

Run [positions.py](positions.py) after vectorprice, optionally with its same arguments and freshly built executables. It checks the primary budget, counts and deletion identities. The optional run takes every placement of eight primary bands and two half comparisons per row with and without the 19 late deletions. The dynamic program of [drawrange](ordinary174.md) is adapted by counting the primaries on each row, since every other band in the row is then secondary. It counts exactly 45⁸ placements without the late deletions, 45⁸·4⁵ with them.

On 142 saved histories the largest worst-placement score was below .870246 for 206 deletions. With 225 it exceeded 1.17, and only 14 records passed every placement. When all ten primary bands are available in each row, the corresponding maxima were below .587179 and .812907. This is a sensitivity check on the score. It does not establish eligibility for any rank comparison or a probability on the fresh law.
