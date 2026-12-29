# Balanced projections for a joint L3 price

Use the exact earlier observations, two donor rank tests, Hⱼ, eⱼ, setup and fresh law of [leafprice](leafprice.md). Replace its entire image test and its final height inequality by the event below, calling the resulting pre-L2 event G′. For every fixed input and query,

    Pr[S and G′ and p₃<1/40] + (39/40)^4096 < .020 · 2⁻¹³⁶.

The checked sum is below .009203·2⁻¹³⁶. This is a separate alternative. No native hypothesis, independence of T₂ from X₂ or rank of a whole tile is assumed. The event still requires the two donor tests and the stated projections and heights. Its complement has not been bounded.

## The test

Pick one of (r,m,h)=(1,1,2200), (2,3,2200), (2,2,2450), (3,3,2500). Partition the 64 tiles into at most m groups. Each tile has n original images. Designate a of them active, either zero or r≤a≤n. Bound the combined energy of all other images at column j by dⱼ throughout the earlier affine leaf. For example constant affine words can be evaluated directly. Optionally include one additional cap per tile from [tiles](../l3/tiles.md) at quantile(b) on a chosen subset of b omitted products whose joint scalar projection at this leaf has full rank. No observations of T₂ are used to choose the test.

In each group of tiles choose a finite probability distribution on simultaneous selections of r different active products in every active tile. Require that every active product of that tile have selection probability r/a. For each selection with positive weight, the whole list of selected field words across that group must have full scalar rank on the remaining common tape directions. Distinct selections need no common rank. For example the one-representative test permits the images in a tile to coincide if every selected list still passes. The distribution is only a finite averaging device in the proof.

For an active tile require Hⱼ+dⱼ+eⱼ−4800(n−a)≤h at each column. For an inactive tile use the same inequality with a=0 and an added 6000 on the left. One can waive that 6000 if the tile has the [spectrum3](../l3/spectrum3.md) rank witness of leafprice. All choices are made at the earlier leaf with deterministic tie breaking.

## Simultaneous exclusions and spectral comparison

Apply the original mask, high and opening exclusions of leafprice. For every projected r-tuple in a tile impose the quantile(r) cutoff on its actual summed energy per column. There are at most ten distinct r-tuples in a tile. Including the optional cap in dⱼ, all cutoffs together cost at most 1.001·512·11·2⁻¹⁶⁰. Only separate marginals are needed here.

For r=3 in an active tile use [pairprice](../l3/pairprice.md) C via spectrum3 on a fixed available triple. Include the inactive witnesses in this same marginal calculation. For r=2 obtain the table V from [spectrum2](../l3/spectrum2.md) on one fixed available pair. The two exclusions together cost at most 1.001·(2⁻¹⁴⁸+2⁻¹⁵¹). Use U from tiles for r=1. Inactive columns are handled directly below.

For r=1,2 and a selected tuple define a bad indicator on its r planes in a column. Use the two 2⁻¹⁶ spectral tests E₁,E₂ in [coverprice](coverprice.md). For r=1 the indicator is E₁. For r=2 it requires both E₁ and at least one E₂. Under the r-plane grid the respective probabilities are at most 2⁻⁴² and 2⁻⁹⁰ by the single-plane bounds and independence across the two images. If *any* available selection is good, the conditional price at that column is at most C* of coverprice. Otherwise every selection pays its bad indicator and one can use U or V as above. This dichotomy is per column and does not impose any conditional grid law on being good.

## Averaging before charging setup

Use y from leafprice, including the constant h but excluding the opening index u. For a fixed active column let I be the ceiling in units of 50 of the selected r-plane energy. Its value depends on the selection. By balance the actual full column energy divided by 50 is at most

    y+u+96(n−a) + (a/r) E_selection I.

For each table T, major in [projectionprice.py](projectionprice.py) defines an increasing convex majorant as the maximum of affine lines, including a line through (j,T[j+1]) at every required integral j. Thus the majorant at x bounds T[ceil(x)] on the checked interval by monotonicity. Its exponential at rate mβ remains convex. The largest required argument is at most 1147+5+50+287+ceil(n max(I)/r), using max(I)/r≥96, and is checked against the interval endpoint. For r=3 use this exponential for C. For r=1,2 use the exponential for C* plus the bad indicator times the exponential for U or V. In either case Jensen at the argument above gives an upper bound by the selection average of that expression evaluated at

    y+u+96(n−a)+(a/r)I.

For the bad case use that every selection is bad, and for the good case simply discard the added nonnegative term when proving domination. Apply Jensen simultaneously to the *exponential of the sum* of the chosen convex column majorants in each group. This justifies a common selection across its columns. Expanding into separate factors then gives the stated additive bad term per column.

As in leafprice apply Hölder across m groups. In each selection drop all cutoff indicators except its own and use the conditional uniform projection at density at most 1.001 on the grid. The grid factors across physical columns. In a single column bound the bad term by filling its entire probability allowance into the highest I bins first, since the exponential is increasing. No independence between spectral failure and energy is assumed.

For both the ordinary truncated weights and the filled upper tail, the checker verifies that the weighted mean of I/r is at least 96. Under either normalized weight, for an increasing convex f and Z=I/r,

    E f(96(n−a)+aZ) ≤ E f(nZ).

Indeed the left argument is a convex combination of nZ and 96n, and f(96n)≤E f(nZ). Restore the total weight afterwards. Round up nI/r only now. This proves the credit of 4800 per omitted image and the curve projected_curve. Inactive tiles require no projected expectation. For every needed argument v=y+u the checker directly compares U[v+96n−120] and C[v+96n] to the resulting Dₙ(v)+.00005. The extra .00005 is already reserved in leafprice's .97495 threshold.

The rest is precisely the opening dual, two incident factors and donor integration in leafprice, with low weight .10 and middle weight .90. Sum the four grade schedules separately, counting the common exclusions once as the mode is fixed by the earlier leaf. Run python3 -B projectionprice.py with original/universal on PYTHONPATH and leafprice.py in the same folder. Use the earlier checks of leafprice, coverprice, spectrum1, spectrum2 and spectrum3. The estimates are written proofs and integer arithmetic checks.
