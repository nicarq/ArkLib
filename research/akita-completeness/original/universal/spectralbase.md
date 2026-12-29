# A low and middle price at the actual L2 output

Fix any input and ordinary query before setup. Use the [fresh law](outputlaw.md), the [physical pairs](../columns.md) and the three fresh successes S. The pre-mask price B below is computed at X₂, before either the L2 proposal or its endpoint. Write D′ⱼ and M′ⱼ for the sums of the two low and the two middle plane energies at physical column j, from pairs π(j) and π(j−1), π(j)=171j mod 512. Set wⱼ=60 at j<240 and 25 elsewhere. Write

    P(Z)=Σⱼ wⱼ Zⱼ² / (512 · 10⁹),
    R(M′)²=Σⱼ wⱼ (M′ⱼ−9632)₊² / 21200.

**Which hypothesis does this eliminate?** The following implication holds for every input. It removes a separate joint tail with the L2 opening or with the actual high digits. On the indicated coverage counts it also eliminates the low-plane part of the remaining realized response test. Relative to [the earlier weighted estimate](weightedlow.md), the new price avoids the [692 obstacle](middlemodel.md). The base and middle estimates remain open. No conclusion on an independent-digit model supplies an estimate on actual Akita draws.

Outside mass below .01155·2⁻¹³⁶, on S we have

    1−p₃ ≤ B + (√P(D′−9632) + R(M′) √(21200 / (512 · 10⁹)))².

Take the minimum with one if desired. In particular this may use a different deterministic upper bound for P for each root proposal before setup. The inequality itself does not need a native rank, a correction position or a lower bound on the number of occupied blocks.

## Construction and proof

Use [the quadratic base](weighted40.md) with unrefined high ceilings, weights w and h=4816 in place of 4800. Keep the [same subset prices](setscharge.md) for high contributions and openings. In tile z let i be the first product index in [160,230) with i+30≡z mod 64. This is exactly the tile choice in [the six-count bound](sixlimits.md). If this product has any nonzero packed energy, replace the unconditional column table U by

    max(C, U−.6),

where C is [the packed-pair price](../l3/pairprice.md), both here in ordinary units. If the product vanishes, retain U. Use this one table throughout the tile. Add 28·.6/512 to the resulting average. These operations define B, implemented in [spectralbase.py](spectralbase.py). Structural zeros need no detection in the program. In the nonzero case the selected product necessarily comes from a nonstructural row.

By [the seven groups](threeactive.md), except with mass below .00755·2⁻¹³⁶, at most 28 selected nonstructural planes fail E₁. At every column with the new price and outside E₁, C alone suffices. At each remaining such column the price plus .6 covers U. The tables are nondecreasing. The subset and dual bounds in [setscharge](setscharge.md) use the price table by upward evaluation and maximization, so are unchanged with these tables. The high and opening exclusions cost less than .004·2⁻¹³⁶. The resulting additional correction is at most

    P((D′+M′−19264)₊).

Now bound each positive part by |D′−9632|+(M′−9632)₊ and use the triangle inequality. No step retains M or D in a comparison of the other plane.

## Applying the weighted estimates

Use any one row. The full counts and the 7+5 counts are those of [weightedlow](weightedlow.md). The failures in the last column are S together with B>.370 or R above its limit, also including insufficient counts among passing roots outside any charged root exception.

| Counts | Exponent per part | P upper | Extra mass used in units of 2⁻¹³⁶ | R limit | Sufficient mass remaining in units of 2⁻¹³⁶ |
|---|---:|---:|---:|---:|---:|
| Full | 146 | .308685 | .009 | 1092 | .971 |
| 7+5 | 146 | .326609 | .009 | 1013 | .971 |
| Full | 142 | .291625 | .141 | 1168 | .839 |

Each row charges ≤.605 on the right after B. To avoid rounding any radicals, for P≤d and m=21200 R²/(512·10⁹) check .605−d−m≥0 and (.605−d−m)²≥4dm. Each total fresh mass is at most .992·2⁻¹³⁶ including the .01155 cost above. [DrawLaw](../DrawLaw.lean) thus gives the L3 field. This full allowance is for the entire fresh event. It cannot also pay a distinct .907 allowance for histories with zero early sources at the same fixed input.

Run `python3 -B spectralbase.py` here after the linked checks. With an optional [saved input](setscharge.md) as argument the maximum B over 142 records was below .369865 and the maximum R below 463. The fee and parameters were chosen using these records. They test the scale and the arithmetic only.

[Subtracting the exact constant Fourier coefficient](centeredlow.md) improves the three-digit calculation of d. In particular, the first line's target B≤.370 and R≤1092 can now use 5+4 counts in every cohort, and full counts allow R≤1441 at the same fresh cost.

[The matrix estimate](ortholow.md) gives two stronger ways to bound P. Use the [direct counts](orthodirect.md) when they are available and the [missing-packet calculation](orthogaps.md) without them when its input counts suffice. For any new price f in place of the low exclusion, the residual allowance in units of 2⁻¹³⁶ is .992−.01155−f. If using the [middle deletion](middlepredict.md) too, subtract .00040. The three original rows above have enough slack for that deletion without changing their stated residual allowances.
