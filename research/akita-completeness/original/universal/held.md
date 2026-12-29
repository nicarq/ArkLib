# The L4 donor comparison with both binary layers retained

Use [bridge.md](bridge.md) at any one of its three designs. Assume the weak root lift or [damaged.md](damaged.md). The following tests use only F and positions, before reading the setup. They allow a direct comparison for [onerow.md](../terminal/onerow.md) **without testing either D₂ or V₂**, regardless of their ranks.

* Use the same J,W test per extra low product, but take C only in [32,254). Require |C|≥43+p instead of 108, with p the larger rank of F on C. As before require the rank increment on W to be at most |J|−25 separately on each factor.
* Use the first test of [extension.md](extension.md). The loss of F from [32,256) on removing the 45 indicated positions is at most 19 on each factor.

On qualifying paths, outside joint mass **below 2⁻¹⁷³**, integrate the 64 chosen T₂ products on independent fields, keeping all the rest, X₂, its selected response, opening, and **all 192 binary cells** in X₃. The latter are computed by the rules below on a comparison law, not assumed uniform or mutually independent. This refers to the comparison before L3 selection. Only the indicated 64 products need a digit-grid extension, costing η^(64·128). The remaining L4 moment, admission and C₃ hypotheses in onerow.md are open. The claim concerns the T₂ input to that estimate and does not give any T₃ rank.

Here are sufficient J. The sets in columns two and three apply at b=2 and b=3 respectively.

| r | b=2 | b=3 | minimum local loss allowed across these bands |
|---|---|---|---:|
| 23 | [39,64) | [39,64) | 0, with p≤61 on C |
| 24,28 | [0,20) ∪ [55,64) | [0,19) ∪ [20,32) | 4 |
| 25 | [0,19) ∪ [20,32) | [0,16) ∪ [44,60) | 6 |
| 26 | [0,28) ∪ [44,48) | [0,28) ∪ [44,48) | 7 |
| 27 | [0,19) ∪ [20,32) | [0,19) ∪ [20,32) | 6 |

This original order gives both tests for the three- and four-row designs at rank six per sign. Reordering below gives rank 19. The two-row design may use arbitrary choices of J. At rank at most three one can take all 28 positions [36,64) for row 23 instead, since its C then has 92 positions. The table and these prices are checked in [held.py](held.py). Low rank here is the rank of F, a separate question from native rank.

## Correct the 43 readings first

**Rank at most 19 per big factor suffices for both tests of the three- and four-row comparisons.** The earlier root lift is still required. A more local alternative for the first test is |C|≥43 and rank F(C∪W)≤|J|−25 per factor. One can use either test separately for each target. The rank-loss condition for the first B₂ reading remains in force for this full comparison.

| r | band | J | active slots | correction slots |
|---|---:|---|---:|---:|
| 25 | 2 | [0,44) | 44 | 58 |
| 25 | 3 | [0,20) ∪ [40,64) | 44 | 64 |
| 26 | 2 | [0,44) | 44 | 58 |
| 26 | 3 | [0,44) | 44 | 58 |

Choose C and W with the same exclusions as before. On C impose only the 43 interior T₁ readings. In the single-position proof of [bridge.md](bridge.md), a touched row has at least 43−22−5=16 usable slots after earlier equations, every other row at least 43−42=1. The same 2⁻⁴⁰⁹⁶ charge applies per sign and row before density. Thus one can simultaneously correct all these readings on C. On each factor choose a linear correction of their values on W, using only the interior multipliers. The graph of this correction has dimension |J| and projects bijectively onto W. Intersect that graph with the kernel of F. It loses at most rank F(C∪W) dimensions. Therefore 25 remain at rank 19, separately on each factor. [Correction.lean](../Correction.lean) proves this step in `rank_nineteen` given the surjection on C. The disjoint setup supports implement the graph embedding.

The section is still independent of the varied T₁ digits in the failure count. Its corrections never touch a different copy of a varied letter or a B₁ address paired with that letter. Thus the retained W spaces have exactly the form needed for the two-factor rank calculation. Even keeping the unused 510 scalar charges gives 4(25·1024−24951)−2048=548 bits of surplus. There is no union over C or over F because the choices can be made before reading setup. At rank 19 the first B₂ test holds by rank monotonicity. Nothing else in the mass or binary argument changes. [held.py](held.py) checks all four geometries and both margins.

For the smaller task of bounding the two integrals, [transverse.md](transverse.md) and [hashlaw.md](hashlaw.md) can replace these tests. Their conclusion about B₂ is weaker. They do not assert the full joint comparison here.

## Proof with F imposed first

Retain the initial 32 big slots in the true observation tree. Use bridge.md unchanged except that the interior tests on C now cost at most p+42 earlier equations. For affected rows the first tests have |C|−22−p−5≥16 free positions. Thus a sign direction always exists. The earlier observations and density used for pricing failures are unchanged. In particular they could already retain the first 32 slots. Both compression layers through X₂ are now entirely fixed given the noncompression observations. The original overcharge for their formal restrictions is harmless. We obtain the joint T₂ projections through every unused product with the longer prefix fixed.

Take both B₂ outputs after T₂. Use the first assertion of extension.md, preserving all 512 ordinary cells of this prefix. For the damaged lift the correction for the second output still uses only the specified high band with D₀ imposed and the exterior root correction. The first output uses the same 177 positions for the 43 interior products. Test the touched rows first, losing at most 22 positions in each and at most five preceding products besides F. This leaves at least 85 positions, more than the 70 used in the original calculation. No change to the two boundary or scalar charges is needed. Thus the earlier B₂ bound applies with the same 2⁻¹⁷⁴. Its direction test uses only the original 126 high products for its failure estimate. The new low products are held during the B₂ correction.

D₂ reads ordinary positions [0,480) with multiplier determined by X₂ and the L2 point. Thus its actual value is fixed on this prefix. By [Stock.compressed](../StockFold.lean) at level two the two first binary formal products use just [0,64) and the second layer is already specified by their reductions. On the true good leaves replace B₂ by two uniform field products. Compute all binary cells from these replacements, the retained prefix and the actual D₂. Drop the B₂ rank indicator. The binary cells are now independent of the chosen products given the exterior. Apply the T₂ projection to them in the resulting nonnegative integral and drop its indicators. No density for extending B₂ to independent bits was needed. This is the more general comparison allowed by [free4.md](../terminal/free4.md#conditions-and-conclusion). Summing the two rank charges proves the claim. No probability of test failure on the original input was included.
