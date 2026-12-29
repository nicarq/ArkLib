# Covering every column with two more low products

On the original experiment use [the weak lift](suffix.md) or [the deficient variant](damaged.md). No rank condition on the early X₂ rows, ordinary point condition or correction for D₀ on its own is needed. Use the following test on just the first 65 rows F of X₁. It uses the fixed input, ordinary query and selected root mask before any setup readings.

For b=2,3 and the required r in the table, choose positions J⊆[0,64) as follows. Let W={64b+j : j∈J}. For j∈J put i=64r+j−988 and t=⌊i/8⌋. Require 65≤t<110 and i−8a outside W, with a=55 for t<82 and a=82 otherwise. Let C consist of [4,254) excluding the four translates 64b′+J for b′=0,…,3 and all these i−8a. Require |C|≥108. On **each** degree-1024 factor require

    rank F(C∪W) − rank F(C) ≤ |J|−25.

One can choose the first qualifying J in a fixed order before the setup. A simple choice is [36,64) for r=23 and j mod 8 < 4 in [8,64) for all other rows. This gives |J|=28, |C|≥110. Thus the test is automatic if F has rank at most three on each factor. It also holds at any rank if the local rank losses are at most three on those sets. This leaves the earlier lift as a separate premise. No price for failing either premise is included.

| Rows used in X₃ | Required r in X₂, on bands 2 and 3 | Additional low products |
|---|---|---:|
| 6,7,8,10 | 25 | 2 |
| 7,8,10 | 25,26 | 4 |
| 7,10 | 23,24,25,26,27,28 | 12 |

Under each test the indicated low products and the **126 high products** of [outerbands.md](outerbands.md) are simultaneously uniform through every other T₂ product and X₂ on good affine leaves. The price on reaching this step is less than **2⁻¹⁷⁴**. From these products [bridge.py](bridge.py) selects 64, supplying a free digit at every one of the 512 columns of X₃, including a disjoint 64-column face per indicated X₃ row. Each face has free axes 0,1,2,3,4,6. The column choice does not depend on the observed products, point or L3 masks. The [opening and L4 calculation](../terminal/onerow.md) still requires a binary comparison and a moment bound. The [longer-prefix comparison](held.md) supplies the binary part under two tests on F, regardless of D₂ or V₂ rank. Alternatively the second part of [extension.md](extension.md) gives a sufficient binary comparison on its extra test.

## How the projections are obtained

Use the [root directions](response.md#setup-directions) up to position 639, or the corresponding ones of damaged.md. On the actual observation tree retain the first **four** big slots, both levels of noncompression data through X₂, and the compression products in their original order. At each of the first two levels the first H product reads only those four slots. Both second products use at most two big slots after the first compressions. It thus suffices to preserve the two first Y formal products at cost 2·255. The high tests can use their original directions fixing [0,256).

Fix one target r,b. Changes on W that lift through F using C have at most |J|−25 big equations per factor by taking the quotient by F(C). All 43 interior T₁ products can then be corrected on C with F fixed except at the price below. Use the [single-position argument](extension41.md) on C, testing the touched rows of damaged.md first. A touched row omits at most 22 positions and at most five touched predecessors have been added. Every other row uses all of C. Thus in either case a nonzero kernel direction exists on each sign, since 108−22−65−5 and 108−65−42 are positive.

For that sign take a direction and a position with nonzero entry fixed by the preceding rows. Dependence specifies the projected polynomial at this position given the other letters of the row. All touched eleven-plane groups are internal to this row, by the bounds 4 and 253. The direction need not be recomputed as these letters vary. Only nonexceptional T₀ blocks are used for the variation and no boundary row has been imposed. The projection determines all 2048 letters by [short-pair injectivity](grouped.md). Counting unvaried letters before conditioning, each prescribed letter costs at least two bits by [suffix.md](suffix.md). The price is at most 2⁻⁴⁰⁹⁶ before grid density. Use this test on the earlier T₀ marginal, before conditioning on any later projection.

Choose the section preserving F and the 43 products using only their multipliers. Impose directly the two remaining T₁ products, D₀, D₁, the upper product with Z₁, the four B₁ formal outputs, the two Y products and all other low-band T₂ readings. Their total scalar cost is at most

    d = 2·2048 + 511 + 511 + 2047 + 2044 + 2·255 + 119·128 = 24951.

The high bands never change. All root corrections are exterior to them. For a nonzero target dual on s small signs, the transpose on its varied multiplier at W has rank at least 25·1024s−d by the [two-sign bound](suffix.md#two-linear-algebra-estimates). Each big position gives sixteen degree-128 pairings. These directions allow differing large and small signs.

To price this failure use [the simultaneous 45-product comparison](complete.md) for all of X₂. The earlier observation retaining the first 32 slots for that estimate fixes all first Y multipliers when the raw letters at W vary. It is used **only** to price failure, never required of the actual projection directions. The T₁ multipliers are already fixed. Every varied letter is from a late T₁ raw group. It occurs in no other X₂ row. Its other three appearances in the low products of the same row use frozen positions, and its B₁ address i−8a is also frozen. Thus every other direction coefficient in the count stays fixed. The same holds across half-product boundaries on the complete digit grid. There are at most 2q^(64s) dual choices. Four bits per pivot give

    4(25·1024s−24951) − 32·64s ≥ 548,   s=1,2.

This test uses no L2 mask, and all earlier selections are included in the 45-product comparison. The total in bridge.py includes both density allowances and all twelve calls, in addition to the earlier comparisons. Each selected low product projects freely through all the others. Adding the individual increments gives joint surjectivity for all the selected low products, even keeping every remaining product fixed. The high increments preserve all low products, so the two sets of projections combine on the same actual leaf.
