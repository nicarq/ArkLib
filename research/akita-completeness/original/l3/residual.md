# A measured residual price for the original L3 law

Use residual.py alongside l3/tiles.py and l3/before_point.py. The joint probability of reaching L3, passing the residual test here and having one-attempt admission below 1/40 is **below 2⁻¹⁴⁰**. The union with reaching L3, passing the test and exhausting the entire 4096-attempt search still meets that bound. This bound includes the image and spectral exceptions. It requires no earlier response-law assumption and no independence of the image and response. The residual test itself is not priced. Choose one comparison below before the relevant setup draws. All comparisons use the stock masks, packing, input, ordinary query and acceptance intervals.

Let j range over the 512 physical columns of X₃. Include **all** cells in its energy Rⱼ except the covered T₂ planes below. In particular Rⱼ includes the actual response, opening and uncovered T₂ images. The actual binary contribution can be replaced by 224 at its occupied columns. Each occurrence of T₂(r,b) supplies one plane at every column of its eight-column tile. Let Nⱼ be the nominal number of covered occurrences, including covered structural zeros if desired. Zero contributors can instead be excluded, reducing Nⱼ without changing Rⱼ. No omission of a noncovered cell is allowed.

The following are sufficient caps on Rⱼ in every column. The next test permits larger residuals in some columns. Unused entries of the checker are omitted.

| Comparison | Number of groups | Tilt a | N=0 | N=1 | N=2 | N=3 | N=4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Every fixed request, grouped.md | 7 | 24 | 53250 | 48200 | 43150 | | |
| Native rank one, tenpairs.md test | 10 | 26 | 53100 | 48000 | 42950 | 39500 | |
| Native rank one, fewer.md main | 13 | 30 | 53000 | 47900 | 42800 | 39300 | |
| Native rank one, fewer.md extended below | 15 | 26 | 52750 | 47650 | 42600 | 39150 | 34100 |
| Native rank one, opposite.md extended below | 16 | 26 | 52650 | 47600 | 42550 | 39100 | 34050 |

Here and below rank one permits zero. For seven groups take all 90 covered products of grouped.md. The ten- and thirteen-group options take the same 150 products from rows 12,13,16,…,28. The extended options require **no further tests** at rank one. They use 220–240 positions from the 240 in rows 0,…,5, 10,…,14 and 16,…,28. If there is any active native entry beyond the first 640 big slots, all 240 are covered. In this case every tile has three or four covered occurrences, 16 and 48 tiles respectively. In all cases at most four tiles have fewer than three nominal occurrences and every tile has at least two before excluding zeros.

### Input tests without the exterior lift

Two further comparisons use the same 150 positions at rows 12,13,16,…,28. They have exactly two nominal occurrences on 42 tiles and three on 22 tiles. Structural zeros are as in [grouped.md](../universal/grouped.md) and are determined by the input, root proposal and L1 point. The remaining comparisons precede L1 and L2 passage. They use a field-to-grid density at most (2³²/q)^(128·150)<1.001. The groups consist of whole tiles in both arguments. Empty groups may be added to reach the displayed count.

| Comparison | Number of groups | Tilt a | N=0 | N=1 | N=2 | N=3 |
|---|---:|---:|---:|---:|---:|---:|
| [Five periods](../universal/phase150.md) including a repeated nonzero block | 16 | 26 | 52650 | 47600 | 42550 | 39100 |
| [Six local windows](../universal/whole150.md) or [incremental test](../universal/incremental.md) | 21 | 38 | 52800 | 47600 | 42450 | 38850 |
| [One comparison per tile](../universal/tilelaw.md) | 64 | 64 | 51900 | 46550 | 41150 | 37350 |

The first alternative applies to period P in {1,2,4,8,16} with the P defining native rows independent on both signs. The second includes all full native rank inputs even when T₀ fixes the entire prefix. The third covers arbitrary dependencies at ranks up to four with the stated middle activity, and the listed independent subsets suffice at higher ranks. Its common discard is below 2⁻⁵⁰¹. The group counts trade against the tilt. The numbers apply only to the covered part of each column and the residual **still needs a bound**. The first two common losses below 2⁻⁶⁷⁶ and 2⁻⁶⁹⁰ respectively fit the 2⁻⁵⁰⁰ allowance in the final sum.

### Extended comparison retaining T₀

Use opposite.md or the 15-group arrangement in fewer.md, with the following small change in the first deletion. Keep T=T₀ through the **entire** comparison, including the last openings. If necessary, select one nonzero native position in a band b* and omit b* in all eleven fixed rows, including openings 12 and 13. With an active position beyond the ten bands use that exterior position and omit nothing here. This gives the T correction simultaneously for every group, because each fixed product has its own band in its group. The first omission loses at most eleven positions. The residual-16 deletion loses at most nine more because b* is already omitted. For the 15-group arrangement in the slot-zero edge case also omit (1,1), since (1,0) is already omitted. There is then no residual-16 deletion. Empty matrices require no correction. The counts follow by enumeration in the checker.

For each group the resulting comparison holds jointly with T and the prospective mask, on the nonnormalized good measure. Indeed the conditional integrations in those proofs retain T until the last opening step, which now integrates all nonzero fixed rows simultaneously at T. The fact that a residual's rank cost was computed before T does not affect its actual good-leaf projection at T. This applies also to the edge case. Thus the activity pattern is known before using the final independent reference: fixed rows use their nonzero multipliers at T, and the raw rows are structural zeros or have the asserted uniform comparisons. Neither the observed residual nor later passing indicators have been conditioned into this comparison. For 7,10 and 13 groups the activity patterns come from the earlier input and root data alone. For 10 groups use the rank test on the root event as in tenpairs.md, including its input-only alternative.

## Nonlinear budget

Use n=nⱼ for the actual number of covered grid planes in this comparison, excluding structural or fixed zero multipliers. This is a choice on the earlier variables just described, without examining an image output. For n≥3 use Cₙ from conditional.txt by spectrum3.md, and otherwise use fourier.txt. The values are in units of 10⁻⁹, with integer energies rounded up to a multiple of 50 and a final cap of 512. Let X be the energy of the n covered planes. Write cₙ for its 2⁻¹⁶⁰ upper grid quantile in tiles.py. For any nonnegative r define

    Uₙ(r) ≥ log₂ E_grid [1{X≤cₙ} 2^(a Cₙ(X+r))],
    Dₙ(r,R) = max_{0≤x≤cₙ} (Cₙ(x+R)−Cₙ(x+r))₊.

The code uses 1/128-bit upward rounding for U. Choose baseline rⱼ using only data retained before the grid comparison, for example the printed cap for Nⱼ minus a common allowance. Write L for the number of groups. The sufficient test is

    141 L / (512a) + (1/512) Σⱼ (Uₙⱼ(rⱼ)/a + Dₙⱼ(rⱼ,Rⱼ)) ≤ 39/40.

For caps rounded to multiples of 50, bump in the script computes D exactly for R≥r. Rounded-up residuals may always be used. The table above uses R≤r and checks the price for **every** n≤N, so no proof that a potential plane is active is needed. For example in the 15-group case one can instead require all but 38 columns to stay 3000 below the listed caps and the rest to stay within 5000 above the caps. The 13-group case permits 45 exceptions on the same terms. The checker prints more choices. No union over choices of baseline after measuring the residual is implicit.

### Proof

First use spectrum3.md on the active images separately by tile. The remaining cells can be arbitrary functions of these images. Its 512-column price is at most 1.001·2⁻¹⁴⁸. A separate union on the grid energy cutoffs costs at most 1.001·512·2⁻¹⁶⁰. Keep the good and cutoff indicators in every Hölder factor. For each j use the centered variable a Cₙ(X+r)−Uₙ(r). Hölder with L factors bounds the exponential moment of their sum divided by L, after keeping only the corresponding group cutoffs in each factor, by at most 1.001. Indeed on that group's reference, all its column energies are independent grid variables and each centered exponential integrates to at most one with its cutoff. Conditioning on the earlier retained variables allows the baseline and the number of active images to differ by history. This does not impose any independence between groups. The field density including any first-pass cost is below 1.001. Thus outside mass 1.001·2⁻¹⁴¹ the centered sum is at most 141 L.

For each remaining column the actual conditional-table or unconditional-table charge is bounded pointwise by Cₙ(X+r)+Dₙ(r,R). This is why even an image-dependent R is allowed and why inserting R directly in the grid moment would not be justified. The displayed test makes the average price at most 39/40. On the complement of these exceptions and on the test the conditional rejection probability is at most 39/40 by [the column union bound](review.md). L3 has no additional operator filter by [Stock.masks](../StockSampler.lean). Counting the independent prospective trials and the image rank exceptions, the total is bounded by

    1.001 (2⁻¹⁴⁸+512·2⁻¹⁶⁰+2⁻¹⁴¹) + 2⁻⁵⁰⁰ + (39/40)⁴⁰⁹⁶ < 2⁻¹⁴⁰.

### What remains

In the 15-group case with three or four nominal planes, 39150 or 34100 must still pay for the six L2 response cells, the opening where present, the suffix and all unpriced image cells. Even without any unpriced image, paying the opening at maximum 14336 and the suffix at 224 leaves only 24590 or 19540 for response energy. The four low response planes alone have a combined alphabet ceiling 57344, and both price tables already exceed .975 at that energy. Thus this proof with a uniform worst-case response charge cannot certify a nonzero-input theorem even after obtaining all these marginal laws. This is a limitation of the numerical criterion. It is not a statement that a violating history occurs. The nonlinear test identifies the residual on which a further moment or structural estimate would suffice.
