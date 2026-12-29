# A joint L3 probability paid on earlier affine observations

Fix any admitted input and ordinary query before the original uniform setup. Write S for the three successful draws in the fresh experiment of [outputlaw](outputlaw.md) and p₃ for admission on the resulting X₃. The event G below is determined before the L2 mask, point and T₂ readings. It has no premise on the native input or its exterior lift. On this joint submeasure,

    Pr[S and G and p₃ < 1/40] + (39/40)^4096 < .020 · 2^−136.

The bound also accommodates actual first-passing choices through L2. This is a written calculation with [integer checks](leafprice.py), using the earlier checks in the linked notes. There is no estimate here on the mass failing G. In particular a poor rank test at the beginning cannot be charged using uniformity on its complement. The new part is to integrate the *whole* conditional rejection price against setup at the actual earlier leaf before integrating the paired response. No base score on the observed images, low or middle criterion, translated radius or actual proposal is left on G.

## Earlier observations and donor test

Use the affine observation order of [images](../images.md) with the true shared tape and fixed earlier coins. The following concrete tree suffices. Read T₀, the root upper product with z₀, the first 32 big slots, D₀ and B₀ as in [suffix](suffix.md). Use complete formal products for D and B, ignoring the padded final zero. This fixes X₁. On passage read the first 65 T₁ products, D₁, the first two formal B₁ slices and the actual A₁ quotient. In [Stock.outerProduct](../StockFold.lean) the first two slices end at T₁ index 55. [Stock.aQuotient](../StockFold.lean) is linear on this leaf because the mask and z₁ are fixed and T₁ is linear. Both compression layers use only the recorded prefix once the formal products are known.

Require the 45 remaining T₁ products to have scalar rank 45·2048 on the remaining directions. Read them. Now the multipliers of the two late B₁ slices are fixed. Require their combined rank to be 2·511 on the remaining directions and read them. This fixes all X₂, using [Stock.foldParts](../StockFold.lean). All rank tests are before the readings tested. These two tests are part of G. No rank of any earlier reading is required.

For an upper bound that subsequently uses only the paired low and middle energies at fixed masks, first replace the last B₁ values by independent uniforms on the passing leaves, then drop their test by nonnegativity. The other X₂ entries outside [24128,29888) are fixed once these values and the earlier readings are fixed. Thus the 45 products can be integrated freely in the upper bound at density η^(45·2048)<1.01 on the radix-16 grid, η=2³²/(2³²−99). This order is essential because the late B₁ rank test can read the 45 products. The actual analysis reaches this step only after removing all other tests reading donor values. In particular the final image rank test is not retained through these integrations.

## The remaining part of G

At this leaf each T₂ field word is an affine function of the remaining tape. Use the 64 tiles of [coverprice](coverprice.md), each holding n=4 images for 10≤z<30 and n=5 elsewhere. Choose one of the following pairs (m,h).

    (7,2200)   (5,2550)   (3,2800)   (1,2950)

Partition the tiles into at most m groups. In each tile retain any subset of its scalar image readings. In each group the combined retained projection must have full scalar rank on the remaining setup directions. This is one joint test in a group and separate tests across groups. All choices below must be fixed by the leaf, with deterministic tie breaking. No independence between groups is required.

For tile z, designate a subset of whole images as omitted and do not retain their words. Let k be the number so designated. For each physical column j let dⱼ bound the energy of the designated products, plus the energy of the unretained scalar digits in the other products. Use any deterministic bound on the entire leaf. For example, each scalar in the latter list costs at most 64 times its weight from [images](../images.md), namely 1 or 2. Constant affine words can use their actual digits. Identically zero images cost zero.

Use a spectral charge aⱼ=0 when some list of n′=3,4,5 whole images in that tile has scalar rank ≥128n′−15(n′−3) on the leaf, whether retained or not. Otherwise use aⱼ=6000. This is a separate marginal rank check.

Take the [tilegram](tilegram.md) high ceiling Hⱼ for the singleton physical destination j. Let eⱼ=0 outside opening columns. For z<30, if the actual X₂ row passes the 40-word certificate of [coverprice](coverprice.md), take eⱼ=0. A zero row can take eⱼ=−5200. Any other row can take eⱼ=9150. More generally a deterministic row opening upper bound vⱼ at every endpoint permits eⱼ=50 ceil(vⱼ/50)−5200.

Complete G by requiring, at every physical column of the tile,

    Hⱼ + dⱼ + aⱼ + eⱼ − 3000 k ≤ h.

For instance if all 300 products pass the indicated projections, all openings are certified or zero and every Hⱼ≤2200, seven groups suffice. With one group and all Hⱼ≤2100 one can lose six words of weight two per tile, still retaining at least four images up to the allowed spectral rank loss. The pre-mask test is a sufficient event only. The rank and opening certificates are not asserted to hold for arbitrary histories.

## Removing the images and the opening

Work at a fixed earlier leaf passing G and an independent prospective L2 mask and point. On passage use the true high plane. Outside a joint charge 512·2⁻¹⁶¹ its energy is at most Hⱼ for every j by [tilegram](tilegram.md). The opening argument in [coverprice](coverprice.md) gives pairs (sⱼ,uⱼ) in the options of coverprice.cover, with Σ sⱼ≤B=7460000 in each opening tile and

    ceil(Oⱼ/50) ≤ uⱼ + eⱼ/50.

The first option is (0,104), which verifies both deterministic choices. The common exception costs at most 30(144·81²/q⁸ + 24·10! η⁴⁰·2⁻¹⁷⁵). These are unconditional exclusions before any exponential comparison. The [spectrum3](../l3/spectrum3.md) event at the chosen lists costs at most 1.001·2⁻¹⁴⁸ in total. At columns without the rank witness use the unconditional table U of [tiles](../l3/tiles.md). With the conditional [pair price](../l3/pairprice.md) C in real units, leafprice.py checks U(i) ≤ C(i+120)+.00005 for every index, with prices saturated at 512. This explains aⱼ.

Enlarge only the probability calculation. Put independent full-grid words at missing scalar positions of the undesignated products. Replace each designated image by independent grid words conditioned on all eight plane energies being at least 3000. The rejected one-plane mass is below 2⁻¹⁷. Each group now has its completed marginal dominated by 1.03 times the independent digit grid, since η^(128·300) (1−2⁻¹⁷)^−2400 <1.03. The conditioning lower bound uses the independence of the eight digit planes on the grid. No conditioning is imposed on the actual setup. Write Xⱼ for completed energy in a column. Its true image energy is at most Xⱼ+dⱼ−3000k. Charge at most 1.03·512·2⁻¹⁶⁰ for any Xⱼ exceeding quantile(n). This is a valid simultaneous inequality in the enlargement.

Let Lⱼ and Mⱼ be the paired energies indexed in the cyclic order of [scorewide](scorewide.md), so the actual physical j receives Lⱼ+Mⱼ₋₁. Write

    yⱼ = ceil((Lⱼ+Mⱼ₋₁)/50) + 5·1{80≤j<272} + ceil(h/50).

Use uⱼ=0 where there is no opening. On S with p₃<1/40 outside the exclusions, monotonicity, the physical layout and the last inequality of G imply

    Σ C(ceil(Xⱼ/50)+yⱼ+uⱼ) > 512·.97495.

At mask grade b use tilt β from the checker. Keep the cutoff indicators. At fixed X₂, mask and point apply Hölder on the m groups with equal weights, including empty groups. Each expectation uses just one group. The grid factorizes over its columns, even for eight digits of one word. Thus the conditional bound is

    1.03 · 2^(−β·512·.97495 + β Σ Dₙ(yⱼ+uⱼ)),
    Dₙ(y) = (βm)^−1 log₂ E_grid[1{X≤quantile(n)} 2^(βm C(ceil(X/50)+y))].

In particular the tail of the setup contribution is paid at the *actual* response arguments. No separate cut on the sum of an image surrogate was taken. For the opening tiles use a common c≥0 per tile, equal to p/100 or q/100 from the schedule for n=5 or 4 respectively, and replace the eight terms by the sum of

    Vₙ(y) = c/8 + max_(s,u) [ Dₙ(y+u) − c s/B ].

This increases the sum by the budget inequality. Elsewhere use V₅=D₅. The resulting upper expression no longer reads the point or any T₂, nor the assignment of products to groups. Drop the point, the high and opening tests and the additional image tests. The four possible pairs (m,h) are priced separately when dropping the selector. Drop the passing indicator, using ordinary radix residues for the two lower planes. Make the two donor integrations stated above.

## Two incident factors per independent block

Use [mixedpair](mixedpair.md) on the donor grid. For p=171j mod 512 use rows 24 through 28 at both p and p+512. Also use row 29 at p when p<192 and row 23 at p+512 otherwise. Freeze the remaining cells. All boundaries are multiples of eight cells from the start of the donor strip. Hence the 512 blocks so chosen are independent. One block supplies Lⱼ and Mⱼ, with dependence allowed within the block.

For each cyclic start a omit the single factor at j=a, raising retained factors to 512/511. Average these 512 products geometrically under Hölder. At a fixed cut integrate blocks in cyclic order from a. Each retained factor first encounters its middle block, then its low block. Give these incidences Hölder weights Pₘ=.84 and Pₗ=.16, inserting a unit factor when needed. This is the cyclic argument of [scorewide](scorewide.md) with the high plane already removed, so only one cut factor is omitted. A single log₂ price, including its frequency of retention, is bounded by

    (511/512) Pₗ log₂ E_L [(E_M 2^(β·512/(511 Pₘ) Vₙ(y)))^(Pₘ/Pₗ)].

For clarity the two displayed marginal integrations are on independent blocks. The translations are arbitrary after freezing the other cells and masks. Use [packed](packed.md) for the two middle sides, with the five and six row parameters of [maskgrade](maskgrade.md). The spline from lag.knots majorizes the rounded exponential on the entire domain with the height already shifted, since 2·28672/50+5<1444. It is a nonnegative combination of a constant, a linear function and squared positive parts. Apply the stacked comparison to each side, at any fixed value of the other side and of the low energy. Upward rounding of the summed atoms and weights preserves this bound. The resulting function of the low energy is increasing convex before numerical rounding, also after the power Pₘ/Pₗ≥1. Thus [mixedpair](mixedpair.md) applies its parity law of total count 2⁹²⁸, rounding the low argument up only at this last step. The checker uses the integer exponential and reciprocal logarithm inequalities from [scorewide](scorewide.md) and checks the needed dimensions and monotonicity.

The four column multiplicities are 80, 160, 32 and 240. Subtract their log prices from β·512·.97495. For the first passing grade b following b₀ use mask mass ≤min(1,15·2⁻ᵇ⁰) by packed, with b₀=0 at the start. Sum the four schedules, multiplying by the donor and completed-grid densities. Count the common overlap 64·2⁻¹⁵¹ and residual 15·2⁻¹⁵⁰ once. The script also allows the factor 1.01 from [first passing](../../carry/argument.md) on the full result before adding the retry term. This bounds the fresh law and the selected law without a nonce union. It does not bound the complement of G or conclude [Stock.draw_bound](../DrawLaw.lean).

Run with assertions enabled and original/universal on PYTHONPATH. The checker imports lag before other modules to obtain the same l3, terminal and rank paths.
