# Applying the larger inner-mask coefficient

Use [leafplane.md](leafplane.md), including its weak lift and all earlier assumptions and exclusions. Apply the following replacements. The exterior moment of that note with these parameters is still an additional hypothesis. On it, the ordinary comparison gives the joint upper bounds exp(−90.90) on p₄<1/200 and exp(−77.84) on 1/200≤p₄<1/40, on the stated p₃≥1/40 submeasure. The optional direct comparison from leafplane.md costs at most a factor two if using both estimates under their respective moment hypotheses. These doubled bounds are still below 2⁻¹³⁰ and 2⁻¹⁰⁸. This is for the unmodified experiment and arbitrary fixed inputs satisfying those hypotheses. The result does not establish the moment or a rank probability.

Run [shellprice.py](shellprice.py) after the checks in [shellcross.md](shellcross.md) and leafplane.md. In the shifted case take μ=.438 and d=μ/64 throughout coherent.md and the subsequent matrix updates. In particular use Q=I−μΠ in the additional image comparison. Split the shifted and unshifted portions of the rare estimate at E=25,400,000 in place of 28,000,000. Keep the original unshifted treatment of the moderate estimate.

## A bound before the donor comparison

Use N=512·224=114688, the projection Π from [coherent.md](coherent.md), and z° obtained by replacing only the original 62 donor products with their logical means. Exclude

    ‖Π(z−z°)‖ > 14√N

at joint cost below 2⁻¹⁶⁰. The difference uses only these donor products and the prospective L3 masks. Earlier comparisons are unnecessary beyond [outerbands.md](../universal/outerbands.md) and its standing exclusion. Sum the selected L3 mask at cost 40 using p₃≥1/40, dropping its admission and any unneeded future restrictions. Use the 62 independent fields there and extend to the full digit grids at density η^(62·128)<2. For fixed masks, the centered projected sum has linear subgaussian proxy v=(85/4)·3844. Indeed the independent radix-16 letters have proxy 85/4, and one donor map has squared norm ≤3844 by the pack bound and the weight-31 mask bound. The 496 columns are separate blocks before projection. Gaussian linearization in two dimensions gives

    E exp(.99 ‖Π(z−z°)‖²/(2v)) ≤ 100.

This proves the exclusion by Markov, independently of whether a B₂ value has a useful distribution at fixed donors.

On the remaining rare paths at E≤25,400,000, use [shellcross.md](shellcross.md) at μ=.438 for the shifted implication of coherent.md. Its stronger bound implies E>25,033,103+d A whenever A>0. Also

    |Th|² ≤ (25400000−25033103)/d + 25400000/4,
    32‖Π h‖ = 4 |Th| ≤ 92√N.

As ‖r‖≤16√N, retain ‖Πz°‖≤122√N. This last restriction uses no actual donor letters at the specified B₂ readings. All cells of Πz° are identical and each has norm ≤122√224. For the coordinate bound, the evaluation vector g of coherent.md satisfies |gᵢ|≤wᵢ. The formula for Π there bounds each absolute entry by 122√224/8. Thus z'=z−μΠz° satisfies the two caps

    |z'ⱼᵢ|≤629,    Σᵢ wᵢ |z'ⱼᵢ| ≤ 224·582.

Both caps hold also without the shift on the other estimates. The Fourier and positive rounding estimates in coherent.md apply with the smaller 629 in place of 805 and B=224·582·31/2. The absolute polynomial expansion using this B is checked separately. Use `raw` with Jbound=582 for both tiers. Retain no restriction on Πz° after the donor estimate. The resulting s,t and hence ε and the M prices use the updated raw coefficient. The opening charges, grade steps, mark rates, T₃ rate upper bounds and signed trace comparisons are unchanged, with the shifted T₃ reductions using the new d.

## Remaining images and prices

For the V comparison of [highplane.md](highplane.md), clip at .292 instead of .25. With the new μ the pointwise Gaussian clipping loss still lies below 10⁻¹². The linear characteristic at the new endpoint has mean modulus ≤.385 by the same collision calculation, and the union with 512 fresh coordinates still costs less than 2⁻¹⁸⁰. No other part of the polynomial or the lower comparison changes. Use the 3234 image coefficient and the same inflation and restoration calculations as in leafplane.md.

Use the table of coherent.md minus 1.8 in every grade other than 8. In grade 8 use 10.7 and 3.3 in the ordinary and higher opening regions, respectively. Add 15 to each shifted budget for the unshifted tests. Keep the conditional exterior moment of leafplane.md with the new parameters, using either its two scalar lines or a single chosen line without the partition fee. Alternatively one can use the additional lines and partition rule of [slopeprice.md](../universal/slopeprice.md). The price for E>25,400,000 in the rare estimate uses the unshifted calculation with the factor exp(−.000054·(25400000−25033103)). The checker sums the costs, including both old 2⁻¹⁴⁰ exclusions and the new donor exclusion.

One diagnostic uses q=14 on the shifted plane and 23 otherwise. Run [shellstats.py](shellstats.py) on a runs directory and pass one or more saved outputs to shellprice.py as in leafplane.md. In the two sets of 63 nonzero records the smallest displayed slack in the arithmetic check was .0318 in the higher grade 8 opening region. These are full-substitution diagnostics with the recorded binary values. They do not test projection ranks, certify numerical matrix rounding or bound probabilities of exterior events.
