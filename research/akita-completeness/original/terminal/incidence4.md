# Joint spectral price for the L4 estimate

Use dualcert.md with its comparisons and notation. The following version imposes no hard matrix cutoff. It reduces the problem to the incidence of a scalar function of the actual earlier matrix, without a further integration over L3 proposals. The exterior law must still come from the specified earlier comparisons. Run python3 -B incidence4.py after dualcert.py.

On an exterior let η≥1 be any number such that G/η meets the applicable matrix table. It always exists. For example use a two-dimensional leading invariant subspace, normalize L by √η and H by η. Take the maximum of 1 and the ratios of actual to allowed values in the table, using square roots of ratios for the three quadratic tests V,k,d. Use the **fixed** λ in the right-hand sides. One may minimize over allowable decompositions.

Use δ≥0 for an allowed excess of U+C₃ over its reference in Four and Full. Take δ measurable on the exterior before the point. Test U+C₃≤reference+δ on the reached histories. In Four only, δ may also depend on that point. In Full with the earlier donor use δ=0 and the existing test C₃≤0. All are original-law intersection tests.

The new sufficient earlier inequality for each version is

    E[1_D W η^p exp(.000108δ)] ≤ exp(b),
    (p,b)=(158,1), (159,4), (147,3)

in order Four, Full, Full with earlier donor. One index p=160 also suffices throughout. D may include earlier tests already permitted in that version, with no mask dependence. W=1 under the stated comparisons. More generally W is a multiplicative price for comparison to the specified conditional grid, known on the frozen exterior and independent of the L3 masks and point. For W=1, or with the additional conditional cap justified below, the moment in this display can conservatively be clipped, replacing the integrand after 1_D by min(exp(110),W η^p exp(.000108δ)). The earlier law is the subprobability of the exterior with its comparison binary data. This criterion does not establish the needed inequality for arbitrary requests.

One allowed W is q^d for prime q=4294967197 if the projection onto the designated T₂ words, conditional on the other readings, has scalar rank deficit d measured before its outputs are exposed. Uniformity on a translate of a subspace of codimension d gives exactly that domination relative to the full field grid. The same binary comparison must then hold or be separately paid. An auxiliary rank price depending on the resampled T₂ values cannot be projected outside this integral unless it has an exterior upper bound. The prospective support and exceptional endpoint exclusions are always charged on the original law **before** using this density. For the earlier donor version the high-U and affine-test failures are likewise charged separately as in tilted4.md. No candidate table or setup is resampled on the original experiment.

## Reason

At a fixed exterior let

    f(g)=min(41, minⱼ exp(−Rⱼ+tⱼ(g−603))),    g≥0,

where Rⱼ,tⱼ use rate() before the millionth rounding in proof(). All relevant later probabilities at fixed prospective mask are bounded by this function at g=xᵀGx, times W exp(.000108δ). The constant cap uses the selection factor with the grid densities. Another way to see the cap is to use it on the same dominated reference event immediately before the Chernoff bound. The event indicator has then been bounded by one even when earlier comparisons sample impossible actual leaves.

The logarithm of f(exp y) is nondecreasing with derivative ≤p wherever it exists. Indeed on a nonconstant active piece it has derivative tⱼg. Comparison with the preceding slope in increasing order of t gives

    tⱼg ≤ tⱼ(603+(Rⱼ−Rⱼ₋₁)/(tⱼ−tⱼ₋₁)).

Use t₀=0 and R₀=−4 at the first piece since log 41≤4. The checked maxima are below 157.07, 158.62 and 146.92. A finite minimum of smooth functions is locally Lipschitz, so integration gives f(ηg)≤η^p f(g), including zero by continuity.

By dualcert.md the prospective average of f(xᵀGx/η) is bounded by the certified main term m of that version. Thus at each exterior the true price is at most m W exp(.000108δ) η^p. It is also at most 41 W by domination, or 41 without W on the original conditional event **if that exterior is itself sampled on the original law**. When W=1 the clip at exp(110) is therefore immediate using a deliberately larger main price m′=max(m,41 exp(−110)). For general W applying a clip requires the latter original-law exterior comparison. In particular if the binary data are artificial, the unconditional claim with W uses **no clip** unless the remaining conditional comparison on the original event has this separately justified cap. In all cases replacing m by m′ preserves the final inequality because 41 exp(−110+b) and the applicable exception bound together cost less than exp(−92). Average and use the spare factors in dualcert.py.
