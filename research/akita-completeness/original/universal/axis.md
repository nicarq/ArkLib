# A free big sign of one product through six bands

Use the observation order of [twohalf.md](twohalf.md). On any fixed set of at most six bands, if one sign of a middle product in a raw X₂ row varies freely through T, the bands and the other eight products, all the indicated T₂ readings of this row compare jointly to uniforms with variation below **2⁻⁵⁰⁰** per fixed choice. Hold the other sign of this middle product as well. The conditional estimate is averaged on the original law of the retained data. An endpoint with this freedom already gives the same price by the uniform-half collision estimate of [halfspace.md](halfspace.md). The statement does not price failure of the test. Use [axis.py](axis.py), [trace.cpp](trace.cpp) and the earlier checks.

For a middle product, its two visible halves on the sign variation differ by a fixed factor ±ι. Use the trigonometric majorant G and autocorrelation c of twohalf.md. In its frequency calculation the dual W is now fixed and its frequencies consist of pairs (x,±ιx) on each position, with n=1024 positions. Sum both the diagonal and distinct pairs directly. The expected square of the absolute coefficient bound is at most

    q⁻ⁿ (Σₜ c(t)c(ιt))ⁿ.

Indeed there are qⁿ ordered pairs for each difference. Replacing the two G's per word by their independent law for the expectation is justified by the same degree bound. The autocorrelation is even. This holds for every nonzero joint character by the unrestricted key law, with one active band supplying the uniform coefficient on each active ordinary sign.

Put ε=2ηδa₁⁸+δ² in the notation there. Use c(t) ≤ q(η²A(t)+ε), where A is the product of the eight actual correlations of P at offsets 16ʲt/q. We have qη²ΣA(t)≤2²⁰ by twohalf.md. The new check gives

    q² Σ A(t)A(ιt) < 64.

For the proof split the first eight base-16 digits of t/q into two consecutive four-digit numbers x,y. For each x use the product of the four bounds R from twohalf.md, with any missing digits beyond this block maximized separately. Round each R up to a multiple of 2⁻³⁰. Multiply the product by 2¹⁶ and round up to a multiple of 2⁻²². In units of this last step denote the result by L(x). Then qA(t)≤2⁻⁴⁴L(x)L(y). The checker computes all q products of the two bounds for t and ιt, using the verified square root 983270775. Each L is at most 2²³, so the 128-bit sum cannot overflow. The shifted index is always below 2⁶⁴ before division and the modular increment and pair products fit in 64 bits.

Including the ε terms gives Σ c(t)c(ιt)<128 by the rational check. Hence after the at most q⁷⁶⁸ frequencies there are more than 1000 bits left on the square scale. Apply Parseval and Cauchy as before.
