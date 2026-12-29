# Joint tap estimates for the middle term

Use the same unmodified fresh law and notation as [the eight-tap comparison](steppedmiddle.md). For at least 1014 active native blocks, without any condition on their rank, distribution within each block or the ordinary query, the mass of R>1728 is below 2^−2.55. For 1024 active blocks it is below 2^−3.07. Both use the second moment of the centered-square sum. The corresponding norm sums are 10303064444 and 8592343530. Neither estimate requires any prescribed early multiplier to be nonzero.

With the full early counts of steppedmiddle, on at least 1014 active blocks, the mass is below 2^−17.74. As before use the intersection with early coverage or charge the root exception when applicable. The sixth moment has a norm sum of 3216516959. These bounds leave the required joint price of R and B open. Run the following command from the universal directory. It imports the arithmetic routines of steppedmiddle and checks its own inputs.

    python3 -B mixedmiddle.py

The following modifications suffice.

## Longer samples

At each t>0, independently of the realized data, take the smallest upper bound using the direct price or s in {8,16,32} with st≤128. For a sample of s taps group the 128 indices by residue modulo 128/s. Raise each sampled factor to power 128/s instead of 16. Every resulting packed class of size s contains s/4 singletons and 3s/4 other positions. It is closed under the packing pairs, which differ by multiples of 32. The sampling therefore touches at most st logical positions. Use that exponent in the pullback error.

In [the conditional parity estimate](steppedmiddle.md), a class with j marks uses power j·128/s of H. If δ optional taps are missing from that class, take

    (max(D_t(h),D_{2t}(h))^(s/4) D_{2t}(h)^(3s/4−δ))^(1/(jt)).

Count the missing taps for each cylinder and class separately, charging one on the residual cylinders and optionally on terms of small mass. The test classes modulo 128/s now have 32/s classes of unit weight and 96/s of double weight. Within a class take s factors before extracting mark count j. The 27 physical groups and the multiplication by the late error term are unchanged. Use the full late counts even when there is no early comparison. The full counts are automatic since each late packet row has at least eleven whole packets.

## Joining different labels on the direct grid

The stronger estimate for full counts also avoids a loss in the direct label bound at t≥10 and r≥4. Fix one cell with r marks. Fold scalar labels by sign modulo 64 as in [dual](dual.md). Suppose u marks have folded label 1 and v=r−u have other labels. Use the original estimate if either count vanishes.

At one packed position on a direct cylinder the K_q expansion uses the probability weights K̂_q(i). Each available label h contributes A_h(i)=H(2πih/64), and each missing one contributes one. Let D_h be the upper bound used for the average of A_hʳ in steppedmiddle. The original Hölder estimate is the product of D_h^(1/r) over available marks.

Instead use Hölder over all uv ordered choices of one mark of label 1 and one other mark, with exponent uv. In each choice the integrand is A₁ᵘ A_hᵛ, with the same convention for missing marks. Their geometric mean gives the desired product. When both marks are present let J_h upper bound the average of A₁ᵘ A_hᵛ. Relative to the original bound, this pair saves a factor

    min(1, J_h / (D₁^(u/r) D_h^(v/r)))^(1/(uv)).

This is valid for rounded upper values, since both the J_h bound and the separate Hölder bound are available on this very pair. At missing marks use the separate bound. Across the 128 packed positions, each pair sees at least 2n−128 jointly available positions. At most 32 have singleton weight. Write C_q(h) for the displayed factor to power u. For each other mark h one can therefore multiply the original bound over all positions by

    max(C_t(h),C_{2t}(h))^32 C_{2t}(h)^(2n−160).

This is before taking the 1/t power of read-count Hölder. For the cylinder mixture insert the factor to power 1/M inside the sum of cylinder weights for that label, then raise the sum to M/t as in dual. This gives joined(). Use it only on the projected nonconstant masses before adding the error. The calculation applies to each direct factor separately.

## Summing the correction without enumerating the modes

For each marked scalar with degree i≥1 and class count j, the old scalar mass is the sum of the absolute coefficients of Xⁱ times the direct and sampled prices. Normalize the summands by this mass. The fraction p on folded label 1 lies in a common interval [p₀,p₁] computed over all 1≤j≤min(s,r) and 1≤i≤2d−r+1 at moment power d. For each proposed u take a common upper ratio aᵤ between the new and old scalar masses off label 1. Set a₀=1.

Fix the active sites and the power on each. In the auxiliary sum with the old prices, after normalization the number of folded unit labels is a sum U of r independent Bernoulli variables with the above parameters. This statement is just factorization of a finite product of sums, with no independence claim for actual response values. Conditional on any choice of those U marks, the other r−U marks give an upper ratio a_U^(r−U). Its expectation is affine in each Bernoulli parameter separately. Maximize over the corners of the box by trying all r+1 counts at p₁ with the rest at p₀. The resulting factor, capped at one, applies to the entire positive coefficient sum at r marks. This is discount() and endpoint_bound(). The integer root routine rounded_root() raises the numerator and lowers the denominator after a common binary scaling, then calls the checked ceiling root.

The conditional parity term, the separate error with one late-native comparison and the direct bound are combined as in steppedmiddle. The two no-early entries use only the longer samples. No information about native surjectivity, additional radix planes, or later passage is used.
