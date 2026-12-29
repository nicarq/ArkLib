# The lower N₅ tests with a dependent D₀

For the early field at L3, this removes the independence test on D₀ from the exceptional-endpoint part of the [13,000 estimate](depair.md).

Use the two retained hypotheses of [dshift](dshift.md) for the same fixed input, ordinary query and returned root proposal. In the exceptional-endpoint part of [divisor](divisor.md), replace the four lower tests on M=max N₅ by the following bounds on the prospective L2 marginal. They include prior comparison prices and do not include L2 stopping.

| M greater than | 10,000 | 11,000 | 12,000 | 13,000 |
|---|---:|---:|---:|---:|
| Lower bound on −log₂ mass | 11 | 17.75 | 24 | 31 |

Run [decurve.py](decurve.py) after [ncurve](ncurve.md) and its prerequisites, using universal, terminal and l3 on PYTHONPATH. The following changes to that argument remove independence of D₀ from T at fixed prefix for these tests.

## Earlier readings

Use [near](near.md) with j=e=a=0 and L≤2558 for the full 45-product substitution including the upper A₁ and both late formal B₁ readings. Use its B₀ substitution at fixed P₀,T,D₀,A₀. In the clean-cell estimates of [nfixed](nfixed.md) and ncurve retain P₀ and substituted B₀, dropping the observation of D₀ along with A₀. Then T has its independent field marginal. The separate rank test below is made before dropping the needed readings.

For the upper D₁ at k in [416,432), the same directions on big slots [132,218) preserve F and now impose the complete formal sums of nearjoint test 2. Extend through slot 640 and above to preserve the three root readings, then restore B₀ by near on [256,1408), preserving P₀,T,D₀,A₀. The kernel on the original 86 slots depends only on fixed multipliers, and preserves the first 32 slots. The shortening argument of ncurve now gives rank at least

    (21·2048−2558)d/256 ≥ 158d

on the final d positions in each chunk. The rank test itself uses only the 43 interior openings, measured on their marginal via the interior grid comparison. The sum of q^(d−1)·2^(−4·158d) over d=1,…,255 is below 2⁻⁶³¹ before the opening exposure costs. This fits the same additive allowance. Thus one may substitute the required upper D₁ on the indicated marginal as in ncurve. No simultaneous variation of early B₁ or compression entries is needed there.

The early B₁ comparison of [nedge](nedge.md) is on the unrestricted P₀ marginal with individual F readings as before. The consistency estimate there allows the opening of row 109 to be an arbitrary function of the varied letters independent of the selected 40 masks. D₀ adds dependence of exactly that permitted kind. The independent interior O₁ exposure of [nopen.py](nopen.py) avoids all 24 source columns and uses only T after dropping the observations above. It preserves the clean sources described below, the prefix and the L1 endpoint. All earlier additive and density allowances of ncurve still apply.

## The response prices

In addition to [129,141) call 151,152 and [184,195) except 191 affected. These cover all D₀ occurrences by dshift. Each k has eight cells per plane and at most two affected cells per plane. Write their counts as b₀,b₁,b₂ in low to high order. All other shifts are fixed in the clean calculation. For each affected high omit the entire contribution of raw row 109 and charge its rounding deterministically as before. The squared Fourier shift of ncurve is now bounded by

    114² ((8−b₂)·38² + b₂·260²) / 256²,

so one may use 2291, 15410, 28530 respectively. The physical error before packing has norm at most 25 by using 128 in place of 114² and 136 in place of 38. All centered and inner and outer sign estimates of ncurve still hold. Omitting more terms on the indicated columns does not increase their proxies.

On the affected low and middle use [the omitted-part calculation](rawlinear.md) as in nfixed at every count, including low alone. Each orientation across the selected cells uses at most 4·16=64 sites. Their tapped positions are distinct by the separate source columns and stride residues. Thus the same replica Hölder exponent 64 and the same attenuation factors apply. As before, one discards all shifts through row 109 by absolute values after integrating the inner masks and before averaging T, so no conditional law given the affected quotients is used. At spectral denominator a this costs

    b₀ (grid(a,m,8)+.01) + b₁ mid(a,m,8,1.51).

Count 8−b₀ ordinary lows and 8−b₁ ordinary middles in the clean factor. The checker uses a≥45000 when this split is needed. For the energy calculation alone label exactly two cells on each of these planes affected, adding clean cells if necessary. Their columns are still distinct. Thus use 12 independent grids for the six remaining lows and at most six other grid cells, six clean middles, and twice the old affected energy term. The high energy term uses 25 in place of 22. The same 18-entry F Jensen list and remaining allowances apply.

Use the three positive tests and the endpoint envelope of ncurve unchanged with these new costs. The checker verifies the four mass bounds by summing all 512 columns. In divisor the four base exponents plus the new lower-test credits are still at least 146. For the region above 13,000 the 115 endpoint bits now give 146 in total before the stopped price. Charging the full additional 1.05·2⁻¹⁴⁶ on top of the previous budget suffices.
