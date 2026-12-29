# Pricing the actual colex prefix by three slopes

Use exactly the images, individual deficiency tests and high-frequency exclusion of [spectrum.md](spectrum.md). On the same event the 512-column average of [prefix.txt](prefix.txt), at packed energies rounded up to multiples of 50 and in billionths, bounds the probability of a range rejection in a fresh L3 proposal. Cap each column at 512, with 512 beyond the table. Examples follow.

| Column energy | Previous | Three slopes |
|---:|---:|---:|
| 45,000 | .120864457 | .112227248 |
| 51,500 | .483092430 | .455300381 |
| 55,000 | .911037882 | .866027864 |
| 60,000 | 2.003046232 | 1.920458043 |

The largest tabulated energy cap with price at most .975 is 55,650. This prices a given column after its amplitudes are specified. In particular it imposes no rank condition on the native input, and it gives no guarantee that the observed energies or the image tests meet a target.

## Comparing the support polynomial

Keep the paired estimate of [review.md](review.md) where its check succeeds and the [spectrum](spectrum.md) estimate at absolute frequencies at least 40. At each remaining frequency use the tilted single-site transform z of that calculation. Write vₐ for the upward-rounded positive part of |z(a)|−1 and B=max vₐ. For one row and one rotation put xᵢ=v at its i-th magnitude. By the triangle inequality the required absolute transform is bounded by

    R(x) = 2⁻⁹⁸ ∑_{S in prefix} ∏_{i in S} (1+xᵢ).

Use slopes pᵢ equal to r on sites 0…122, b on 123…125, c on 126 and zero on 127. The script chooses rationals 0<c≤b≤r<1 using only the tilt and B. Its variable e is a function of the tilt and has no role as an energy assumption. The site 127 never occurs. For B>0 bound

    R(x) / ∏ᵢ(1+pᵢ xᵢ) ≤ K₁.

The ratio is fractional linear in any single variable with positive denominator, so some vertex of [0,B]¹²⁸ maximizes it. Among vertices with fixed counts of marks xᵢ=B in each class we may put the marks first within each class. Indeed if i<j and only j is marked, the exchange leaves the denominator unchanged. For supports using exactly one of i,j, every support using j can be paired injectively with the earlier support obtained by changing j to i. The paired subtotal stays fixed and unpaired terms increase weakly. This uses the actual colex initial segment even inside the final partially filled cylinder.

[colexratio.py](colexratio.py) checks 124·4·2 vertices. In a cylinder with k positions chosen from n and h forced marks, if f of those n are marked, the coefficient of (1+B)^(h+l) is C(f,l) C(n−f,k−l). The coefficient sum over the full prefix is checked against 2⁹⁸. Horner evaluation rounds upward and denominator powers round downward at scale 10²⁴. The function ratio returns K₁ for one mask. The function logprice takes its twelfth power for twelve masks. [PrefixRatio.bound](../PrefixRatio.lean) proves the reduction to the compressed vertices for a colex initial segment, given the finite vertex inequalities with K equal to 2⁹⁸ K₁. The numerical inequalities are checked separately by the script.

## Averaging the rotations

Write Lₐ for the rounded-up ninth-order alternating polynomial for log(1+r vₐ), with L₀=0 and H=max_{a>0} 256 Lₐ/a². For s=b,c define δₛ=(r−s)/(r(1+s B)), with δᵣ=0, δ₀=1. On 0≤x≤B the difference between the derivatives of log(1+rx) and log(1+sx) is at least δₛ times the first derivative. Integrating gives

    log(1+s vₐ) ≤ (1−δₛ)Lₐ.

Set d=3δ_b+δ_c+1. Across all twelve masks let T be the sum of L at all physical sites and X the sum weighted by the rotation's δ. The product is bounded by K₁¹² exp(T−X). Each magnitude visits every site once over the 128 rotations, so the mean of X is dT/128 and 0≤X≤12dH. The chord of exp(−X) on that interval bounds the rotational average of the product by

    K₁¹² exp(T)(1−γ T),   γ=(1−exp(−12dH))/(1536 H).

If B=0 the product bound is one. Otherwise use γ rounded downward as in the script. The bound is increasing and convex on 0≤T≤768H since (768H+2)γ≤1. In one packed plane there are at most 32·64+48·256=14,336 energy units, by (x+y)²+(x−y)²=2(x²+y²). Thus 12 planes are within this range. At positive total energy V and cap V≤E≤768·256, average the values E Lₐ/a² with weights given by the fraction of V of each magnitude a. This average is E T/V≥T. Jensen yields a price at each magnitude. The weights are common to both thresholds and all frequencies, so maximize over the magnitude only after adding both tails.

## Arithmetic

[prefixprice.py](prefixprice.py) applies the same interpolation, monotone envelope, zero region and unconditional fallback as [table.py](table.py) and [spectrum.md](spectrum.md). It also verifies the padding comparison of [scorewide.img](../universal/scorewide.py) on the new table. The table can therefore be used with that proof's dummy cells after recalculating all charges that depend on the price. Each check uses rational or integer bounds. Run `python3 -B prefixprice.py` to recompute and compare every entry, or supply `--emit PATH` to write a new copy.
