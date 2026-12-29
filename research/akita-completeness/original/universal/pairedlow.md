# Both physical low cells with arbitrarily dependent earlier products

**Which hypothesis disappears?** In [the L3 estimate](spectralbase.md) replace the low-plus-middle test by R alone at the thresholds below and keep the test on B. This removes the requirement to bound the intervening range of R, for example 1728 < R ≤ 2056 at full counts, without imposing joint rank on earlier products. The last two terms still have to be bounded under the original law. This argument does not supply that bound.

Fix the input, ordinary query and passing root before the shared setup. Take [the fresh law](outputlaw.md) through L1 passage and one prospective L2 proposal. Use the actual physical low pair D′ at j=3p mod 512 for p<512, the permutation and weights of [weightedlow](weightedlow.md). Use the exponents in **one** line. On its counts, outside fresh mass below .0079 · 2⁻¹³⁶, P(D′−9632) ≤ d. The R limit uses B≤.370 and the .605 allowance. It also works with any other upper bound .370 on the base proved on the same law.

| Earlier e | Late l | d | R |
|---:|---:|---:|---:|
| 7 | 5 | .129203 | 2056 |
| 6 | 5 | .133983 | 2023 |
| 5 | 5 | .145032 | 1950 |
| 4 | 5 | .162447 | 1841 |
| 3 | 5 | .186806 | 1698 |
| 2 | 5 | .221845 | 1507 |
| 7 | 4 | .139784 | 1985 |
| 6 | 4 | .145032 | 1950 |
| 5 | 4 | .162447 | 1841 |
| 4 | 4 | .182838 | 1721 |
| 3 | 4 | .218206 | 1526 |

## Lists chosen at the root

Split [0,512) at 64,192,320,448. On a part a T₁ image at t in the first cell has companion t+4 in the same mask row. Require l mask rows with 65≤t and t+4<109, both containing a complete active native packet. These are two products each, read across the whole part. The five available pairs all use rows with at least 22 entire packets. In particular the count l=5 holds at 1003 or more active native blocks.

Restrict the earlier list to 0≤t and t+4<65. Require e nonzero **fixed multipliers on each side** on this list. Pair any two-sided rows first. Among the remaining rows combine a left-only row with a right-only row to make a group. The other entries of such a group are zero, so in each of e disjoint groups exactly one mask acts on a nonzero earlier product on each side. A group has at most two nonzero readings. For the full line it suffices to have t=0,…,59 all active. This holds for all native slots nonzero up to the [root exception](orbits.md) of 60 · 2⁻¹⁵⁸ on fresh proposals. Otherwise either verify the counts at the fixed passing root or charge the missing cases separately. No rank or distribution is assumed on a pair of fixed multipliers.

For every combination of a late row and earlier group use [the two additional fixed readings](threeanchors.md) at phase 4·256 mod 11 = 1. The late pair has the independent grid upper comparison retaining the original joint law of the two earlier readings. At most nine lists per late pair are needed, even if making all choices once for the best counts before setup. Indeed there are at most nine earlier groups per part and the same late pair cannot occur in different parts. The common mass deleted is below 9 · 2⁻¹⁶⁸. The individual earlier field marginals are uniform by [marginal](marginal.md). Both may be the very same random variable.

## Paired square

In the [orthogonal argument](ortholow.md) use a cell of 256 logical digits consisting of two physical cells. At an auxiliary argument z let

    U(z) = Σᵢ wᵢ (2(zᵢ−8)²−43),     zᵢ represented in [0,16),

on **one** physical cell, with weights 1,2,2,2 repeated. Put A=629408. On the part set

    W = Σₚ w_{3p mod 512} (U(zₚ)+U(zₚ₊₅₁₂))²,
    μ = 2A Σₚ w_{3p mod 512},    x = (W−μ)/μ.

At the actual arguments shifted by 8, W is four times the sum of the desired weighted squares. Translation changes no absolute Fourier bound. The polynomial x has zero mean and nonnegative Fourier coefficients by the scalar calculation in [centeredlow](centeredlow.md). Thus xᵏ has nonnegative coefficients too.

At any mode use the minimum valuation across both sides to define j as in [blocklow](blocklow.md). At fixed X₂ take absolute values of the fresh L2 mask characteristics and drop unused rows. Apply arithmetic-geometric mean over the late rows and earlier groups separately. This leaves the absolute late characteristic to power l times the absolute earlier group characteristic to power e. Now drop L1 passage and apply the comparison of the lists. On the two independent late grids the late factor costs

    L(j) = √(P_{l−l%2}(j) P_{l+l%2}(j))

as in [orthodirect](orthodirect.md). The two sides see the same summed mask. Even so, each side's pullback must separately annihilate its packed grid, so the largest j applies. Use one density at the end.

For j≤32 discard the earlier factor. Apply the low matrix bound of [ortholow](ortholow.md) to paired cells. Each parity-class enumerator has twice as many classes of the same sizes. Use 64 and 192 positions at the two scalar weights, still at prices 1, 2⁻¹³, 2⁻²¹ and 2⁻²⁵.

## High frequencies at a dependent pair

Fix one high bin of ortholow with nominal endpoints j₀,J and a degree k from a product of two terms of the polynomial. Write J* for its actual upper endpoint. At J=192,320 the subgroup calculation rounds the endpoint up to 224,352 respectively. All other high endpoints are exact, since 40,48,64 use extra_cell. The lower endpoint can also move upwards, so charging j₀ remains valid. Bound the sum of the coefficients of xᵏ in this bin times the expected absolute earlier characteristic to power e. One bound is simply the whole bin mass, computed by the same consecutive subgroup differences as in ortholow. This uses the covering bin partition there, including coarser subgroups where appropriate. The following second bound applies to even e.

Include all modes in the product annihilator of α^(96+J*) on the two sides. The characteristic to the even power is nonnegative, so this enlargement is valid. By symmetry of signs that power is the characteristic of the earlier pair acted on by a sum of e masks. In a group made from two rows use separate sums on the two sides. Projecting the Fourier series is equivalent to adding independent uniforms in that subgroup. Thus the enlarged sum equals E xᵏ at these auxiliary unshifted arguments.

For the two sides define T and T′ by taking 4 Σ w U² / μ on the respective side. Pointwise x+1 ≤ (T+T′)/2. By monotonicity and convexity of the positive part to power k for k≥1,

    xᵏ ≤ [ (T−1)ᵏ + (T′−1)ᵏ ]/2 + 1.

For even k use the extra one when x<0. For odd k use (T−1)₊ᵏ ≤ 1+(T−1)ᵏ. For k=0 take the same upper bound. Thus **only one-side marginals** are needed for this bound. For each, 1+(T−1)ᵏ is nonnegative, so one field-to-grid enlargement suffices. The auxiliary polynomial T−1 has constant term one and nonnegative Fourier coefficients, and all powers have nonnegative spectrum.

Write m(a) for E(T−1)ᵏ on independent cells of the subgroup at cutoff a of [blocklow](blocklow.md). The diagonal table uses the ordinary subgroup calculation at every cutoff, rounding a=64,192,320 to a*=96,224,352 and taking a*=a elsewhere. Thus m(a) already uses the exponent 96+a*. For a given mask sum with valuation v the actual marginal on the grid after projection contains α^(96+min(v,J*)) in each cell. It is uniform on its subgroup. By the nonnegative spectrum its expectation of (T−1)ᵏ is bounded by m(a) for a≥min(v,J), since then a*≥min(v,J*). Along the increasing cutoffs m is nondecreasing. Thus for each side use

    1 + m(0) + Σ_{a>0} P_e(previous(a)+1) (m(a)−m(previous(a))),

stopping at the first cutoff at least J. Each increment is needed only if v is **strictly larger than the previous cutoff**. This bound includes the possibility of coincident earlier readings.

For odd e apply Cauchy to the nonnegative coefficient-weighted sum, using the two bounds at e−1 and e+1 separately after taking minima with the whole bin mass. Multiply by the late price at the start of the bin and add over bins.

## Reproduction

Use the `paired_low` and `ortho_low` sections of [replay](../replay.py) after the [phase comparison](threeanchors.md). [pairedlow.py](pairedlow.py) implements the formulas with integer or rational inequalities. The polynomial construction is that of ortholow with precision 1400 in place of 1280. The paired square is at most 38080² < 2³¹. The rounding proof there applies with (K+1)·2^(31K)·2^570 < 2^1400 and at most 2²⁵⁶ binary modes per paired cell. The remaining rounding steps are unchanged. For the Cauchy upper square root, round outward at 320 fractional bits. Use the tangent argument there and divide the sum of the five thresholds by 512 · 10⁹. There is no factor two for separating the pair. The field density (2³²/(2³²−99))^6144 < 1.001 covers the late pair and one earlier side. Therefore the fresh price in units of 2⁻¹³⁶ is at most

    1.001 · 2⁻⁷ + 60 · 2⁻²² + 9 · 2⁻³² < .0079.

This allows conditioning on the chosen passing root proposal for the subsequent bounds and integrating the root exception on the original fresh proposal. The other exclusions are common to the whole nonnegative tangent test.
