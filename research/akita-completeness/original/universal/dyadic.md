# First digit of the realized response with shared parity

Use the [same real L2 proposal and physical cohorts](mask.md), including the two separate halves of the wrap. Write Dₚ for the weighted first-digit energy. On n cells the three columns bound respectively

    mean Dₚ,     (mean |Dₚ−4816|²)^(1/2),     (mean |Dₚ−4816|⁴)^(1/4).

Each bound costs 1.01²·2⁻¹⁴⁸ plus the exclusions needed to get the [raw comparisons](marginal.md). This is a written proof with an [integer checker](dyadic.py) that prints the first entry **minus 4816** and each moment order. It is about the original protocol.

* A single number m uses m distinct indices with full individual marginals. The dependence among their raw products can be arbitrary.
* a+b requires all cross pairs as in [bipartite](bipartite.md). In particular 7+5 works in all cohorts for every ordinary query and **all native entries nonzero at any rank**. All 27 estimates together then cost below 2⁻¹⁴³ with the earlier exceptions included by the same union calculation.
* m×d uses m disjoint groups, each admitting the d-product comparison in [mask](mask.md).

| Indices | Mean 128 | RMS 128 | Fourth 128 | Mean 64 | RMS 64 | Fourth 64 |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 9709 | 5970 | 6275 | 10040 | 6023 | 6449 |
| 6 | 7678 | 4024 | 4496 | 7999 | 4073 | 4669 |
| 8 | 6954 | 3208 | 3712 | 7278 | 3326 | 3954 |
| 10 | 6612 | 2781 | 3356 | 6900 | 2887 | 3637 |
| 12 | 6380 | 2526 | 3129 | 6643 | 2631 | 3346 |
| 2+2 | 6428 | 2593 | 3149 | 6739 | 2686 | 3449 |
| 4+4 | 5748 | 1660 | 2350 | 5989 | 1756 | 2619 |
| 6+6 | 5575 | 1374 | 2110 | 5799 | 1479 | 2413 |
| 7+5 | 5644 | 1488 | 2204 | 5874 | 1595 | 2491 |
| 7+6 | 5574 | 1371 | 2110 | 5798 | 1477 | 2413 |
| 8+5 | 5595 | 1402 | 2134 | 5818 | 1505 | 2435 |
| 8+6 | 5538 | 1301 | 2063 | 5753 | 1410 | 2376 |
| 2×4 | 5445 | 1135 | 1959 | 5652 | 1247 | 2289 |
| 2×5 | 5370 | 980 | 1922 | 5577 | 1107 | 2275 |
| 2×6 | 5340 | 900 | 1922 | 5548 | 1041 | 2275 |
| 4×3 | 5437 | 1121 | 1953 | 5644 | 1235 | 2284 |

## Keep the intermediate subgroups

Apply the [Fourier comparison](bipartite.md) to (Σₚ (2Dₚ−9632)^j)^i for j in {1,2,4} and ij even. The translated single-coordinate test is 2(x−8)²−43 on residues x=0,…,15. It has nonnegative Fourier spectrum. The comparison leaves independent auxiliary grids, with one independent sum of masks per grid shared across its n cells. The list of mask counts is (m), (a,b) or d copies of m. Use the two even lists rounded down and up in the cross case.

Write R=(ℤ/16)[X]/(X¹²⁸+1) and α=X+1. If v is the minimum α valuation of the mask sums, the independent cell images contain α^(96+v)R by [valuation](valuation.md). For each power of two h≤8 and each ℓ dividing 128 consider the subgroup of multiples of h whose quotients by h have equal parity at positions with the same index modulo 128/ℓ. This subgroup is

    α^(128 log₂ h + 128 − 128/ℓ)R.

Indeed α¹²⁸ is twice a unit and the subgroup contains 2hR. Modulo two the multiples of α^(128−s), s=128/ℓ, are exactly the period-s vectors, by expanding (1+X¹²⁸)/(1+Xˢ). For h=16 use the zero subgroup. In the following bins the exponent at (h,ℓ) is at least 96+v up to the next lower threshold. Use the zero subgroup unconditionally at the last threshold.

    lower v    0  16  24   28  31  32  64  128 144 160 192 256 272 288 320 384
    h          1   1   1    1   2   2   2    2   4   4   4   4   8   8   8  16
    ℓ          8  16  32  128   1   2   4    8   1   2   4   8   1   2   4   1

Averaging the translated test over a contained subgroup only increases its expectation. Compute a cell's moments by first choosing an independent fair bit per residue class, then drawing the quotients independently with that parity. When ℓ≤32 the class has a single weight because 4 divides its spacing. For ℓ=128 one bit applies to 32 single and 96 double weights. Ordinary binomial convolution gives the moments of their sum. Select every j-th moment and convolve over n cells. For h=16 every translated term before weighting is 85.

## Mass at each threshold

Use the upper bound on the entire upper tail at each lower endpoint. Multiply the bounds for the separate mask sums. For one sum of m masks the probability that it vanishes modulo αʳ is the average of the m-th powers of the original real mask characteristic on this quotient. For even m it decreases with m since the characteristic is in [−1,1]. It also decreases with r by inclusion. Thus smaller even m and lower thresholds can always be used for an upper bound. The bits in the checker are rounded down individually.

For r=128a+s with s=16,32,64,128 use [valuation.py](valuation.py) with s classes, stride 128/s. The [count](valuation.md) is identical with that substitution since αˢ modulo two is 1+Xˢ. For two masks use the exact probabilities 2⁻⁹⁸ at r=128 and 2⁻¹²⁹ from r=256 on.

At s=24,28,31 put b=32−s. Modulo two first sum the taps in each residue class modulo 32. On these 32 entries the obstruction is the quotient by αˢ. Its dual consists of the vectors of even parity in each residue class modulo b. Indeed the multiples of αˢ are the period-b vectors by the same polynomial identity. Every dual character on the 128 taps is repeated four times. Thus its sign count is 4i with multiplicity

    [zⁱ] (Σ_{j even} binom(32/b,j) zʲ)^b.

Use these counts in the full-shell numerator with the original denominator as in [valuation.py](valuation.py).

For each even list add the bin moments times their mass bounds. Call the two results Aᵢ and Bᵢ, equal for an even original list. Markov and the Cauchy step of bipartite prove the assertions at any u satisfying

    2²⁹⁶ Aᵢ Bᵢ ≤ (n (2u)^j)^(2i).

The checker verifies this inequality again at the returned pair. Add 4816 for the first column of each length. Use [columns](../columns.md) when combining with any other plane. This step alone gives no information on middle or high digits.
