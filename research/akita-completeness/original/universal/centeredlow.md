# Subtracting the uniform second moment before powering

**What this removes.** In the [L3 base and middle criterion](spectralbase.md), five early and four late rows per cohort suffice in place of the full counts at the same B=.370 and R=1092. More generally the bounds below give a low-plane charge for each individual root proposal. They require no native surjectivity, joint rank of the early rows, or independence between cohorts. The actual pre-mask and middle tail remains open.

Use the fresh law before the L2 endpoint. Fix any request and any passing root proposal. Count nonzero prescribed rows t<65 of X₁ and late rows 65≤t≤108 containing at least one entire active native packet, separately by residue t mod 8. Use [weightedlow](weightedlow.md) with the same physical weights and parts. On each part one can choose the eligible pair of counts from that root, before observing the setup. The full line uses the counts printed in weightedlow. Other lines use at least the indicated numbers in every residue.

| Counts | Upper bound d on P(D′−9632) | Allowed R for B≤.370 |
|---|---:|---:|
| Full | .234740 | 1441 |
| 7+5 | .247858 | 1375 |
| 6+5 | .263971 | 1297 |
| 5+5 | .283906 | 1203 |
| 5+4 | .306475 | 1101 |
| 4+4 | .333762 | 983 |
| 4+3 | .406940 | 687 |
| 3+3 | .483702 | 404 |
| 7+2 | .345661 | 933 |

The joint price for the low estimate is below .009·2⁻¹³⁶ on the fresh law. The same .971·2⁻¹³⁶ allowance as in spectralbase then applies to the remaining joint failure with S. This allowance must include passing roots outside the chosen lines unless covered by another charged exclusion. Using mixed parts also works with the resulting d and the actual radical inequality. This statement gives no bound on the mass of roots meeting any particular count condition beyond the ones already available in [orbits](orbits.md).

## Fourier comparison

On one part put

    W = Σₚ w_{3p mod 512} (2Dₚ−9632)²,
    μ = 629408 Σₚ w_{3p mod 512}.

In the additive group of all prospective scalar coordinates modulo 16 translate each coordinate by 8 as in [dyadic](dyadic.md). Each centered doubled square digit has nonnegative Fourier coefficients after translation. Products therefore do too, including the squares of the centered cell sums in W. At zero frequency W has coefficient exactly μ. Indeed the independent uniform digit squares have mean 21.5 and doubled variance factor E[(2x²−43)²]=1513, and the weight-square sum in a cell is 32+96·4=416. This calculation is on the full finite group and does not assert uniformity of the actual output.

Consequently W−μ still has nonnegative Fourier coefficients after translation, as does every positive integral power. Use even i so (W−μ)^i is also nonnegative before taking absolute values of frequencies. This permits discarding passage indicators and using the same grid domination as in weightedlow.

For a frequency bin with uncentered masses b₀,…,bᵢ the new mass is

    Σₖ binom(i,k) (−μ)^(i−k) bₖ.

This is an identity for each bin by linearity. It is essential to apply the characteristic bound to the resulting nonnegative mass. Substitution of separate upper bounds into this alternating sum would be invalid. The checker uses the exact subgroup moments and differences before multiplication by the same two-list characteristic price as in weightedlow.

For each chosen part price u the checker verifies 4u>μ and an upper bound (4u−μ)^i 2⁻¹⁴⁶ on the moment before grid density. Markov thus bounds W by 4u with the earlier exception. Summing the nine u and dividing by 256·10⁹ yields d by the same paired-square inequality. The density and root exclusions are unchanged. [centeredlow.py](centeredlow.py) checks the margins and printed bounds using integers and rationals. Floating point chooses the trial prices and exponents only. Run it here with assertions enabled after the linked checks.
