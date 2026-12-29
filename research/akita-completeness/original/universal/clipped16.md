# Clipping the radix-16 Fourier maximum

For a field word x and eight independent uniform field frequencies ξ let f(ξ) be the largest absolute normalized Fourier coefficient of the phase

    x ↦ exp(2πi ξ·digits(x)/q)

using the eight original balanced radix-16 digits. Use q=2³²−99. Then

    E max(f²,1/12) < .15461.

The proof gives upper bounds C(t) on E max(f²,t) also at larger t. Run [clipped16.py](clipped16.py). This estimate is on the supremum over all scalar modulations, with the actual field normalization.

## An excess integral on independent digits

As in [twohalf](twohalf.md), write η=2³²/q and δ=η−1. Put D(x)=|sin(16πx)/(16 sin(πx))|, with value one at integers. Extend the scalar sum to all eight-digit strings, counting at most 99 omitted strings. Thus

    f ≤ η √M + δ,   M=maxₐ ∏_{j=0}^7 D((ξⱼ−16ʲa)/q)².

For each shift separately the arguments are independent uniform points on the q-grid. Write Z for that product at one shift. For t≥1/12, summing **only the excess above t** gives

    E max(f²,t) ≤ η² (t+q E[(Z−t)₊]) + 2ηδ + δ².

No independence across shifts is needed.

## Integer upper check

A single factor of D² at distance at least 1/16 from an integer is below 1/12. For distances through 1/14 use numerator ≤π/7 and denominator ≥16 sin(π/16). For larger distances through 1/2 use numerator ≤1 and denominator ≥16 sin(π/14). The checker uses lower Taylor bounds on sine and the rational π bounds from the alternating series for 16 atan(1/5)−4 atan(1/239).

On [0,1/16] the ratio D decreases. This follows by pairing the sixteen centered unit phases into cosines of positive arguments below π, or by differentiation of that sum. Use 16384 equal bins on this interval and their reflections, pricing a bin pair by at most 2 ceil(q/(16·16384)) grid points. At the left endpoint i/(16·16384) use the sine Taylor upper polynomial through power nine at (355/113)min(i,16384−i)/16384 for the numerator. To justify the endpoint bound even at the midpoint, the upper polynomial increases throughout [0,355/226]. Its derivative is decreasing there since its second derivative is negative for positive arguments by alternating terms, and its derivative at 355/226 is positive by direct rational substitution. The denominator uses the lower polynomial through power three at (333/106)i/(16·16384).

Put ρ=2047/2048. Record each digit bound on D² rounded up to a power ρʲ, using a downward recurrence in units of 2⁻⁶⁰ to certify the chosen power. Drop powers with exponent at least 5200 since ρ⁵²⁰⁰<1/12. Eight-fold convolution of the grid point counts, truncated at 5200, gives upper counts by total exponent. Base 2²⁵⁶ packing works since the eighth power of the total initial count is below the base. For the final excess round powers upward by recurrence and divide the weighted sum by q⁷ to account for both the grid and the q shifts.
