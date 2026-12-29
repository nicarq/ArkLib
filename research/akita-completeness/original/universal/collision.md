# Testing the L2 response by agreements between two draws

This eliminates a requirement to estimate the signed [weighted40](weighted40.md) polynomial directly. The replacement is an upper bound on a two-draw statistic with a useful monotonicity property. The pre-mask base tail stays open, as does the new bound. In particular, the calculation does not assert that the response words have high entropy conditional on arbitrary setup data.

Fix the request throughout, including when drawing two copies. Take the d=2 column weights, h=4800 and unrefined base from weighted40, with base limit .490. Use B for passing this limit and require that the mass of first two successes missing B be at most .975·2⁻¹³⁶. Include zero X₂ in B unconditionally and use the padding below. There is no restriction on the rank of the native input in the reduction.

Let z be the prospective L2 integer response modulo 256, N=1024·128 scalar positions. At non-passing prefixes use zero weight, and otherwise weight one, denoted w. Thus the draw includes a fresh setup, first two trials with their points, and a fresh L2 proposal without requiring admission. No shared setup is resampled inside any run. Let L count the matching positions of two independent such draws. For D from the table below require

    C = E[w w′ Σ_{r=0}^D [tʳ] (1+255t)^L (1−t)^(N−L)] ≤ 2^b.

Take the signed coefficients as written. Absolute values inside this expectation can cost a large factor. Use one row, with D the position limit, a a centering parameter and b the allowed exponent.

| D | a | b |
|---:|---:|---:|
| 56 | 109 | 35 |
| 64 | 111 | 74 |
| 72 | 112 | 112 |
| 80 | 113 | 150 |
| 88 | 115 | 187 |
| 96 | 116 | 223 |
| 104 | 118 | 258 |
| 112 | 119 | 293 |
| 120 | 120 | 327 |
| 128 | 122 | 361 |
| 136 | 123 | 394 |
| 144 | 125 | 427 |
| 152 | 126 | 459 |
| 160 | 127 | 491 |
| 168 | 129 | 523 |

## Projection and rank-free comparison

Let u have independent uniform letters in ℤ/256. Use the packed physical Yⱼ, weights wⱼ of 60 or 25 and

    S = Σⱼ wⱼ (2(Yⱼ−19200))²,     A = 4·512·485000000.
    c = floor(a·53721139200/100),    F = ((S−c)/(A−c))^(D/2).

On B, outside the opening and high exclusions, admission at L2 and p₃<1/40 force S>A by the positive-part estimate of weighted40. Zero X₂ cannot cause this failure. F is nonnegative everywhere and at least one above A. As a function of u, F is a sum of terms involving at most D letters each. In the reference law the low and middle digits of a single letter are independent. No digit is used twice. Hence the full column sums are independent, including for physical neighbors. The [integer calculation](collision.py) verifies E S=53721139200 and 2^b E F²≤2⁻²⁸⁶ by binomial convolution. D=48 only permits b=−5 and is omitted from the table.


For two strings x,y call the displayed sum of coefficients K(x,y). Write ρ(y)=E[w K(z,y)]. For any function H which is a sum of terms each involving at most D positions, Eᵤ K(x,u)H(u)=H(x). Indeed the unrestricted product at t=1 is 256ᴺ times the full match indicator. A term containing any extraneous position has mean zero there. This also works for H=K(z,·). It follows that

    Eᵤ ρ² = C,    E[w F(z)]² = (Eᵤ ρ F)² ≤ C Eᵤ F².

Thus C is nonnegative. Equivalently by Fourier orthogonality it is the sum over frequencies supported on at most D positions of squared absolute Fourier coefficients of the weighted law. The price for the good prefixes is now ≤2⁻¹⁴³. Together with the base and the same .004·2⁻¹³⁶ exclusions, this fits [Stock.third_of_moment](../MomentLaw.lean). [MatchLaw.lean](../MatchLaw.lean) proves the projection, comparison and `Match.third_of_matches`, with hypotheses specifying the position span, pointwise charge, exclusions, base, C and reference second moment. It does not prove the arithmetic certificates or instantiate the real-word statistic.

## Dropping masks

For an upper bound on C one may average the conditional costs given the early draws, by convexity of the square of ρ. At each passing prefix the mask rows give independent contributions to z. Adding any independent row averages translations of a law, so cannot increase its cost. This is `Match.mixture` and `Match.convolve`. The choice of retained rows can depend on the prefix. These statements do not allow changing the rows after seeing their proposals or imposing the L2 pass. Dropping rows conditional on the prefix only bounds the conditional cost. Averaging can lose cancellations available from the two independent prefixes.


## Deterministic and sparse positions

Before the proposal one may replace any set of entire positions by fresh independent reference letters provided in **each** physical column the replaced contributions sum to at most their reference expectation for every proposal under test. Always include the structural zeros. For a prefix with X₂ zero replace all positions. For example, if |zᵢ|≤u, low and middle squares are at most min(8,u)² and min(8,⌊(u+8)/16⌋)². Sum the largest 31 absolute cell entries from each of the 30 rows to obtain a possible u independently of the colex choice. Use the individual packing weights, and 43/2 per unit weight for the replacement mean. The two digits are charged to their own physical columns.

This replacement is auxiliary integration. On a true bad draw the positive-part version of S exceeds A. Jensen first in each column shows that the expectation of the replaced S, which uses both signs, exceeds A. Another Jensen step on the even power gives conditional mean of F at least one. There is no need for the replaced realization to dominate pointwise. For the comparison use `Match.test` with its extra uniform argument and count agreements on the replaced strings. At fixed prefix the unpadded coordinates are still a sum of independent mask contributions. Equivalently set the masked entries to zero before adding the independent padding. In Fourier coordinates the padding deletes every nonzero frequency on the replaced set. This avoids paying an enormous cost for the deterministic zero string.
