# First-plane energy under the separate raw marginals

This improves the realized first-plane calculation of universal/mask.md in the unchanged experiment. No independent law of the remaining X₂ entries is needed. Fix the m groups of d products in the chosen cohort as there. Within a group use a full uniform raw grid comparison, with density ≤1.01, keeping no other entries. This is available individually for d=1 under marginal.md's full-product cases. Different groups may be arbitrarily correlated. The same prospective L2 comparison, cohort split and 2⁻¹⁴⁸ tail cost apply. Run valcaps.py alongside valuation.py and plane.py. It prints the previous checker first and then the refined bounds.

| m | d | 128 cells | 64 cells |
|---:|---:|---:|---:|
| 2 | 2 | 6980 | 7085 |
| 2 | 3 | 5951 | 6090 |
| 2 | 4 | 5659 | 5839 |
| 2 | 5 | 5541 | 5744 |
| 2 | 6 | 5494 | 5705 |
| 4 | 1 | 10557 | 10687 |
| 6 | 1 | 8758 | 8880 |
| 8 | 1 | 8074 | 8194 |
| 10 | 1 | 7756 | 7885 |
| 12 | 1 | 7562 | 7693 |
| 4 | 2 | 6335 | 6462 |
| 6 | 2 | 6175 | 6316 |
| 4 | 3 | 5837 | 5974 |

The entries are **averages** of weighted first-plane energies across the stated cells, not per-column caps. The 64-cell bound is for one half of the wrap. The grid and L2 first-pass factors cost 1.01² and the marginal exceptions are separate. At most nine such costs cover all cohorts as in mask.md. This does not bound the second plane or the nonlinear L3 score.

## Packed subgroup

Let R=(ℤ/16)[X]/(X¹²⁸+1), α=X+1. As in mask.md, α¹²⁸=2 times a unit. In fact the packed grid subgroup contains **α⁹⁶R**. Its image modulo two is described by equality in each packed pair; the singleton residues are free. Its image before reduction contains 2R by the determinant-two pairs. In physical order the paired positions are separated by 32,64 or 96 modulo 128, by Stock.pack. Hence every period-32 parity vector belongs to the reduced image. Modulo two, α⁹⁶=(1+X³²)(1+X⁶⁴), and every multiple has period 32. This proves the containment.

A polynomial outside αᵗR has the form αʳ times a unit for some r<t. Indeed use the descending powers of α and that outside αR one has invertibility modulo two, which lifts since 2 is nilpotent. Thus when at least one of the d summed masks in the replica formula lies outside α^(128a+32)R, the uniform output subgroup per cell contains 2^(a+1)R. For the translated first-plane moment with nonnegative Fourier spectrum use V₂, V₄, V₈ accordingly, paying V₁₆ for the unrestricted case. Here V_h denotes the same moment of independent multiples of h as in plane.py. If Pₐ bounds the chance that one sum of m masks belongs to α^(128a+32)R, the full even moment is bounded by

    V₂ + P₀ᵈ V₄ + P₁ᵈ V₈ + P₂ᵈ V₁₆.

Each prior multiplier is the actual one on the replica comparison; no mask is sampled differently in the protocol.

## Computing the three probabilities

Membership is equivalent to having every coefficient divisible by 2ᵃ and, after division, even sum of the four entries in each residue class modulo 32. This follows from the reduction of α³² modulo two. Use Fourier inversion on this quotient, of order 2^(128a+32). On each class a character frequency is an arbitrary multiple of 1/2ᵃ per site plus a common optional 1/2^(a+1). For an upper bound on the probability, extend all m support draws in the nonnegative count to the full weight-31 shell with unchanged denominator 2^(129m). The resulting characteristic after the signs is 2³¹ times the coefficient of Z³¹ in the product of (1+cᵢ Z) over 128 sites, with cᵢ the cosine of 2π times the character frequency. Average the m-th powers of these coefficients divided by 2^(98m).

For a=0 the cosines are constant signs on each class. For a=1 choose b classes with the shift, which have all cosines zero; the other classes have independent ±1 cosines. For a=2 the b shifted classes have cosines ±√2/2 with multiplicity two each. The other 128−4b sites have cosines 1,−1,0,0. Choose i nonzero sites among those. The multiplicity before assigning signs is binom(32,b) binom(128−4b,i) 2^(128−i).

For each of the two sign sets, sum by the number of negative signs. The coefficients of (1−Z)ʳ(1+Z)^(n−r) are tabulated through degree 31. Pair each sign count with its reversal. Multiplying the desired degree-31 coefficient by 2¹⁶ gives u+√2 w, where the terms of degree k in the unshifted set are multiplied by 2^ceil(k/2) and assigned to u for odd k, w for even k. By the sign reversal symmetry, the average of the m-th powers is the average of the (m/2)-th powers of

    u² + 2w² ± √2·2|uw|.

The checker rounds each square upwards before taking its power. It checks the total weights including the extra twofold averaging factor. For m=2 and a=2 use instead the original exact 2⁻¹²⁹: divisibility by four completely forces the opposite sign support and hence the zero sum.

Finally use the exact moments in plane.py and Markov at the returned even order. Their probability applies to the real response by the nonnegative Fourier comparison in mask.md, before imposing the L2 passing indicator.
