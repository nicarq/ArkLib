# Four intrinsic late increments for any repeated nonzero native block

Assume every native block equals one nonzero block with arbitrary 512 packets and arbitrary ordinary query. On reaching X₂, each consecutive four among rows 24,…,29 are independent modulo rows 0,…,23 on both small signs, outside common mass below **2⁻¹⁵⁷**. Row 23 is separately independent modulo rows 0,…,22 on both signs within the same allowance. No lift, support, mask or V-rank test is required. This is intrinsic rank, without a claim about the setup kernel preserving earlier observations. Use [relaxed.md](relaxed.md), [sixlate.md](sixlate.md) and [aperture.py](aperture.py).

## The required V dimensions

Use only columns [704,832) in the row-23 comparison. Of the previous F observations we need just indices 2,10,…,58 on those columns. After fixing the first 32 big positions, V is still onto all eleven positions. Imposing these eight equations and T₀ leaves at least two dimensions per sign. This counts T₀ after correcting the period-eleven sums outside the prefix as in relaxed.md. Thus a degree-one minor suffices for row 23.

On [0,48) we need just the eight equations F[4],F[12],…,F[60]. The eleven period coordinates are independent on the remaining prefix [32,256). If any native column beyond position 1407 is nonzero, T₀ can be restored there, after correcting the period-eleven sums. If no such column exists, the response is zero in every such position. Then F[36],F[44],F[52] vanish since the corresponding radix-six-plane ranges are entirely above that cutoff. Even charging a further rank for T₀ leaves at least five V dimensions.

In the first case a loss of more than seven V dimensions requires all eight F rows independent and contained in the space of period-eleven rows on [32,256). Indeed the loss is exactly the intersection dimension on the given big sign. A short row periodic on one sign is literally periodic by injectivity. We next bound the event that F[4] is both nonzero there and periodic on this interval.

## Periodicity forces a short modular output

F[4] uses the six balanced radix-eight response planes of the native positions it meets. At least 36 consecutive native positions are wholly inside its indicated interval. Denote the fixed native digit polynomials at these positions by Mᵢ and the response polynomials by Zᵢ. Write m(Y) for the sum of the 1024 proposed root masks, with Y=X³². Then Zᵢ=m(X³²)Mᵢ modulo X²⁰⁴⁸+1 over the integers. If all the wholly included Mᵢ vanish, periodicity forces the entire indicated part of F[4] to vanish. Otherwise choose one pair i,i+2 among the wholly included positions for which

    D=Mᵢ−8Mᵢ₊₂ ≠ 0.

Such a pair exists since equality throughout would force each of the two alternating sequences to be zero by repeated divisibility by eight and the coefficient bound 64. The pair is chosen from fixed data.

The start of the second six-plane list is twelve slots after the first, hence one step later in the period. Thus the first five digits of Zᵢ₊₂ are digits 1 through 5 of Zᵢ. On root admission six digits recover the whole signed coefficient. Every coefficient of m(X³²)D is therefore congruent modulo 8⁶ to an element of [−4,3]. Take one nonzero residue class of D modulo stride 32. Call the resulting degree-below-64 integer polynomial N(Y). Its coefficients have magnitude at most 576. We have constrained every coefficient of mN modulo Y⁶⁴+1 and 2¹⁸ to this same eight-element set.

There are at most 8⁶⁴ possible residues of m modulo 256 compatible with this constraint. Indeed take two allowed m congruent coefficientwise modulo eight. Their products by N agree modulo eight and therefore agree modulo 2¹⁸. Remove the common power of two from N, of exponent at most nine. In (ℤ/2ᵏ)[Y]/(Y⁶⁴+1), k≥9, multiplication by the remaining primitive polynomial has kernel contained in the multiples of 2^(k−1). To verify this, α=1+Y satisfies α⁶⁴=2 times a unit by the binomial expansion and reduction modulo two. Any polynomial nonzero modulo two is a unit times αᵛ with v<64, by writing it as αᵛ times a lift of a unit plus a multiple of two. Multiply by the complementary power to see that twice any annihilated input vanishes. The two m thus agree modulo 256.

## Probability on the actual 128-bit root sampler

As in [packetphase.md](packetphase.md), the probabilities of magnitudes one and two at any coordinate are at least .484 and .130. First consider the parity vector of m. At every nonconstant binary frequency, exchange two coordinates on opposite sides of that frequency. Among the complete cycles of the 31-support unranking, pairs containing precisely one of those coordinates cancel. This bounds the absolute one-draw parity coefficient by .51 even allowing the incomplete cycle. The all-ones and zero frequencies are unrestricted. Fourier inversion after 1024 independent draws gives maximum parity atom at most 2⁻⁶³+.51¹⁰²⁴<2⁻⁶².

Conditional on all magnitudes, coordinates have independent signs. For each coordinate i bound its conditional point probability modulo 256 by Aᵢ, the mean of absolute conditional characteristic coefficients at the 256 frequencies. The bound is zero off the prescribed parity event. Cauchy on that event and Hölder over the 64 squared factors bound any prescribed vector atom modulo 256 by

    2⁻³¹ Πᵢ (E Aᵢ^128)^(1/128).

By the triangle inequality in this norm and independence across block draws each factor is at most

    meanⱼ (.386 + .484 cos(2πj/256)^128 + .130 cos(4πj/256)^128)^8.

The rational checker uses the same upward Taylor bound as packetphase.py. Even multiplying by 8⁶⁴ this costs less than 2⁻¹⁷⁰. Sum over 4096 root proposals. No restriction on a prospective tuple other than the necessary response-digit consequence on admission has been used.

## Conclusion

Thus V has at least four sign dimensions on every remaining comparison. Apply the nonzero-minor proof of sixlate.md to each consecutive four shifts separately. The row-23 test and all three four-row tests together cost at most 26·(5·8⁹/q)^256. Use the 4096 prospective L1 masks as in relaxed.md, with 48 fresh cells per new row against at most 27 preceding dimensions. These costs are negligible compared with the root-proposal allowance. The proof does not give all six final rows simultaneously independent.
