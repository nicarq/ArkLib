# A limit on the separate conditional mask estimate

On a fixed input of the original fresh law, the response moment in [splitmoment](splitmoment.md) exceeds its sufficient target even after removing any mass of at most 2⁻¹³⁶ from the first two passes. The input is on the active branch of [ActivityLaw](../ActivityLaw.lean). The result concerns the proposed **separate moment** alone. No lower bound on a rejection or failure probability follows.

In the notation and probability weights of splitmoment the following are strict lower bounds on the contribution to ⟨Bᵖ⟩ from just one option and set A. The ordinary and large options at a singleton are distinct.

| A | Option | p | Contribution above |
|---|---|---:|---:|
| {30} | large | 8 | 2³⁸³ |
| {30} | large | 2 | 2⁵⁹ |
| {30} | ordinary | 8 | 2¹²¹ |
| {6,9} | ordinary | 8 | 2²⁷⁰ |
| {6,9,30} | ordinary | 8 | 2⁴⁰⁰ |
| {6,9,30} | ordinary | 2 | 2¹⁴ |

The large option alone excludes even a second-power estimate with right side 2⁵⁶. The first line also excludes the stated product-of-roots alternative for these three statistics on one common trimmed measure. Indeed on the empty set O=J=1. A type-9-only group contributes more than 1/128 of the test-set mass to the empty set. The first two passes here have mass one, so the other two norms together exceed 2⁻³ after the trim.

## Fixed coefficients

Use [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and [StockSampler](../StockSampler.lean). Take the zero ordinary query. Define the binary vector v of length 2048 by

    v[j] = 1 if j mod 128 < 64 or j mod 4 = 0, and 0 otherwise.

Use just native block 1016. Six native slots of that block are 4v, with indices

    310, 335, 2352, 2368, 2480, 2496.

All other entries are zero. For each listed p set coefficient packet ⌊p/5⌋ of the block to 4·128^(p mod 5) times v. The packets are distinct, fit the representative range and none is packet zero. At the zero query every root opening therefore vanishes.

Every root mask gives absolute response at most 204. In the row layout of X₁ the six response slots give six-digit packets starting at

    (7,68), (7,218), (55,32), (55,128), (58,32), (58,128).

The T₀ digits occupy row 109 columns 40 through 50. The entire root suffix is in row 109. No other row can contribute. Every L1 proposal thus gives absolute response at most 4·31·4=496 and passes too.

## Two coincident low readings

At the start of each of the six packets the low radix-eight digit is −4w. The vector w is the binary negacyclic convolution of v by the expanded root mask modulo two. Indeed the native entries were 4v and the low digit of a multiple of four is either −4 or zero. The root mask has 31 odd taps and only shifts by multiples of 32. Thus on writing j=16k+a with 0≤a<16,

* w[j]=1 when 4 divides a,
* otherwise w[j]=f(k) for a common binary function f of period eight with f(k+4)=1−f(k).

The complement relation holds in v and an odd sum of its translates preserves it over the binary field. This works at every root mask, including the truncated support law. In particular X₁ rows 7,55,58 are nonzero and [the no-source branch](../inactive/spectraladmission.md) does not apply.

Take I equal to {10}, {2,3} or {2,3,10}. We show that the L2 response at both i and i+512 has all low digits −8 for every i∈I on a sufficiently large prefix event. The relevant columns j=3i thus lie in group zero. Write R for the union of the intervals [8i,8i+8) for i∈I, L for the set of starts of its runs of consecutive integers and K=R∖L. Let m be the sum of the two actual signed L1 masks in rows 55 and 58.

On each of X₁ columns 32 and 128 these two rows supply exactly the common vector −4w and all other entries vanish. The address check for column 128 includes the zero root consistency quotient. At an output j=16k+a the L1 response divided by −4 is

    hₖ = Σₜ ε(k,t) mₜ                      if 4 divides a,
    uₖ = Σₜ ε(k,t) mₜ f(k−t)               otherwise,

where ε(k,t)=1 for t≤k and −1 otherwise. Take the following event on the two masks.

1. Their supports agree at every index of K.
2. The two support indicators have equal binary dot products with the four lists f(b−t), for b=0,1,2,3. Also require equal binary dot products with the indicators of the intervals between the first start and each later start, excluding the first start and including the later one.
3. At the first start require hₖ=2 modulo four.

Then hₖ=2 modulo four on R. Indeed hₖ−hₖ₋₁=2mₖ and the extra interval parities propagate the condition across gaps. For each i∈I and 8i≤k<8i+4, uₖ is even and

    uₖ + uₖ₊₄ = hₖ modulo four.

The error from replacing ε(k+4,t) by ε(k,t) vanishes modulo four since k<t≤k+4 lies in K. The formula now follows by the complement property. Consequently the two values uₖ,uₖ₊₄ have residues 0 and 2 in some order. After radix-16 low decomposition the singleton entries in the 128-word cell are −8. Every packing pair has one −8 and one zero since its two input positions are in the groups k and k+4 with indices not divisible by four. Every packed entry is therefore 8 modulo 16.

With d=|K| and l=|L|, the probability of the three requirements is at least

    2^(−196−4−l) Σ_{j=0}^d binom(d,j) binom(126−d,31−j)².

Restrict to supports in the first 126 positions. Every such support belongs to the colex prefix. Count common restrictions to K. Given each restriction the two remaining supports are independent with the same law, so agreeing on at most 4+l−1 more binary labels costs a factor at most 2^(4+l−1) by Cauchy. The l−1 labels are the gap parities. The signed sum at the first start contains 62 independent signs, so its two possible residues modulo four are equiprobable.

## Eliminating the other contributions at these cells

In the [cell layout](cellorigin.py) the response portion of X₂ in cell i or i+512 uses exactly the L1 columns c and digit indices h with 3c+h divisible by 32. The only possibly contributing cases are listed below. The interval column is the support available in X₁ before the stride-16 L1 convolution, in words within the 2048-word slot.

| c | h | X₁ rows | Input interval |
|---:|---:|---|---|
| 32,128 | 0 | 55,58 | full |
| 42 | 2 | 109, T₀ | full |
| 138 | 2 | 109, A quotient | full |
| 160,181,170 | respectively 0,1,2 | 109, first compressed B bits | [1280,1536) |
| 192 | 0 | 109, second compressed B bits | [0,256) |

Only slice seven of the root B can be active, since 1016 lies in that slice. The opening and all D terms are zero. For the first compressed B bits the slice occupies the same 256 offsets in every 2048-word bit plane. At 192 the last 256 words of the second B bit string can contribute. The checker lays out every suffix piece, including potential high quotients.

Require the support of L1 mask 109 to avoid all taps that could shift either indicated short interval into any of [128i,128i+128), i∈I, modulo 2048. Among the first 126 positions this leaves N=82,64,42 respectively for the indicated choices of I. The probability factor is binom(N,31)·2⁻⁹⁸. At 42 and 138 the integer response is between −124 and 124. Its high digit can be nonzero only at 120 or above. At least 30 of the 31 signed terms must then be positive. At fixed support and input the union bound for this one-site event is 32·2⁻³¹, using fair independent signs. Keep all desired high digits zero at additional factor at least 1−256|I|·32·2⁻³¹.

The T₁ and opening portions at i and i+512 use only rows outside {7,55,58,109}, so vanish. The sole possible X₂ suffix contribution is from the first compressed B bits at i+512. Its slice is ((80+i) mod 8) div 2 = 1, which is zero since X₁ rows 27 through 54 are empty. Thus in the two cells just one nonzero input per side remains, in X₂ rows 6 and 1 respectively. These inputs consist entirely of 8 modulo 16. Every prospective L2 mask has 31 signed taps, so each response coefficient remains 8 modulo 16 regardless of the signs and wraps.

## The other rows at the singleton

At j=30 the five image indices are 37,101,165,229,293 from X₂ rows 3,10,16,22,29. The opening uses row 3. The designated product is 165 and both paid rows 16 and 22 are nonstructural by [grouped](grouped.md). The other source rows can also be kept nonzero.

* X₂ rows 3 and 10 contain the L1 low readings at columns 68 and 218. Only X₁ row 7 is present there. At positions divisible by four the argument before packing is a signed sum of 31 copies of −4, nonzero modulo 16.
* X₂ rows 16,22,29 contain the whole T₁ readings 7,55,109 respectively. The first two are uniform separately by short injectivity. T₀[1016] is itself uniform by the same argument. When nonzero its digits supply at least one nonzero X₁ slot in 40 through 50 of row 109. Big setup entries in [40,51) are free given X₁. Indeed the T₀ and A readings use only the six specified native slots. The active outer B reading uses the setup starting at big slot (1016 mod 128)·11=1320, and the compressions use at most the initial 32 big slots. Thus T₁[109] is uniform conditional on X₁ with this nonzero packet.

Remove up to 4q⁻²⁰⁴⁸ for these possible zeros, q=2³²−99, without conditioning any other bound on their absence. The argument concerns nonzero source rows. It does not use a lower bound on individual realized opening or image energies.

## Arithmetic

On the indicated prefix the two low cells give at least 2·224·64=28672 in every selected column by the [physical layout](../columns.md). All other response energies are nonnegative. [Stock.second_admission](../EarlyAdmission.lean) applies since X₂ is the packing of a source with digits in [−8,7] by [Stock.second_digits](../EarlyCells.lean). Its lower bound exceeds .995 at each such prefix. Thus in the notation of splitmoment

    B ≥ .995 r^((28672−a)|I|).

Multiply the prior probability factors above, subtract 4q⁻²⁰⁴⁸ and 2⁻¹³⁶, then multiply by the p-th power of this last bound. The option weights for the large singleton and ordinary set are respectively

    2⁻¹⁷³ / W,         (2⁻¹⁶⁰ / W) (1/6)^|I| (5/6)^(64−|I|).

The [checker](maskfloor.py) computes the resulting lower bounds by integers and rationals. At I={10}, the prefix before the subtractions has mass greater than 2⁻³⁴. This is why a prior loss of order 2⁻¹³⁶ cannot repair the proposed response moment. The angular implication of splitmoment is unaffected. A criterion retaining more joint information or clipping the separate terms can have a different cost.
