# An L3 test of the translated norms alone

Fix any input and query, under the [weak lift](suffix.md) on the returned root proposal. Keep the actual shared setup and the original filtration and first passing proposals. The tests below price the L3 part of [the budget](../assembly.md). No bound is imposed on the first 65 multipliers F.

For each k<512 consider the two cells k and k+512 of the L2 response before decomposition. Compute their translated norm as in [scorewide](scorewide.md), with the physical weights 1,2,2,2 on logical entries. Use the actual selected mask. Let N₅(k) use means in rows 24–28 on both cells. Define N₊(k) by replacing **one more cell** with its mean. For k<192 use cell k of row 29. For k≥192 use cell k+512 of row 23. These are packed logical means −1/2.

On histories meeting both tests

    maxₖ N₊(k) ≤ 7800,     maxₖ N₅(k) ≤ 7700,

the joint probability of p₃<1/40 plus the remaining L3 retry charge is **below 2⁻¹³⁹**. The first test alone suffices on ordinary endpoints and the second alone on the exceptional endpoints specified below. No mask grades, point or opening bounds need be assumed. The proof uses them internally. It does **not** pay for failure of the norm tests or the weak lift. The [one-pair bounds](nprice.md) and [first eighty destinations](nshift.md) do not imply that the tests hold with overwhelming probability.

## Ordering the comparisons

Use [adapt](adapt.md), [the physical address map](../columns.md) and [the simultaneous grid](complete.md). Before bounding selection, the independent prospective L2 masks are available as a comparison at cost ≤1.01. All indicators of earlier exceptional histories can first be charged on the original law. At a fixed prospective tuple choose one of the two schedules of [mixedpair.py](mixedpair.py) for each endpoint branch. For the image allowance I the tilt A in each group and B may depend on the tuple. The reached X₂ and T₂ on this marginal are independent of the prospective tuple. The ordinary 142-bit residual exception therefore need only be charged once, by integration over the tuple. Similarly the 29-bit allowance on the exceptional branch takes the extra conditional probability 2⁻¹¹⁴ below. This order precedes the introduction of either translated-norm test. If using the selection factor already at this step, multiply both residual allowances by 1.01. No assertion of conditional uniformity at an observed first success is used.

For the ordinary branch all additional cells are on the late grid [24128,29888), whose complete words are independent after the bounded-event comparison. Every boundary of the new segments is a multiple of eight cells measured from its start. Thus these digits can be integrated while holding all other cells. Drop the N₅ indicator first. The exceptional branch uses only five rows, dropping N₊ instead. In each case the remaining test stays fixed during the response integrations. The final test need not be retained while integrating the upper prices over earlier observations.

## Opening treatment

Union the critical points of adapt with any Boolean axis and with the following extra endpoint test on non-Boolean points. Use the [opening comparison](../terminal/early.md) on the face [128,160) of row 29. Require the one-lane divergence at the endpoint to be at most 2⁻⁹. By the recursion in [law.py](../terminal/law.py), the extra exclusion has conditional mass bounded by

    20/Q + 2⁹ (Q−1) ((Q−1)/(Q−2))¹⁰ rec(1³²,1,16).

Together with (12·8·36+2·16·81)/Q this is below 2⁻¹¹⁴. All these conditions refer only to the endpoint or pre-opening data outside rows 24–28. For the row-29 point test in adapt keep the old definition even though its good part is unnecessary in the ordinary calculation. On the exceptional part use exactly the five-row opening analysis, including its restrictions when an axis is Boolean.

On ordinary endpoints use the live faces [448,512) for rows 24–28, [960,1024) for 23 and [128,160) for 29. All live raw cells are in the integration set. They send i=3k mod 512 to [320,509] and none of the affected destinations to the donor opening columns [184,240). Use the 64 cuts and powers of adapt, now with 56 opening cells. The two size-64 face choices have identical divergence bounds since changing any fixed upper vertex only scales frequencies by a nonzero scalar. The 192 lanes use the same 2⁻²⁴ criterion. For the last 32 lanes use 2⁻⁹. Cauchy and the independent field-grid extension give an aggregate multiplier bounded by

    ((1+2⁻²⁴)¹⁹² (1+2⁻⁹)³² η⁸⁹⁶)^(1/20) < 1.01.

At the end only rows 0 through 22 have unpaid openings. The 11 rows in P are as in adapt. Use weights w=.17 on row 6, z=.09 each on 12 and 13, and u=(1−w−2z)/9 each on 14 through 22. The held rows are 12,13 and 16 through 22. Their weight is t=1−w−2u. Insert P^(1/t) with precisely these rows. Their marginal comparisons work as in adapt for the remaining positive factors.

## Two different sides

There are five independent raw rows on one side of every pair and six on the other. Use the same [graded mask estimates](maskgrade.md) on the two possible six-row sets and on the common five. The joint overlap condition is required just on the five. In the middle-plane step of [lag.py](lag.py), apply the two-point comparison to each side using its own mean and variance, multiplying the two weights for the paired sum. This is valid on the independent digit grid after the high-plane norm has been taken. The site receiving this middle term can use either orientation of the sides. The spectral cut K from the two six-row sets covers both sides by nonnegativity. In the [high-plane upper tail](m5.md) replace 2·5 by 11 in R. Clamp the charge at 28672 on the mixed branch by clipping the high digit off passage as in [the eleven-row proof](../terminal/scatter.md).

For the low-plane price use one full donor per side. Over ℤ/16 its packing image contains every even vector and has rank 80 after reduction modulo two. Indeed the 32 singleton positions and one coordinate per 48 disjoint pairs give 80 independent bits. Each other bit in a pair is a copy. The mask is invertible by its odd weight, as in [earlier](../l3/earlier.md). Freeze all contributions except this donor. The result is uniform on a translate of the image. Its parity vector has 80 independent uniform coordinates on a suitable subset, and conditional on the entire parity vector the higher bits are independent uniform. For an increasing convex test of total energy, first replace the unchosen 48 letters each by an independent even letter, using the integer positive-part comparisons in parity(). This removes their dependence on the parity vector. Integrate the other 80 as independent full letters. An even letter of weight one and a full letter of weight two can be replaced by a full letter of weight one and an even letter of weight two. Indeed for full x and even y, averaged independently, parity() checks

    E[(x²+2y²−h)₊] ≥ E[(y²+2x²−h)₊],     0≤h≤192.

The integer hinges including h=0 suffice by interpolation on the integer support and cover arbitrary fixed shifts in the increasing convex test. Thus on both sides combined use 64 full letters of weight one, 96 full letters of weight two and 96 even letters of weight two. The count is 2⁹²⁸. As in scorewide the test is convex before the final upward rounding and is integrated only at the last step of the mixed norm.

## A mean bound for the carry

The option tight in [adapt.py](adapt.py) uses [roll.py](roll.py). At one scalar write the unrounded integer as x=t+Y, with t its mean and Y the centered combination of independent digits. Write r(x)=(x+136) mod 256 −136. Then 256h=x−r. Given m masks let e be the squared coefficient sum. As in [frequency](frequency.md), e∈[31m,62m] and the weighted mean of e over the side is 7·31m/4. The variance of Y is 85e/4.

In the Fourier sums for r and r², the three lowest nonzero harmonics i have modulus at most G^(ei²). At frequencies 4:125 and 132:253 use G^(16e). To check the latter, for a single input coefficient of absolute value a=1,2 and a frequency in these ranges the distance of the product from 256ℤ is at least 4a. The one-digit bound follows from the short-harmonic and .64 bounds in frequency, with .64<G⁶⁴, and the alias bound. For 125:132 use 15^(−m) because there is an odd coefficient per mask. This gives x,y in unit(e) as bounds on |E r| and E r².

For |E Yr| differentiate one input at a time, or expand the linear combination Y. At frequency i=1,2,3 bound the centered input moment times its coefficient by (2π/256)(85/4)i a²≤.523 i a², using |exp(iθ)−1|≤|θ|. At other frequencies use 4a≤4a² from the mean absolute centered digit. The remaining factors lose at most four units of squared coefficient and at most one odd factor. The zero frequency contributes nothing. Thus z in unit(e) bounds |E Yr|.

For the weighted averages of x²,y,z the checked chords give respectively 680,6869,2128 for five masks and 475,6522,1800 for six. Apply weighted Cauchy to Σ w t E r. If the paired norm of t is ≤N, then the expected paired high-plane energy is at most

    (N² + 1018 N + 7600000)/65536

for five plus six, and use 1110 in place of 1018 for five plus five. Clipping and the last-atom cutoff can only reduce this energy.

In highcurve let j=ceil(H/50) for the capped energy H and k be the first positive index of the dominating tail law. At offset i take the nonnegative slope s=(z[i+k]−z[i+1])/(50(k−1)), where z is now the increasing price array of that function. Subtract sH from z[i+j]. The result is bounded by the running maximum of z[i+u]−50s(u−1) over 1≤u≤max(1,j), including H=0. Integrate this increasing bound on the tail law, then add s times the mean ceiling. The minimum with the uncorrected price is still an upper bound. This argument also verifies the five-row option without the parity improvement.

## Adding the prices

Use [stark_checks.py](stark_checks.py) and run [mixedpair.py](mixedpair.py). Each listed triple b,u,e takes the first passing mask grade b, the tilt B=u/100, and verifies charge ≤2⁻ᵉ before the common density factor. A grade following b₀ has mass at most min(1,12·2^(−b₀)) on the mixed branch and min(1,4·2^(−b₀)) on the exceptional branch. These are bounds for the mask event alone. For the latter, the additional critical probability is already in grade(). Each main sum including the mass beyond the last grade is below 2⁻¹⁴⁴. The main comparison factors together are below four. With the stated exclusions the sum is below 2⁻¹³⁹.
