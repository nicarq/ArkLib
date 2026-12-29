# A band for each of response rows 0 and 3 on every input

Use the original experiment and the comparison convention of [tworows.md](tworows.md). For **each of r=0,3** one band has a comparison with no input, query, support or setup test. The common price is below 2⁻¹⁴⁸. The possible factor of two in addition to the L1 factor is only for f=2, as in tworows.md. All other choices are fixed by the input alone. No comparison retains the other row. Use [lowmask.py](lowmask.py) after the earlier checks.

Use [middle.md](middle.md) if D≥36910, tworows.md if f≤3 and [quarters.md](quarters.md) if either whole native rank on C is below ten. Hence assume f≥4 and both ranks at least ten. Use D′ and the minimum-drop band of [resample.md](resample.md), writing a=⌊D′/10⌋. If a=0 all directions on the band are available. Otherwise write K=cost(a) from [rich.py](rich.py) and k=K+180. Work with the fixed bad list of at most 2ᴷ logical arrays there.

## Low planes and a second mask test

In these two rows the only column outside F but in C contributes its **low** digit plane. Thus on passage every entry of the response on C is recovered modulo 16. In this proof A and H(J) refer to the array of raw X₁ slots on **all 22 columns C** in mask rows J, and to an atom exponent on that array, respectively.

Use the ring

    B=(ℤ/16)[Y]/(Y¹²⁸+1),    π=1+Y.

Here π¹²⁸ is twice a unit. Indeed all interior binomial coefficients are even, π is nilpotent by taking powers of the resulting multiple of 2, and expansion of (π−1)¹²⁸+1 gives π¹²⁸ as twice a unit with odd constant. Every nonzero element is a power of π times a unit, since the quotient by π is the binary field. Write order for that exponent, assigning the zero element order 512. In particular π¹²⁸B=2B and π⁵¹²=0. The masks multiply in B in each of the sixteen lanes modulo stride 16. At any specified residue modulo 2 a prospective mask has probability at most 2⁻⁹⁸.

Fix a nonempty J of s≤44 masks and all outside masks. Let p be the conditional mass of the bad passing event over J at a setup. The following repetitions use independent prospective proposals on the same setup.

* At p≥2⁻¹⁷⁰ one can take s bad witnesses, with probability at least 2^(−180s), whose differences from the first have s−1 pivots of order below 128 over B.
* Unless an affine hyperplane on one fixed big sign contains event mass ≥2⁻¹⁷³, one can instead take s+1 bad witnesses affinely independent on that sign, with the same s−1 low pivots on the first s witnesses. The probability lower bound is 2^(−180(s+1)).
* At p≥2⁻⁴⁶ one can take s+1 bad witnesses with s low pivots and probability at least 2^(−55(s+1)), without the big sign condition.

Here are details ensuring the pivot orders do not add. After the first witness use difference rows and Gaussian elimination on remaining coordinates, choosing a minimum-order entry in each new reduced row. Require future reduced rows before this elimination to have minimum order at least the chosen order. This allows elimination over B and leaves a nondecreasing sequence of pivot orders. At each step exclude the previous affine span if required. All earlier exclusions by spans lie in the current span and cost at most 2⁻¹⁷³ in total. For the remaining pool of event masks take the lowest 1/128 quantile of minimum order, including all ties. Accept a new witness in this quantile and impose its lower bound on future orders. The mass removed by this restriction is at most p/128 each time. Therefore the pool before the quantile always has mass at least p/2.

For a candidate row still in the pool, fix its coordinates at the previous pivot columns. At each elimination take a fixed choice of the quotient of its pivot entry by the pivot, so these coordinates determine all offsets to its other entries. At least two coordinates remain in the first two constructions when taking a low pivot. Hence the mass with all remaining entries divisible by 2 is at most 2⁻¹⁹⁶. In the third construction it is at most 2⁻⁹⁸ even at the last step. In each case the quantile consists of orders below 128. Its mass gives the stated probabilities. The last witness for affine independence alone is just taken outside the previous span.

The selected pivot submatrix is invertible for recovering short slots from the low observations. In fact the reduced triangular matrix has each diagonal pivot dividing the rest of its row and of order below 128. Factoring out those pivots leaves an upper triangular matrix with unit diagonal. A homogeneous solution has each coordinate divisible by π³⁸⁴, hence by 8, which identifies every letter in [−4,3]. This also proves recovery with one prescribed free column when only s−1 pivots are used.

## Consequences for any fixed J

Use these implications to price the event on the original prior. They concern a fixed band and are applied with J determined by the input.

1. It suffices that H(J)≥s k+135339. Indeed the first repetition lists s arrays, subtracts the first low response from the others, and leaves only one free raw row of cost ≤22·6144=135168. Fixing the repetitions first, the probability is at most 2^(sK+135168−H(J)). Dividing by the repetition bound costs 180s bits.
2. Otherwise, if H(J)≥(s+1)k+6315, the second repetition excludes all p≥2⁻¹⁷⁰ cases except those with a heavy hyperplane. In fact the full columns F are recovered by the big-sign differences of resample.md. On the one additional column only 6144 bits are needed for the free variable in the low solution.
3. A heavy hyperplane has support I inside J with 1≤|I|≤3 by the fourth-moment argument of rich.md. For each fixed nonempty L inside J disjoint from I, the heavy case costs at most 2⁻²⁴⁰ if H(L)≥(|L|+1)k+171. Indeed fix the masks outside L after sampling them. At each setup with the heavy event, with probability ≥2⁻¹⁷⁴ over those other masks the probability at L is at least 2⁻⁴⁶. Otherwise the event in the hyperplane would cost at most 2⁻¹⁷⁴+2^(−129−46), since the hyperplane is independent of the L coordinates and has mass ≤2⁻¹²⁹. The third repetition recovers all L slots. Reverse the order as above and pay 174+55(|L|+1) bits. For a singleton the weaker exponent ≥2K+499 suffices with price 2⁻²¹⁰ instead, by the same calculation.

One can choose a single such L for each possible support, even if that support is selected adaptively. There are fewer than 2¹⁴ supports. Combining the applicable implications costs at most 4·2⁻¹⁷⁰ per row before the first-pass factor. There is no sum over ranks or candidate subsets J. The arithmetic below proves that at least one choice works.

## Rank bookkeeping

Classify the packets in C by their length t in big slots. Each is an entire packet or an extreme segment. There are eight occurrences of each t<11 across the 44 raw rows and the remaining packets have t=11. Each raw row has either two full packets or lengths t,11−t,11. Use N(t),h(t) of middle.md with t for both lengths. For any chosen packet order take independent scalar pivots and weights gᵢ as there, now counting digits in C. The increments wᵢ of **complete** native sign ranks give gᵢ≥wᵢ h(t)/2. Summing over any set of raw rows yields an atom exponent at least the sum of its weights minus one. Let Gⱼ be the total weight on a row and eⱼ=max(0,Gⱼ−k).

For a set of rows all of whose active packets have t<m, charge at most

    B(m)=8 Σ_{1≤t<m} (32(N(t)+64)−max(0,h(t)−k))

plus the sum of their eⱼ for 32 times the enlarged rank. Indeed for each packet 32dᵢ≤32N(t)−h(t)+gᵢ, and gᵢ≤h(t). The enlarged reading adds at most 64 words for each partial packet. The sum of positive excesses within a row is at most eⱼ. Inactive packets cost nothing. These are bounds for increments in a common ordered list, since enlargement of previous readings can only reduce subsequent gains. One may similarly charge 12544+Gⱼ for 32 times a whole raw row's enlarged rank, by summing the missing bits and the at most two enlargements.

Let m be least with h(m)≥2k+140. Call a raw row large if it has an active packet with t≥m. Then its individual exponent is at least 2K+499 by uniformity of one active native product. The checker uses 1≤a≤⌊(36909+4608)/10⌋ and verifies m≤7.

## At least four large rows

Process the active packets of length at least m first. At most three of these packets can have wᵢ>0 under failure of the tests. Indeed otherwise take four such packets and choose four large rows including their rows. Their total weight is at least 4 min(h(m),32768), enough for implication 2 as checked. A heavy hyperplane then misses one of the four rows and is paid by implication 3.

Let q₀ be the sum of the initial wᵢ. It is between two and six since the first active packet adds both signs. Their complete products cost at most 1024q₀ dimensions even in the enlarged reading. Use their full products in the subsequent rank calculation. They supply weight at least

    H₀=⌊q₀/2⌋h(m)+(q₀ mod 2)min(h(m),32768).

Include their positive rows among four prescribed large rows. Add to J all rows with positive eⱼ calculated from the remaining packets alone. Arguing as before, under failure their total positive excess is at most

    v=5k+6315−H₀.

The remaining packets must add at least 20−q₀ sign ranks. They give excess at least (20−q₀)max(0,5888−k)/2. If m=1 there are none. Otherwise the enlarged rank obeys

    32D′ ≤ 32768q₀+B(m)+v.

The checker excludes every such case by 10a≤D′.

## At most three large rows

Let p₀ be their number. Then m≥2 because f≥4. Process all other raw rows first with their packets ordered by decreasing t. Choose J consisting of the p₀ rows together with the other rows with positive eⱼ. Write V for the total Gⱼ on the p₀ rows plus all these other positive excesses. If J is empty V=0. Always

    32D′ ≤ 12544p₀+B(m)+V.

The checker shows V>(p₀+1)k+6315 is necessary, so J is nonempty and implication 2 applies. By implication 1 only V≤135339+p₀k remains. A heavy support I must contain the p₀ large rows by implication 3. The same implication with L=J outside I bounds the total remaining positive excess outside I by k+171. This is automatic if L is empty.

For m=2 each other row can have only one active packet, of length one. If it adds any sign rank it gives weight at least 5888. Thus at most ⌊(k+171)/(5888−k)⌋+3−p₀ such packets add rank in the remaining numerical cases. Each adds at most two. The p₀ rows must supply all the rest of the required twenty ranks. For the cheapest total weight of q such ranks, charge each rank half its packet weight, up to two per packet. The least possible prefix sums are bounded below by the sorted list using lengths 1,10,11 on every row. Indeed h is nondecreasing, and h(t)+h(11−t) is constant for 1≤t≤10. Two full packets cannot lower these prefix sums. The remaining inequality in fewer() rules this out.

The only other remaining case has m=3 and p₀=3. No other row is in I. Every rank-gaining length-two packet outside the large rows gives excess at least h(2)−k, and two such packets would exceed k+171. Since these packets were processed first, their enlarged rank is at most 2048 by holding their full readings. Use 2048·32+B(2) instead of B(3) in the upper bound. This gives the last contradiction.

## A residual test with 122 products

Use the 120 choices of [fivebands.md](fivebands.md) with the two additional images above. This gives 976 planes in fifteen lists. Follow [smallbill.md](smallbill.md) with the same tilt and penalties. The twenty possible tiles of rows 0 and 3 are all distinct so at most four of the 122 choices can share a tile. As before the maximum comparison for each list uses its own cutoff and sum of penalties, regardless of the chosen indices. Allow density 2.002 on the two new lists and 1.001 elsewhere. Hölder adds at most a factor 4^(1/15)<1.1 beyond 1.001 to the Markov bound. Use common exclusions below 2⁻¹⁴⁷. The sum of the exclusions, cutoff, Markov and exhaustion prices stays below 2⁻¹⁴³. See [bill122.py](bill122.py).

The sufficient residual ceilings for zero through four covered products are respectively 52150, 47300, 42500, 37650 and 32300. The full test uses (15·144+976·1.59247360)/30 in place of the earlier penalty fee before summing D and dividing by 512. This still leaves the residual test's complement unpaid.
