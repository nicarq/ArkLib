# Three response rows ending on a full column

For r in {2,5,11} the original comparison of [tworows.md](tworows.md) holds at **every** input, allowing up to three choices of band and a factor three instead of two. One band is used on each history. The three row comparisons are separate with common exclusion below 2⁻¹⁴⁷. No rank, lift, query or active support assumption is needed. The setup and stopping law are unchanged. Run [otherend.py](otherend.py).

Use middle.md for D>35235 by its checked first iteration result on these rows. Use tworows.md for f≤3 and quarters.md for either sign rank below ten. In the remainder f≥4 and both native sign ranks on C are at least ten. Here C is 22 columns and F consists of the last 21, the first column contributing only its high digit. Use a=⌊D′/10⌋ from resample.md on a minimum-drop band. Treat a=0 directly. Write K=cost(a) from rich.md and k=K+151.

## Witness prices

Fix J of s contributing rows, holding the other masks. At each setup let p be the mass over J of the bad passing event. This can include the restrictions on support imposed below. For p≥2⁻¹⁵⁰ use the following alternatives on one fixed big sign.

* Unless some affine hyperplane contains event mass at least 2⁻¹⁵¹, the affine argument of rich.md works at H(J)≥(s+1)k+170 on the full columns F. Each repetition extends the affine span at probability ≥2⁻¹⁵¹. When J contains all f contributing rows use **linear** independence and just sk+170. Indeed the contributions outside J on F are then known without setup, so no subtraction is needed.
* Independently of the hyperplane question, H(J)≥sk+129195 suffices by resample.md, since codimension at least two costs 2⁻²⁵⁸ and 21·6144=129024. Apply this test first if applicable, choosing one sufficient J by the input alone.
* A heavy hyperplane has support I of size at most two. The Fourier bound for three masks in tworows.md applies to any prescribed sum with three nonzero coefficients by invariance under nonzero scalings. Condition on the remaining masks for larger supports. As in lowmask.md, for a specified nonempty subset L of J outside I the mass over other masks where the bad passing probability on L is at least 2⁻²⁴ is at least 2⁻¹⁵². Use |L|+1 affine witnesses with probability at least 2^(−25(|L|+1)) by the atom of one pivot mask. Thus an atom exponent on L of at least (|L|+1)(K+25)+322 suffices at setup cost 2⁻¹⁷⁰. A useful improvement for two masks whose active columns in F are disjoint is to take just two witnesses, changing both masks. Each must change and the same probability lower bound per step holds by a union of two single-mask atom bounds. In their difference each column uses only one of the changed masks. Thus the exponent 2K+372 suffices in this case. One test per possible I suffices.

The little exceptional prices in these steps are over the original setup and outside masks. For example, in the last alternative, reverse the order to fix every mask first, count the candidate arrays and recover the tested raw slots by response subtraction. The lower probability just proved costs 152 plus 25 per witness. This argument allows the hyperplane to depend on setup. There are fewer than 1024 supports; the p<2⁻¹⁵⁰ contribution is charged just once per row.

## Geometry and rank

For packet lengths (l,t) on F,C use N(t), h(l), dᵢ,wᵢ,gᵢ from middle.md. Enlarge the observed word intervals by one 64-word shift for D′. As there, we may use a common set of independent scalar pivots. Let Gⱼ be their chosen grid weight on raw row j. For any J one can take H(J)=Σ_{j∈J}Gⱼ−1. In this proof use the extra 256 bits on a partial right packet where 0<l=t<11. Indeed that interval is a prefix, so the number of top planes is ⌊8l/11⌋. With this improvement the loss at any whole raw row is at most 18432, namely 32 times its enlarged rank increment minus Gⱼ. This follows by summing 32(N(t)+64·1{t<11}) minus the improved weight per packet. Otherwise the original lower bounds on gᵢ suffice.

There are four occurrences of each (l,l+1) for 0≤l≤10 and each (l,l) for 1≤l≤10. In particular the visible packets (l≥1) have total sign rank at least twelve since the invisible four cost at most eight. Each visible sign rank gain supplies at least 5888/2 bits.

Let m be least with h(m)≥2K+450. Call a row large if some active packet has l≥m. Then its individual exponent is at least 2K+449, so it cannot be outside I in the last alternative above except at the stated cost. The checker verifies m≤6.

With at least three large rows follow lowmask.md, now using three prescribed rows. Process the active l≥m packets first. Three packets gaining rank would already suffice since 3 min(h(m),32768)>4k+171. Otherwise their full readings cost at most 1024q₀ for their sum q₀ of sign ranks, 2≤q₀≤4. Include the rank-gaining rows among the three and add all rows with positive excess over k on subsequent packets. The hyperplane alternative always misses a prescribed row. Hence under failure the subsequent positive excesses total at most

    v=4k+171−⌊q₀/2⌋h(m)−(q₀ mod 2)min(h(m),32768).

As in lowmask.md those excesses total at least (12−q₀)max(0,5888−k)/2, using only the remaining visible packets. The enlarged rank price for the subsequent packets, in units of 32D′, is at most v plus the sum of 32(N(t)+64)−max(0,h(l)−k) over all occurrences with l<m. This gives the contradictions in many().

## At most two large rows

Take J to be all f contributing rows. Since f≥4 we have m≥2. The checker takes s≤min(44,2+8(m−1)). The weight on F is at least 6·5888. It is also at least 320a minus 2·18432 and the sum of 32(N(t)+64)−h(l) over all occurrences with l<m. This allows even the contributions of invisible packets at rows outside J. The larger bound suffices for the linear test. Thus it remains to treat a heavy support I containing every large row.

The enlarged observation on the rows in I alone has rank at most

    hot=⌊(2·18432+129195+2k)/32⌋.

Otherwise apply the second witness test directly to these rows, which can be checked for every possible support before setup. All other active packets have l<m, with the invisible packets costing at most 1280 in enlarged rank. In the rest of this proof discuss only visible packets outside I. Two independent native packets on even one sign give weight at least min(h(l),32768) each on their visible parts, by restricting to the pure sign and taking the groups as in middle.md. This also holds for three packets independent on one common sign. They can be tested simultaneously by the necessary masks in the last witness alternative, possibly using fewer masks when they have the same raw row.

When m≥4 take the least x with 2 min(h(x),32768)>3K+397. All packets with l≥x have joint rank at most one on each sign, since any two independent packets suffice for the heavy test. Their full readings cost at most 2048. Charge all remaining lengths l=1,…,x−1 by both sets of four occurrences, each costing N(t)+64. The checker shows D′<10a, impossible.

When m=3 there is at most one visible packet per such row since the two edge lengths would sum to ten. If there is no length-two packet, the length-one packets cost at most 4·(576+320). Otherwise choose one length-two packet. Any opposite-edge packet independent of it on either sign would supply at least h(2)+h(1) bits jointly using disjoint active columns, enough by the checker. Thus all opposite packets are in its span on both signs. Charge the chosen full reading at 2048. If 2h(2)>3K+397 this also captures all other length-two packets. The same-side length-one packets cost at most 4·576, or charge 4·(576+832) for both same-side lengths when the second test is unavailable. All cases contradict 10a≤D′.

## One visible slot on each remaining row

Now m=2. First, if any raw row supplies an increment on either sign over all other visible rows, use it directly. Fix the other visible native readings and all masks. A specified response recovers all this row's slots in F by mask inversion. The increment gives a packet with at least 5888 bits on those slots by the one-sign group argument. Since 2K+450≤h(2)=11776, this suffices. Otherwise on each sign the visible packets have rank at least six even after dropping any one contributing row. The packets outside I therefore have rank at least three on each sign, since one further row contributes at most three.

There cannot be an independent opposite pair because 2·5888>2K+372. As the rank is at least three and nonzero packets are nonzero on both signs, all outside packets are at the same edge. Thus D′≤hot+1280+4·576 and there are three outside rows independent on a common sign, giving weight at least 3·5888.

On the main branch require that the multiplier be supported neither just on the first two columns of C nor just on its last column. The four witnesses on these three masks then share a nonzero cell somewhere. Indeed they affect only the first two columns if they are on the left, or just the last column if on the right. A right packet of length one cannot be accompanied by an active invisible packet on the same row by the layout.

For any fixed nonzero value of one specified logical cell the bad-array count of rich.md falls to at most 2^(K−512). In the two-sign case take the same cone of rank-one tensors, imposing this cell by linear equations on the outputs. A solution is a nonzero tensor of a pullback vector and an inverse multiplier. For each projective pullback direction the cell determines the multiplier uniquely since the logical value is nonzero and hence a unit after packing. Thus this slice has dimension at most a−1. Concretely cover by charts normalizing one pullback entry to one. There the inverse multiplier is a rational function with nonvanishing denominator given by the cell, over the algebraic closure as well. The fixed cell remains a unit there. The sum of component degrees is at most the original degree by successive linear sections, retaining any component already contained. The grid proof therefore saves 128 factors of 16. On one sign the fixed projection similarly saves 64 factors of 256.

Listing the common cell and its location once thus costs at most 4K+10−3·508 bits for four arrays. The checker verifies that the last witness test works even with this rounded saving, using 422 bits for its probability and target price before the one-bit grid charge.

## The two sparse substitutions

Use these additional branches only for m=2 with at most two large rows. In each, set all other positions of the multiplier to zero before dropping its support indicator. The comparison therefore needs only the setup observations for the indicated columns.

* The last column alone uses at most six active packets since at most four nonlarge packets touch this edge and each large row adds at most one. Each slot touches at most two consecutive groups. The minor argument of quarters.md applies with degree ≤511.
* For the first two columns let n₁≤6 count the active packets at the first full column. At most four further packets touch only the partial column and they each use one group. The n₁ packets each use at most three consecutive groups. If n₁≤3 there are at most seven packets. In the minor argument choose the sign with at least five nonzero projections among the ten hypothetical supported vectors. Thus the minor size is at most five, its degree at most 3·767+2·255, less than 3·1024 as required. With n₁≥4 and either sign rank below ten use quarters.md just on the first full column. An arbitrary slot of a uniform active packet still has weight at least 5888 since it encounters eight consecutive planes and at most one top. Its single-slot detector thus works unchanged. If both ranks reach ten all ten readings are independent. One slot at the first full column suffices by direct mask inversion. The partial observation has enlarged rank at most 4·320+6·832, so its minimum-drop list costs fewer than 5887−170 bits.

Each sparse substitution contributes at most one uniform comparison, plus the main one. All tests concern the original prior with passing used only for its implications. A fixed choice of sufficient test is made before setup, except for the stated support alternatives in the proof. The bounds above, including a union over supports only in pricing the heavy case, fit the common exclusion.

## A residual test with 125 images

Combine the 122 choices of lowmask.md with the three additions above. Use [bill125.py](bill125.py) with eighteen lists and 1000 planes. The five response choices share a tile at most twice so allow five covered products at a tile. In the Hölder estimate of smallbill.md use 1.001 times (2²·3³)^(1/18), below 1.001·1.3. For individual cutoffs allow 3.003. The common exclusions fit 2⁻¹⁴⁶. With the same tilt and penalties, replace the fee before adding the D terms by (18·144+1000·1.59247360)/30. The sufficient ceilings at zero through five covered products are 51900, 47100, 42250, 37450, 32200 and 26350. The joint mass of passing this test with admission below 1/40 remains below 2⁻¹⁴³. The complement is unpaid.
