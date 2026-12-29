# Three joint late raw images per row for every request

Fix the request, ordinary point and returned root tuple in [everyraw.md](everyraw.md). For **each** X₂ row 23 through 28 choose three distinct bands using only these data. Each row’s triple jointly admits the uniform field upper comparison of everyraw.md, with structural zeros retained. A common removal below **2⁻³¹⁹** suffices. Nothing is retained across rows. Together with [grouped.md](grouped.md) this covers 108 products unconditionally in 13 lists. Run [threebands.py](threebands.py) and the earlier checks.

Use the nine indices of everyraw.md numbered locally 0,…,8, with touched native sets Gᵢ and whole sets Wᵢ. Write G for their union of touched sets, T=T₀[G], Y for the nine T₁ readings, X for the actual packed X₂ row. P is the first 256 big setup slots, E the exterior. Write a(J), q(J) for the sums over both big signs of the rank of the native rows J on E and on the full tape respectively. Put A=a(G), Q=q(G), p=Q−A. Use q without an argument for the field order.

## Two ways to pay for a band

On the earlier prior, suppose every specified X has mass at most q^(−1024h) on a common good submeasure. For a high band b let d_b be the drop in A on deleting b from E. By the first count of everyraw.md every b with d_b<8h works separately, with extra loss <2⁻²⁰⁰⁰. The sum of the six drops is ≤A. Hence A<40h gives two bands and A<32h gives three.

Here is a low-band supplement. At fixed T let x₊,x₋ be the big sign ranks of Y on the setup kernel, H=max(x₊,x₋). The conditional X atom is at most q^(−1024H) because the used segment of each product determines variation on one pure sign. Before imposing Y, the projection onto P of the kernel of T has codimension p summed over signs, by eliminating E. For each low band let l_b be the codimension of its projection there, allowing compensation on all other slots. These four fixed losses sum to at most p. Imposing Y increases any one loss by at most 2H. Thus any low band with l_b<6H works by the same count conditional on T, since its resulting annihilator depends only on T. In particular the minimum-loss band works on H>p/24. None of these tests conditions the atom estimate on the observed Y values.

## Whole-array count for small H

On the sign with smaller P codimension, at most ⌊p/2⌋, suppose the sign rank is x. Choose x basis indices for the restricted Y multipliers. Their touched native values have at most q^(1024·50x) possibilities, since each touches at most 25 blocks. With these fixed, every other multiplier belongs on this sign to a known span of dimension ≤⌊p/2⌋+x, the native annihilator on P plus those basis rows. Its determining big positions cost at most 6144 bits each by [marginal.md](marginal.md). All nine multipliers together determine every native product except at most the two partial blocks at the outer ends. Compare to the uniform T image of size q^(1024Q). For this choice of basis the mass is at most 2⁻⁵⁰⁰ whenever

    32767(Q−50x−4) ≥ 6144(⌊p/2⌋+x)(9−x)+500.

There are ≤512 choices. In particular if A≥32h and p≥24H, then p≥24x. It suffices to check

    32767(32h+24x−50x−4) ≥ 6144·13x(9−x)+500

because the left side in the preceding test grows faster in p even after replacing the floor by p/2.

## Building the high-band atom bound

Start with any ordinary middle product as defined in everyraw.md. Use h=2 from its marginal. Given a selected set K of size k, put J=⋃_{i∈K} Gᵢ, g=a(J), L=2|J|−g. For each unused i put

    n=|J∪Gᵢ|,  r=2|Gᵢ ∖ (J∪Wᵢ)|,  z=a(J∪Gᵢ)−g,
    u=a(J∪Wᵢ)−g,  v=q(J∪Wᵢ)−q(J).

Then v≥u≥z−r by allowing increments on E and counting the partial blocks. Append i whenever

    32767v − 6144(⌊(L+v−u+r)/2⌋+k) ≥ 500.

Gain one half. Gain two instead for a middle i if

    32767(z−r) − 6144(min(n,2n−g−z)+k) ≥ 500.

Indeed on holding T₀[J∪Gᵢ] the total projected P codimension before earlier Y equations is at most L+v−u+r and at most 2n−g−z. A single sign costs at most n before the Y equations. On the cheaper sign use the first test, or on both signs use the second. The annihilator after adding the earlier k readings is determined by T₀[J]. At fixed T₀[J] any specified new multiplier costs at least 32767v bits by recomposing its whole products. Counting its determining slots as above proves freeness except on mass ≤2⁻⁵⁰⁰ per sign. When the second test alone passes one may also append using that test. As in everyraw.md integrate in reverse order, dropping each successful rank indicator after use. Holding the true earlier readings in the affine integrations does not require the multiplier count conditional on those readings.

At termination put R=2|G ∖ (J ∪ ⋃_{i∉K}Wᵢ)|. Each unused i fails the one-sign test. Replacing v by u in its left side can only decrease it. Alternatively drop −u and the floor in the cost. Submodularity then gives

    A ≤ g + R + Σ floor((6144(⌊(L+r)/2⌋+k)+499)/32767),
    Q ≤ 2|J| + R + Σ floor((3072(L+r+2k)+499)/(32767−3072)).

The checker enumerates all possible stops. For each (K,h) it keeps an upper bound on g, starting with 2|J|. Try every z from zero to 2(n−|J|), even ignoring the one-sign requirement. Keeping the largest g suffices. Increasing g preserves any two-half gain at the same z. For a one-half transition, decrease z by the increase in g down to zero, preserving or increasing the new total while keeping the two-half test false for a middle row. At zero that test always fails. At each stop try every g through its upper bound.

The first bound always gives A<40h. Whenever it permits A≥32h, the second bound on Q gives an upper bound on p by subtracting 32h. For **every** x through that upper bound divided by 24 the checker verifies the whole-array inequality above. Thus H>p/24 except on the priced event. Use two successive minimum high losses and the smallest low loss in this case. The choices are made from the native matrix before setup.

## No ordinary middle product

Use the geometry of everyraw.md. At most 48 native blocks can be active, all touching an endpoint, and at most 26 lie outside either endpoint's whole set. For A<32 use one ordinary endpoint for h=1. If neither is ordinary, at most two active blocks remain, giving at least three zero-loss high bands. On a nonstructural row a visible 128-word marginal from [marginal.md](marginal.md) rules out X=0 except on the earlier removal and q⁻¹²⁸. Each such band then works by a unit cell.

For A≥32 take these alternatives.

* Q≥64 gives all six high bands jointly by the final exterior hash of everyraw.md. Either endpoint gains ≥Q−52 whole ranks through the complement of its whole set. The native rank on P per sign is ≤48, and 32767(Q−52)−6144·56≥500.
* 56≤Q≤63 gives two ordinary endpoints. Start with one and append the other on the cheaper sign through T and the first reading. Its whole rank gain is ≥Q−52 and the annihilator costs ≤⌊p/2⌋+1 slots. This gives h=2 and A<64.
* Q≤55 gives p≤23. Some endpoint has at least ⌊A/2⌋−4 whole ranks. Its multiplier escapes the projected native annihilator of dimension ≤p on either sign by the same count, so H≥1 outside the price. This also gives h=1 unconditionally. Use high bands of loss <8 and low bands of loss <6. At least three exist in total by the script.

The exclusions of [marginal.md](marginal.md) cost <2⁻³²⁰. At most 6(512+18) further sign or basis tests cost 2⁻⁵⁰⁰ each, besides the negligible zero-row, hash and band estimates from everyraw.md. Trim any hash variation excess on the corresponding marginal and lift to the original histories as there. This fits the stated common removal. The whole argument precedes L1 and L2 selection and uses their absence from the formulas of these rows.

## A joint triple on each row

In fact **the three chosen images on each row can be used jointly**. At any step with m high bands remaining, remove a band of smallest rank drop from the current exterior, keeping the previously removed bands deleted. As long as A<8hm this drop is <8h by disjoint support within that exterior. Its rank test preserves P,T and all previously removed bands, since compensation is restricted to the current exterior. Its annihilator is still fixed before X. Thus A<32h gives three successive high tests and A<40h gives two. Integrate the images in reverse order, dropping each successful rank indicator after use. Every high integration preserves all low images since they are functions of P,T.

The same deletion argument works for the sparse case using low bands. Start from the projected native kernel on P and require zero change on previously chosen low bands. The new codimension on the remaining bands is at most p because the defining equations simply restrict to fewer slots. Choose a smallest projection loss there, preserving all previous choices. Each such loss is at most p divided by the remaining band count. Imposing Y adds at most 2H as before. Thus the guaranteed low count max(0,4−⌊p/6⌋) when H≥1 holds jointly. Integrate these after the high images in reverse choice order. For A<32 with neither endpoint ordinary the same high deletion argument uses zero loss at each step. The six-image hash case already gives a joint law.

## The 108-image residual test

Apply [smallbill.md](smallbill.md) with the 13 lists above, replacing 768 by 864 in the fee. Each tile still contains at most three covered products since the sixty candidates for the eighteen extra choices have distinct tiles. With the same penalties, thresholds 52350, 47550, 42700, 37850 for n=0,1,2,3 suffice for the same 2⁻¹⁴³ joint bound. Run [bill108.py](bill108.py) alongside smallbill.py. This is a separate sufficient test and leaves its complement unpaid.
