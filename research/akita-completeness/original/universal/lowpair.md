# Two joint bands on response rows 0 and 3

For each r in {0,3} replace the one-band list of [lowmask.md](lowmask.md) by **two bands in a single list** on every input. Use the same conventions, including the possible factor two only at f=2. This supersedes the two individual comparisons. Run [lowpair.py](lowpair.py) after the earlier checks.

Use f on F as in [tworows.md](tworows.md). Choose both bands greedily as in [resample.md](resample.md), with step=9, a=⌊D′/9⌋, K=cost(a) and k=K+160. When holding different observations below use the indicated choices instead. At a=0 there is no exception. At f=0 the polynomial minor argument of [quarters.md](quarters.md) works twice with n≤4 even after projecting away the first selected band. For f=1 direct inversion still works with the increased K. If a complete native sign rank on C is below nine use the free sign on two bands when f≥2. The detector from tworows.md handles f≥3 with cost below 2·2⁻¹⁵² plus the negligible slot price. At f=2 use the same exact cancellation alternative as there. On its substituted branch 6·511<1024(9−6) still gives both bands by the minor argument.

Suppose both native ranks are at least nine and f=2. There are at most four invisible packets, so the packets visible on F give at least ten sign gains when processed first. The five shortest positive visible lengths on the two rows sum to at least 31 whenever there are five or more packets. Thus H≥31·5888−1 as in tworows.md, sufficient for the free-row test of resample.md at D≤1024+2·4352. This finishes f≤2.

## Witness prices

Assume f≥3 with both sign ranks at least nine. For the rest use all 22 columns C for H and packet lengths t, including the low digit on the right. Take p≥2⁻¹⁵⁰ and heavy threshold 2⁻¹⁵¹ over a fixed J of s masks. In [lowmask.md](lowmask.md) the quantile selection leaves at least p(1−44/128−1/2)>p/8 before taking each quantile. Thus the following tests work with setup price 2⁻¹⁷⁰ each.

* The one-free-row test requires H≥sk+135338.
* In the absence of a heavy big-sign affine hyperplane use H≥(s+1)k+6314. The affine differences identify F and leave one slot to be specified on the right.

In the heavy case use a support I of at most two masks by [otherend.md](otherend.md). On any specified subset of j masks in J outside I, conditional event mass at least 2⁻²⁴ occurs on mass at least 2⁻¹⁵² of the other masks. The full low-pivot test of lowmask.md then works with j+1 witnesses costing 33 bits apiece, since even the final pivot has a binary support bound of 2⁻⁹⁸. Thus H≥(j+1)(K+33)+322 suffices on this subset. For two rows with disjoint active columns use just two witnesses and require both masks to change binary supports, so H≥2K+372 suffices as in otherend.md. There is one test per possible support. The low-p branch is paid once per band.

## Rank bounds

Apply the staircase in [middle.md](middle.md) to (t,t) instead of (l,t) using the first test with budget 135339. The checker gives D≤31098 under failure. As in lowmask.md let m be the least length with h(m)≥2K+450, now at most six. Call a raw row large when it has an active packet of length at least m. Each such row alone suffices for the heavy case if outside I.

With at least three large rows prescribe three to rule out the heavy case. Choose these rows to include the rows of three packets of positive sign gain among the active packets of length at least m, processed first, or all those positive packets if fewer. When m=1 use all packets with positive gain and their rows. There are at least nine such packets since each contributes at most two ranks, hence at least three rows. Each yields at least 5888 bits and the second test works. For m>1 three positive packets already suffice by the checker. With fewer, the initial sum of sign ranks q₀ is between two and four. The initial weight is at least

    H₀=⌊q₀/2⌋h(m)+(q₀ mod 2)min(h(m),32768).

Include those complete readings before further increments. Add all rows with positive subsequent excess over k. Under failure of the second test the total excess on subsequent readings is at most v=4k+6315−H₀. It is at least (18−q₀)max(0,5888−k)/2 by sign gains. As in lowmask.md the enlarged rank then satisfies 32D′≤32768q₀+B(m)+v, impossible in many().

With at most two large rows use all contributing masks on C. There are at most min(44,2+8(m−1)) of them and m≥2. The two lower bounds on total weight in few() come from 18 sign gains and from subtracting at most 12544 bits per large row and the losses on all shorter packets from 32D′. They suffice for the second test. In the heavy case I contains every large row. The enlarged rank on I alone costs at most hot=⌊(135339+2k+25088)/32⌋, since otherwise the first test applies to this subset alone. As in otherend.md that test is chosen before any sampling if it applies to any such subset.

For m≥3 use the least x with 2 min(h(x),32768)>3K+425. Any two packets outside I with lengths at least x and independent on a common sign suffice by the heavy case with j≤2. Thus these packets cost at most 2048 in enlarged rank. The eight occurrences of each smaller length cost at most N(t)+64 each. This contradicts D′≥9a.

For m=2 the outside packets have length one and rank at least three on each sign, since each of the two rows in I has at most three packets. An independent opposite-edge pair would suffice by the disjoint test. Consequently they are all on one edge, costing at most 4·320. Whenever 9a≤hot+4·320 the weight of three packets independent on one sign suffices by the heavy case. This finishes the comparison.

## Residual test

The two new lists have combined exclusion below 2⁻¹⁴⁷ including the L1 factor by charging four low-p terms of 2⁻¹⁵⁰, the support unions, and the earlier detector and cancellation bounds. With the 125-image bound of otherend.md and the three additions of [bothends.md](bothends.md) the common exclusion still fits 2⁻¹⁴⁵. The 21 lists now cover 130 images or 1040 planes. The tile and Hölder factors in bothends.md are unchanged. With fee (21·145+1040·1.59247360)/30 the same six residual ceilings still work, by [bill130.py](bill130.py). The joint mass of passing the test with admission below 1/40, or passing and exhausting L3, remains below 2⁻¹⁴³. The complement of the test remains unpaid.
