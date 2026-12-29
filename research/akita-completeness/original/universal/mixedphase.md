# The two last opening rows on arbitrary repeated blocks

Use the repeated nonzero native block of [rowphase.md](rowphase.md), with no further restriction on the request or query. Outside joint exceptional mass below **2⁻¹⁸⁵**, each of X₂ rows 14 and 15 supplies a marginal comparison of all its ten T₂ products by independent uniform field products. This applies on the reached submeasure, with no selection factor. There are two comparisons. Neither retains the other one. See [mixedphase.py](mixedphase.py), [strip15.md](strip15.md), [initial.md](initial.md) and [repeatH.md](repeatH.md).

## Two sources of entropy

Fix the returned root mask. On the full setup (before holding any observations) let d be the scalar rank of the five fixed products F=T₁[0:5] and p that of (F,t), where t is the one common native product. These ranks are multiples of 1024. Either d=0 or d≥2048 by any one nonzero short big multiplier. Also d≤p≤d+2048. If p=d+2048 the two readings F,t are independent.

The **raw** source in row 15 uses the local big positions j=32,…,63 of a band. These are the last 1024 words of F[0], the three complete products F[1:4] and the first 1024 words of F[4], expanded to packed radix-16 cells. They have rank at least d/2 on the prior setup by strip15.md. Indeed the image of F splits into its two big signs and one has dimension at least d/2. On that sign taking the requisite halves is injective. Thus each array costs at most q^(−d/2) in prior mass.

For the **opening** source in rows 14 and 15 take local big positions j=4,…,25. They are the 11 openings of X₁ rows starting respectively at 66 and 98. In each list there are eleven different phases of t, and these openings determine the recomposed extension values by unpacking. By the short-digit atom of repeatH.md, at the independently chosen L1 point outside its two-axis exception, each prescribed array costs at most

    A=8^(11·128·8)/q²⁰⁴⁸.

Indeed the high-axis convolution on the eleven phases is invertible and the eight low digits on an injective face are determined given the other eight at each of the 11·128 sites. The remaining possibilities determine t. This holds for any fixed good point, with the same point exception for both rows.

## Projection through the previous observations

For row 14 hold just t at fixed L1 point. All its multipliers, from X₁ rows 64 through 95, are then fixed. In row 15 hold t,F, the eleven sums W from [repeated.md](repeated.md) and the upper setup product with Z₀, costing at most 2047 additional scalar equations for that last observation. These fix the true A₀,B₀,D₀ readings. Hold the first four big setup slots, hence the first-layer D₀ branch of root compression, and the first formal product on the negative bits of the B₀ reductions, costing at most 255 more scalar equations for this product. Thus both layers of compression are fixed. On a test using only the raw source, holding the first 32 slots instead suffices and no formal compression cost is required. X₁ and all of X₂ row 15 are then fixed. Neither row uses the L1 response or L1 selection.

In each band of a row vary just the big positions of the indicated sources and, in row 15, correct W by a fixed big-ring-linear section using [640,1408). Impose t,F and the other scalar constraints as described. For row 14 only t is needed and no correction. A single band's variations change no other band. These affine directions thus suffice for the ten products simultaneously. For the rank price of a failed band there are fewer than 2q^(64s) nonzero dual choices with s=1 or 2 active small signs. The pullback on the chosen positions must lie in a sum of a big-ring submodule of scalar dimension at most p and an extra space of dimension e. For row 14 use 2048 instead of p. For row 15 the submodule is fixed independently of t and F. The extra space depends only on fixed data and, when used, the repeated 256-word reduction y of B₀. In particular the root high restriction uses the fixed Z₀. The multipliers of the compression product are determined by y alone.

For a fixed dual the number of possible packed source arrays is at most

    2^(4p+(8/s)e).

To recall the single-sign count in strip15.md, before the e restrictions the intersection with one pure small sign has scalar dimension ≤p/2. Choose determining big positions separately on each big sign, at most p/1024 in total. Each projected position records the first eight small cells combined with the next eight by the big sign. For pure small-sign data only 8·64 independent coordinates remain at each such position. The e restrictions add at most e dimensions. The multiplication pairing identifies the pullback invertibly with the active projections of the packed multipliers. Packing on a small sign is invertible in the raw pairs x±ιy, with ι²=−1. Indeed for one group of four such pairs the singleton is unchanged and on entries 1 through 3 the map is identity minus the chosen square root times reversal, by Stock.pack. As ι²=−1 this is invertible. Each determining raw pair coordinate has at most 256 possibilities and determines both short digits. For two signs unpack directly at four bits per coordinate.

## Choice of sources

Use only the opening in row 14, with p replaced by 2048, e=0 and atom A. In row 15 use the following cases.

* When d=0 use the opening, p=2048 and e=2047+255. On the earlier marginal y is uniform at fixed t except for the native exception <2⁻¹¹³⁶ of initial.md. The eight slices agree, so the result there applies to this common reduction. Sum on the good t event with its conditional weight q⁻²⁵⁶ for each y. At every fixed y the array list is fixed independently of t, hence its cost is bounded by the list size times A. This does not require t uniform after other observations.
* When d≥3072 use the raw source with p≤d+2048 and e=2047. Use its unconditional atom q^(−d/2). The same proof at d=2048 works if p≤3072.
* In the remaining case d=2048,p=4096 use both sources together and e=2047+255. The joint atom is at most A q⁻¹⁰²⁴ by independence of t and F on the prior. Allow all q²⁵⁶ choices of y by a direct union, without a conditional assertion on F.

For every case the failed band costs less than 2⁻²⁰⁴⁸ after the dual count, in addition to the common point and native exceptions. The script sums these costs. On good leaves the actual ten outputs are uniform together, so a nonnegative comparison follows by dropping the other indicators only after applying their necessary implications.
