# Low energies from the quotient, with missing coefficients

Use the [single-slice law](README.md) with no extra observations, the [conditional low moments](../../lowcost/low_charge.md#a-conditional-moment-from-one-channel) and the [single-slot argument](../slots.md). At any nonzero root fix an active slice b before sampling, for example the first one. Take the following S1 column c in row 109.

| b | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| c | 141 | 142 | 143 | 145 | 146 | 147 | 149 | 150 |
| w consecutive planes | 6 | 8 | 7 | 7 | 8 | 6 | 8 | 8 |
| Contains the top digit | yes | no | no | yes | no | no | yes | no |

For each $k=0,\ldots,15$ use the L1 low cell at S2 slot $48c+k$ and its channel $(48c+k)\bmod1024$. Write B for the entire low energy of this channel after a prospective raw L2 draw, including all 30 blocks. Use balanced residues through failures. At each prefix put
$$
 \mu=\mathbb E_m(B-4816),\qquad
 \nu=\mathbb E_m(B-4816)^2,
$$
where m denotes only the L2 masks. On raw reached prefixes with this slice's good rank event G,
$$
 \|1_{R_2\cap G}\mu\|_2\le0.676,\qquad
 \|1_{R_2\cap G}(\nu-157352)\|_2\le6591.
$$
Consequently the selected probability of reaching L2 with $\mathbb E_m B\ge6000$ on **any of these 16 channels** is at most **5,218 parts per billion**. This concerns a conditional mean. It is neither a tail on individual proposals nor an assertion about every channel. Widening the union to several slices costs the sum of their separate bounds. The slots can coincide with other previously available sources.

## Keeping only part of the support free

At fixed early setup-independent choices through L0, on the raw extension, expand the squared conditional mask character using two independent copies of the L2 mask in the indicated block, just as in [the single-slot estimate](../slots.md#average-the-second-mask-difference). For nonzero logical label y on 128 L1 digits write J for the number of its active lanes. After dropping the other L1 mask factors in absolute value, bound the integral of the modulus of the row-109 factor on G. All stops are removed on the nonnegative square before this expansion. In particular G depends only on the setup. No later stop reweights individual signed terms.

The w planes correspond to $16w$ consecutive rows of 16 lanes. Each lane sees the same eight consecutive tap indices. At $n=16w-7$ shifts **all** those indices lie within these rows. In fact if the first chunk of the w has position a in the big slot, take shifts $8k-s\bmod128$ for $16a\le s<16(a+w)-7$. The row for tap u at this shift is exactly $s+u$, with possible negacyclic sign. The leading and trailing missing slots are unrelated to these reads. Even if their values depend on the chosen slice, they cause no loss below. Within each selected chunk there is one zero at the end, in lane 15.

Partition the $2^{98}$ legal colex supports by their exact subset D **outside** these n shifts. Given D with $M_D>0$ completions, the completions have equal weight. The phase factors for the outside signs have modulus at most one after averaging, independent of which inside completion is chosen at fixed setup. Drop them. All remaining inputs come from this slice's 255 high words. Apply Cauchy to the conditional mask average and its conjugate, integrating its squared modulus on G over the earlier tape. Dominate this nonnegative square on the local fiber by $\rho=(2^{32}/q)^{255}$ times its independent word grid expectation. This comparison applies before the signed expansion on the grid.

On expanding, two inside supports have a binary difference d supported on the n shifts. In an active lane divide the tap labels by their greatest common power of two and reduce modulo two. The binary response of this filter to d has length $16w$ and determines d. Indeed it is the ordinary product of a fixed nonzero binary polynomial of degree at most seven and the difference polynomial of degree at most $n-1$, using s as the ordering of shifts. All terms fit. There is no reduction identifying distinct degrees. Negacyclic signs disappear. At a retained one of that product the original word character is nonzero modulo 16.

If $J\ge2$, use $J-1$ active lanes avoiding lane 15. In each such lane, a one in a lower plane costs $19/25$ and a one in a top plane $91/100$ by the [single-word calculation](../slots.md#a-single-field-word). This permits the dependence of digits of one word. Write t for the number of top planes, zero or one. At a fixed first support each product determines the second support. Thus Hölder applied to the sum over second supports bounds the sum of absolute grid characters by
$$
 A_J=\left(1+(19/25)^{J-1}\right)^{16(w-t)}
      \left(1+(91/100)^{J-1}\right)^{16t}.
$$
Use this formula also at $J=1$, where $2^{16w}$ trivially suffices. At fixed D the square before the density is at most $A_J/M_D$. When every y label is a multiple of four, the grid is independent uniform modulo four across all digits, including the shifted top digit. Thus one active lane suffices, even lane 15. A surviving character requires its product to vanish except at the w possible padding sites. Take $A=2^w$ instead.

Taking square roots within each D and then weighting by $M_D/2^{98}$ gives the bias bound
$$
 \min(1,\Lambda\sqrt{\rho A}),\qquad
 \Lambda=2^{-98}\sum_{d=0}^{\min(31,128-n)}
 \binom{128-n}d\sqrt{\binom n{31-d}} .
$$
This only uses an upper bound for each $M_D$. It never substitutes a uniform full support for a truncated colex draw.

## Moments and price

For a physical Fourier label divisible by four use $2^w$ above whenever the logical label is nonzero. Otherwise use the [lane-count bound](../slots.md#how-often-few-lanes-remain) to average the decreasing bias bounds over the two L2 masks. The zero logical label is charged as before by the collision bound. The [resulting arithmetic](channel.py) takes the square root of each bias when bounding the prefix second norm. It uses the original Fourier weights and losses for the first two moments, with the reference centered second moment 157352. [The log](channel.log) includes the actual shape of every slot, both top cases for every width and all numerical ceilings.

After restoring the [early selection density](../guards.md) the stated tail bound follows from
$$
 1.000421\cdot16\left(2^{-199}+(0.676/1184)^2\right)\le5218/10^9.
$$
[SlotDeviation.any_high](../pool/modules/SlotDeviation.lean) proves the implication for arbitrary weights from the moment hypothesis, with x set to the deviations on the good reached event and zero otherwise. The 16 identical rank charges overcount the single failure. The physical placement and Fourier estimates are written arguments.

For use with [the integrated pricing method](../coupled/README.md#pricing-a-common-event), exact means and variances need no additional cut on these new channels. Let $\sigma^2\ge157352$ and $\sigma>0$. For $4ab\ge\sigma^2$, $a,b\ge0$, on any event of conditional mass p,
$$
 \mathbb E_m[1_{\rm event}B]\le4816p+(a-b)p+b+
       (\mu)_++(\nu-157352)_+/(4\sigma).
$$
[SlotDeviation.price](../pool/modules/SlotDeviation.lean) gives this inequality. The last two summands are also a sufficient additive error on the ordinary mean bound. For $\sigma=425$ their raw integrated cost on the stated good event is at most $0.676+6591/1700$. This allowance is in energy units. Using it for a nonlinear price requires an additional bound on the slope.
