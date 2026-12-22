# Direct pricing with two quotient windows

Use the exact price and notation of [pooledcost/lastrow/price.md](../lastrow/price.md), its early-coin restrictions, high and opening comparisons and eligible layouts. Start with the assigned prices.json. The changes below are estimates for the same honest proposal. In particular the original 8W_j subtraction, image energy bins, parity polynomial, allowance, excess, rejection branches and proof are retained.

## Partial B0 windows

In any active B0 slice b the eleven width-256 high quotient planes begin at native chunk 8·140+3+11b in S1 row 109. Intersect that interval with any big slot of eight chunks. Let w be the number of planes, t=1 when one is the top plane, and a the first chunk offset. At channel (48c+k) mod 1024 of slot c use shifts 8k−s mod 128 where 16a≤s<16(a+w)−7. The eight output times then use only these planes. This is the construction of [pooledcost/slice/channel.md](../slice/channel.md). The proof also works when w is below six. Here are the details needed to extend that calculation.

The ordinary product has 255 joint uniform high words and one zero on its local good fibers by [pooledcost/slice/README.md](../slice/README.md), with bad mass below 2^−199. Let n=16w−7. Fix the exact subset of the support outside the n shifts. For the M remaining completions the averaged outside sign factor is common at fixed setup and can be dropped in modulus. Apply Cauchy to the inner support and sign average and only then dominate its nonnegative square by the independent 32-bit grid at density (2^32/q)^255. This removes arbitrary offsets from portions of the slot that depend on the observed words.

With J active logical lanes in an L1 label, divide each lane by its own common power of two. The inside support difference maps injectively to a binary polynomial of length at most 16w by multiplication by the nonzero lane filter of degree at most seven. There is no wrap after reindexing the retained shifts. With J≥2 retain J−1 lanes avoiding lane 15. By the single-word estimate of [pooledcost/slots.md](../slots.md) and Hölder over those lanes, the sum over second supports at a fixed first support is bounded by

$$
 A_J=(1+(19/25)^{J-1})^{16(w-t)}
       (1+(91/100)^{J-1})^{16t}.
$$

For J=1 this is just 2^{16w}. For labels divisible by four, the full grid is independent modulo four including the top plane, and the product can survive only at the w possible terminal holes, so take A=2^w. These arguments need only n>0. They permit all intra-word digit dependences of the original law.

Summing the square roots with weights M/2^98 gives the bias bound
$$
 \min\left(1,\sqrt{A(2^{32}/q)^{255}}\,2^{-98}
  \sum_{d=0}^{\min(31,128-n)}{128-n\choose d}
                   \sqrt{{n\choose31-d}}\right).
$$
A zero completion count contributes exactly zero. For non-divisible labels telescope the decreasing J bound with C(16,J) rank_mass(8J) capped at one, as in [pooledcost/slot_bound.py](../slot_bound.py). Use the original zero-label losses and moment weights of [lowcost/tailsingle.py](../../lowcost/tailsingle.py) for the first and second centered moments. The comparison is local to a single chosen slot, before using other known restrictions. The previous proof applies at each fixed passing L0 draw.

The following are ceilings for the two raw second norms of the conditional mean deviation from 4816 and conditional second centered moment deviation from 157352. All direct price choices use w≥5. The aggregate low bound uses first norms at w≥2. [slice_check.py](slice_check.py) verifies the shifts, computes the formula and cross-checks the previous implementation wherever its square-root helper has strictly positive inputs.

| w | t | First | Second |
|---:|---:|---:|---:|
| 5 | 0 | 2.699379 | 25188 |
| 5 | 1 | 6.196794 | 60633 |
| 6 | 0 | .295046 | 2736 |
| 6 | 1 | .675392 | 6591 |
| 7 | 0 | .030222 | 279 |
| 7 | 1 | .068971 | 671 |
| 8 | 0 | .002938 | 27 |
| 8 | 1 | .006682 | 65 |

The new width-five slots occur at c=140 for b=0 and c=148 for b=5. In particular the second slot for b=5 can price physical group 60 even when the b=5 primary covers group 57. Only pre-setup choices decide whether the additional price is useful.

## An earlier B1 window

Let A be the live S1 row residues modulo eight through row 108, d the number modulo four. For d≤2 retain the free-position proof of [pooledcost/lastrow/README.md](../lastrow/README.md) whenever J3 or J4 there is empty of occupied root columns. Its proof uses exactly this freedom and d≤2. The fact that a missing residue implies freedom was one sufficient test. This step supplies the T1[109] window, equivalent to adding residue five to the marks. When neither set is free, outside the two chosen-column exceptions, both residues 3 and 4 are live and B1 group zero is active, since the six slots of an occupied column in J3 lie in row three.

There is at least one live response row r<60 outside the third chosen-column exception. If r<27 take 16 cells at physical group 22. If 27≤r<55 take group 23. These are the B1 high coefficients of T1 rows 0 to 26 and 27 to 54, respectively. For r≥55 the residue of r is one of 7,0,1,2,3. If the first active root slice is at least three, all active S1 slots of rows 55 through 81 are fixed before setup. Indeed active T0 slots start at row 82 or later, and no nonlinear suffix enters there. We can then use the same argument at group 24 on this branch. Otherwise charge no early window in this last case. In the full eight-slice case always allow the last case without group 24.

For any one of these chosen groups use the two-early-B1 proof of [pooledcost/twosides/setup.md](../twosides/setup.md). Its hypotheses are fixed S1 multipliers and at least one nonzero, both met before setup. The 255 high coefficients are jointly uniform on their own good fibers with loss below 2^−95. Each physical cell reads a single plane of 128 words. If one is the terminal zero, the comparison density on the independent radix-16 grid is at most 16(2^32/q)^127, hence at most 16 times the previous T1 density. Apply this only to the nonnegative squared conditional mask deviation after discarding the other block factors as in [lowcost/low_charge.md](../../lowcost/low_charge.md). The second norms therefore cost at most four times the T1 numbers, .000000772 and .045476. No other independent projection is assumed.

For d≥3 keep the earlier calculation with no additional fee.

## Pricing and selection

The old marked event lines apply with additive error
$$
 e=(\mu-4)_++(\nu-157352-23273)_+/1700
$$
where μ and ν refer to the first and second moments centered at 4816. By LastWindow.event and SharedError.allowance, bounds b_1 and b_2 on their respective second norms of error imply
$$
 \mathbb E e\le b_1^2/16+b_2^2/(16\cdot425\cdot23273).
$$
All aligned price slopes are bounded by 14,246,000 after the opening comparison. Use this multiplier for every marked error before upper chords and roundings as in [pooledcost/lastrow/price.md](../lastrow/price.md). The T0 and T1 allowances from there cost at most 4853 in total, and the B1 allowance at most one for a chosen group of 16 cells.

At each fixed early layout retain exactly the earlier group price tables. For each pair of groups, evaluate all options to add none, either or both available B0 windows of width at least five and use the least cost including the respective rounded 16-cell fees. Use the same T0 and F0 positions as the earlier enumeration. For less than eight slices take the first active slice. With eight, all slice windows are available. For each slice maximize over candidate active rows and possible earlier marks. Then choose the least of those maxima. Every active slice has an eligible row, so this last minimum is valid even with shared setup. These choices depend only on structural data and pre-setup coins. The script considers an enlarged set of cases and makes no assertion that a maximizing tuple can be realized.

The maxima before adding the common 4854 are 144649612217 for one through seven active slices, 140724562666 for eight, and 99403674103 from the old calculation at d≥3. The first is from d=2 with residues 5 and 7, candidate row 2 modulo 64 in slice one. The resulting upper price is 144649617071. See [direct.py](direct.py) and [direct.log](direct.log). The calculation in [fixed_price.py](fixed_price.py) omits the B1 refinement and separately gives 11.815378126.

Use the old selected exceptional bound 216·10^−12, adding the raw B1 loss times 1.000421. Even allowing three such losses the result is below 217·10^−12. The number of B0 slices in the union remains at most eight, since both slots use the same local ordinary-product comparison. The common pointwise floor remains −62,000,000,000. The earlier good bound holds uniformly at each raw passing L0 value. First-passing transfer therefore costs only the L1 factor 5000000001/5000000000 from [pooledcost/guards.md](../guards.md) on this part. Use
$$
 \int E\le\frac{5000000001}{5000000000}(144649617071+62000000000)
       +(512000000000+62000000000)\frac{217}{10^{12}}
       \le206649617237.
$$
Here E is the old nonnegative additive allowance, with E equal to scale minus the floor on exceptions. At every prefix the conditional pooled price is at most 8V−62000000000+E. QuotientWindows.universal gives the claimed 11.814468762 by PooledColumns.integrate. This remains far above the required diagnostic. It is an expected charge bound and supplies no probability of the maximum test.
