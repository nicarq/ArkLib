# The unrestricted two-side sum

Start from the raw earlier law of [README.md](README.md). Condition on pre-setup coins including a passing L0 response. Integrate over setup, one L1 proposal, the fresh point and one prospective L2 mask set. In a gain estimate at a physical position give a stopped path zero energy. If a gain is proved on an enlarged nonnegative energy extension, this is safe. Choices between marginal gains depend on the input and pre-setup data alone. A test on a later random observation, such as the number of active singleton lanes, is used only inside a bound uniform in that observation.

## Initial gains

Write g=floor(p/16), the index of one of 64 groups of sixteen physical sides. Each bound below is in savings from 14336 per side. Take the greatest applicable saving, never add overlapping savings.

* A T0 slot in S1 column c gives group 3c modulo 64 at 9519. Use the conditional mean error .001734790 in [pooledcost/slots.md](../slots.md) and [pooledcost/lastrow/price.md](../lastrow/price.md), so a gain of 9519 is conservative. The same slot gives group 3c+1 at 7801 by [middle.md](middle.md). Its row r gives E1 groups 2r and 2r+1 at 8231 by [pooledcost/twosides/setup.md](../twosides/setup.md). This last mark also works for r=109.
* A live T1 row r through 108 gives the eight groups starting at 28+8r modulo 64 at 9519 by [shifts/argument.md](../../shifts/argument.md) and [pooledcost/twosides/setup.md](../twosides/setup.md). Any remaining channel either has an additional live source, covered separately by this stronger estimate, or all the earlier T1 cells there are zero. This is decided before setup.
* The ordinary set [0,64), [432,752), [768,832), [840,1024) gives 2266 and [192,224) gives 2065 by [counts.md](counts.md). If an early B1 high product uses fixed S1 multipliers, give 9519 when active and 2266 when inactive, by [pooledcost/twosides/setup.md](../twosides/setup.md) and [counts.md](counts.md). This gives 2266 unconditionally at groups 22 and 23. A chosen nonzero response row r<60 adds a full mark of 9519 at group 22 for r<27 and at 23 for 27≤r<55. When the first active root row is at least 384, all active T0 slots start at row 82 or later. Then the same B1 argument gives 9519 at group 24 if r≥55.
* The last T1 occupies [64,192). If either J3 or J4 in [pooledcost/twosides/setup.md](../twosides/setup.md) is free of occupied root columns, give all eight groups 9333 by that proof. Otherwise on the good early event both rows 3 and 4 are live, group 22 is active, and each of their E1 windows has at least four variable logical positions in distinct packing orbits. At least u=1−(2^32/q)/8−11/q^4 of the mass makes each such digit nonbinary. By the linear bound G_t≥t G_4/4 on t≤4, use 2159u>1888 on [96,160).
* Every p in [416,448) reads an E1 cell of row 109. A fixed active B0 slice puts its 256-bit planes at the same sixteen consecutive E1 times in that row across 32 columns. At any one time all of these bits can vanish only when all sixteen corresponding field words are zero. On the local good reduction the union costs at most 16/q^16, plus the reduction exception 2^−12000. The row has a zero Boolean vertex in padding. Thus all sixteen time polynomials vary off this event. These sixteen positions lie in distinct packing orbits, since the two logical indices of a pair differ by at least 62. By G_t≥t G_16/16 and G_16=4508, use 3944 at groups 26 and 27. This extends the four-singleton argument of [pooledcost/twosides/setup.md](../twosides/setup.md).
* For the three uncovered A1 high groups 15,18,21 use 3582,4204,4205 respectively on the separate good early event proved below.
* The F0 side of each physical column is covered by the active B0 reduction. For one through seven active slices the chosen edge starts at S1 column 152 when the first active slice is zero or one, otherwise 153. Use 32 consecutive columns, at groups 3c modulo 64. Off the edge c is between 153 and 183. Use 7430 from the 6906 mean of [pooledcost/coupled/side/conditional.md](../coupled/side/conditional.md). The edge group c=152 or 184 receives average gain 6991 over its complete sixteen sides by [pooledcost/twosides/bits.md](../twosides/bits.md) using that active slice. Each comparison at the edge in the enumeration uses the entire group. For eight active slices take start 153 and gain 7188 from the 7148 mean. The edge choices of the conditional proof still select this side because off-edge c is independent of the active chunk. For the additional-row test, when two specific active slices are known, each of the two possible edge groups can use its own whole-group bit estimate when applicable.
* From the first active B0 slice use each quotient window at width w≥2 from [direct.md](direct.md). If b_1 bounds the first moment error in second norm, the saving is at least 9520−ceil(b_1+14336·2^−199) on group 3c. On group 3c+1 use [middle.md](middle.md) at n=w−t lower planes. Use all slices for these windows if all eight are active. See [slice_check.log](slice_check.log), [b0mid.log](b0mid.log) and [stronger.log](stronger.log).

The common early bad event has mass at most
$$
 e=2^{-41}+2{64\choose3}/2^{35}.
$$
Use the original cancellation and two sparse-lane counts of [pooledcost/twosides/README.md](../twosides/README.md). This is a bound on raw early failures intersected with a coefficient pass. No conditioning on a rare setup projection enters this mass.

## A1 corrections

Use [pooledcost/twosides/last.md](../twosides/last.md), the section A1 high quotient from an early live row. The earlier choices of occupied root column, directions and interior shift exclude at most
$$
 a=1441\cdot1442/(2\cdot2^{29})+2^{-25}
$$
on the raw early law. With those hypotheses, for two different five-shift assignments in the indicated row the same 64 high-coefficient differences are jointly uniform on the original tape. Likewise for the two signs of the auxiliary shift. These are positions 64 through 127 of one logical cell in 64 disjoint orbits. Uniformity of the differences uses cancellation of every other row, including the setup-dependent suffix. No independence of an offset from the difference is needed.

Call a position hard if its digit is 0 or −8. Two hard representatives have digit difference zero modulo eight. For plane l put D=16^l. Biasing the balanced representatives by the same constant makes their digits ordinary digits shifted by eight, so their integer difference belongs to [1−D,D−1] modulo 8D. The field difference may include a wrap of q in its canonical representation in [0,q). With s=q mod 8D, the union of the two residue intervals therefore has size at most
$$
 2D-1+\min(2D-1,s,8D-s).
$$
Multiply by ceil(q/(8D)) and divide by q to get p_l. In particular this charges the overlap of the two intervals just once, which matters for planes 4 and 7.

Let H be the number of nonbinary logical positions in these 64 places. For t=1 through 32, the event that two assignments both have H<t requires at least 66−2t common hard positions. Its probability is at most z_t, the binomial upper tail with 64 trials, probability p_l and this threshold, by the joint uniform difference. For M assignments use PairOrbit.total as in last.md to bound the mean chance of H<t by
$$
 \min(1,\min_{1\le j\le M}[(j+1)/(2M)+(M-1)z_t/(2j)]).
$$
For each colex layer with n≥117, if k' of the first five sites are selected and k'>0 there are M=2^{k'}C(5,k') assignments. The support count is C(5,k')C(n−5,k−k'). If none is selected the auxiliary two-sign count pays success at least (1−z_t)/2. Use the lesser of the same-row and distinct-row multiplicities from last.md. The resulting unconditional lower probabilities P_t are calculated separately for each t.

At fixed source use the count bound for min(H,32) disjoint marked sets. Therefore the total expected gain is at least the sum over t of (G_t−G_{t−1})P_t. [quotient.py](quotient.py) evaluates this for l=1,4,7. Dropping all three marks on the separate bad event costs at most 16(3582+4204+4205)=191856 times its mass.

## Covering the minimizing cases

For one through seven active slices use the smallest active root row i. Enumerate every i<1024, every possible chosen response row r<60, and both cases of the free-address test. For eight active slices take an active i in slice two. The possible starts floor((16768+11i)/256) in the first seven slices have no common residue modulo eight, as checked in [total.py](total.py). Therefore at least two different residues occur there. If a second one is needed, enumerate all choices other than the first. These are tests on a larger set than the actual possible inputs. The split group [832,848) has ordinary gain on its final eight positions when it lacks another whole-group gain.

The first scan in [stronger.py](stronger.py) gives minimum 6178112 before exceptions. Only 24 of 122880 one-through-seven-slice layouts fall below 6292232. All have i in {97,103,836,1022}, r<55 with residue five and a free address set. The eight-slice minimum is 7726960. For each of the 24 cases, if a second active root row j exists, add its T0, E1 and live T1 markings and its own active B0 coverage. The edge estimate uses a complete group. Enumerating every j>i gives minimum gain 6300096. There is no need to assume more about inputs with three or more active rows.

For the remaining single-active-row cases [384,400) and [832,840) have received zero. The following two arguments pay them.

### The first compression high coefficient

Condition on the sole active T0 image, then on the reduced B0 product of its slice. On a fixed T0 fiber the latter is a fixed linear observation. Together the two observation row spaces have dimension at most 2048+256=2304 over the base field. The B0 reduction is uniform on its local T0 fiber outside mass 2^−12000 by [pooledcost/twosides/setup.md](../twosides/setup.md).

The first F0 compression high quotient starts at scalar 50688+65536+8192 of the S1 suffix. This is column 188 offset 1536. Its first four width-128 planes fill that column. As in [pooledcost/twosides/last.md](../twosides/last.md), for h=0,4,8,12 consider the coefficient of degree 128+h in the length-128 formal compression product. With the observations fixed its tape pullback is binary up to sign. On every native input chunk the entries at i>h read y_{128+h-i} in the negative bit input y. Hence the pullback determines both runs h+1 through 127 in the two halves of the active slice's reduction on all 32 bit planes. That recovers at least 230 complete field words. At fixed T0, at most 2^2304 binary pullbacks up to the fixed sign belong to the observation row space, by scalar pivot projection. The failure probability is at most 2^2304 q^−230 + 2^−12000 < 2^−5000. On the remaining fibers translation makes that high coefficient uniform.

All four initial base-eight digits vanish with probability at most (1+floor(q/4096))/q. Thus each singleton lane of column 188 is active outside this probability plus the rank error. Its low group contains [832,840). Use the four lane payments in [counts.md](counts.md), giving inactive lanes zero. Their expected total divided by four exceeds 2309. This proof needs no unoccupied early setup columns when there is only one active root row.

### B1 group two

For i=836 or 1022 all active T0 slots start after S1 row 81. Thus the fixed-multiplier B1 comparison already used above gives at least 2266 on [384,400), including the inactive case. For i=97 or 103 all eleven T0 slots occur in row 69 of B1 group two.

In this latter case condition on the one active image T0. The S1 multipliers of rows 55 through 81 are now fixed. In either component of the big ring, if row 69 lies in the span of the fixed root row M, it is determined by one big pivot slot. There are at most 8^2048 possibilities there. The projection in one component determines every short slot by the integer shortness argument in [pooledcost/twosides/setup.md](../twosides/setup.md). In particular it determines all eleven slots and recovers the whole T0 image. Since this image is uniform, the two exceptional masses sum to at most 2·8^2048/q^2048.

On a remaining T0 fiber the T1 group is affine. Let R≥1 be the larger component rank on the variation space of this fiber. Row 69 is nonzero in both components on that space, so its entire T1 word vector is uniform. Now observe all these T1 outputs. The combined observation space for T0 and T1 is determined on at most 2(1+R) big pivot slots, using component pivots in each factor.

Apply the early B1 triangular argument of [pooledcost/twosides/setup.md](../twosides/setup.md). A nonzero dual whose first nonzero high position is 255−k determines and is tested against the last k digit entries in each 256-chunk, 1≤k≤255. More precisely its pullback on each chunk determines those k entries by triangular inversion, and they determine that pullback. There are fewer than q^k such duals. At the pivot slots there are at most 16^{16k(1+R)} pullback possibilities. Converting between the constant-product pairing and coefficient pairing is invertible within each big slot. Each candidate determines the full pullback if it belongs to the observation space, hence the last k raw words in every width-256 group via its eight digit planes. For R=1 use the entire row-69 marginal, giving 8k independent words. For R≥2 choose R independent rows in a larger component, fix the opposite components and use each row's first four groups, giving 4kR independent words. Candidate spaces depend only on T0, fixed at this step. The geometric sum with ratio
$$
 q\cdot16^{16(1+R)}q^{-\max(8,4R)}
$$
is below 2^−31. The 255-word high output is uniform on the good fibers. Including the terminal zero, the squared-mask single-scalar bound of setup.md costs at most (2^32/q)^128·2^−49 on a good marginal. The rank losses above leave gain at least 9519.

## Selection

The resulting minimum gain B=6292232 before exceptions is attained in the enlarged enumeration at i=836, r=5, a free address set and a single active row. This does not establish attainability of that tuple. The code in [assembly.py](assembly.py) verifies the prior coefficients and the final minimum. The raw upper bound is
$$
  1024\cdot14336 - B + eB + 191856a.
$$
For selected values the L0 response predicate is independent of setup. At each fixed request its exact one-proposal pass probability is at least p0=1−32792826/10^10. Normalize its passing proposal measure by its true pass probability, dominating the selected submeasure. The base bound is uniform on this probability measure, and the two raw early exceptions cost at most their raw masses divided by p0. The L1 factor at every earlier history is at most 1/p1 with p1=1−15/10^10. Thus
$$
 \mathbb E[1_{R_2}\mathbb E_{m_2}\sum_p L(p)]
 \le \frac{1024\cdot14336-B+(eB+191856a)/p0}{p1}
 \le 8388220 .
$$
This is the finite implication checked by QuotientWindows.selected. No factor is paid for an L2 selection, since the priced L2 proposal is raw. No estimate on the original maximum event follows from the sum alone.

Use the [full-scale sign sums](../guards.md) for $p_0\ge1-525779/10^9$ and $p_1\ge1-17272/10^{14}$. With the same gain and exceptional terms the right side before rounding is below **8,388,219**. [assembly.py](assembly.py) checks both substitutions. The improved constants only enter at this last step.
