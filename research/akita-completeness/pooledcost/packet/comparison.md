# A limitation of scalar response information

These three finite laws are synthetic comparisons. None is a sampler history or an example of an admitted request. They give **no lower bound** on the honest failure probability or honest charge. They test proposed deductions from the following retained constraints alone.

* Use unit mass, the unchanged prices, pooled W, allowance, credit, centered sum, cap and multiplier. Use the independent reference digit law on all 2,400 image planes and the no-merge, no-zero-branch assignment of pooledcost/capped/comparison.md.
* Require all 32 conditional one-sided and 37 simultaneous middle inequalities from **one common grid bin** of [the calculation](method.md). Use the same two side energies on opposite sides, hence the same doubled and pair energies. The energy and lag bin is an index into the scalar constraints. No packed input with those particular indices is asserted to exist.
* Set the auxiliary low counts to $N=64,J=32$, which makes T and C zero. Check all 29 resulting fine knots, all 29 sector knots and all eight opposite-side scalar knots at extra fraction zero. Require each low to have conditional mean 4816 and centered second moment 157352, hence no marked moment error. A positive probability in the full digit grid is checked for every scalar energy used. The scalar conditions on other terms are upper bounds. The comparison takes high, opening and bit energies to be zero, every pass enabled by its flag, and no raw guard losses.

The comparison omits the joint mask equations, carry relations, the source and image geometry, the distribution of activity patterns, the mapping from setup to conditional counts, and any joint angle or sign constraints beyond the retained **final** prices. Even independence of different groups is granted here. This distinguishes an obstruction to a particular inference from an obstruction to proving completeness.

## The three laws

In all three laws partition the 512 columns deterministically. The random choices of different groups are independent of one another and of the image law. Middle pair energy is 28672 on a group hit.

1. In the first law, four groups each consist of 85 five-image columns. The remaining two groups of 86 use the other 172 columns. Hit probability is $1/200$, miss energy is 6000, and the bin is $[13808,13870]$ with lag proportion between .310 and .320. The simultaneous limit on the probability for this two-point law is $4657407/896000000$. Use fresh independent reference digits for every low, independent of middle and images. Retain as a favorable event at least one of the four all-five-image groups hitting. On that event charge the first such group at its hit energy and every other column at its miss energy, even if further groups hit.
2. In the second law, use **64 independent groups of eight columns**, 44 groups with five images per column and 20 groups with four. Use the bin $[100000,105000]$ with lag proportion between .706 and .708 and a middle miss of 9700. The hit limit from the same tests is $1082899/448000000$. Let $d=9520$ and take
   $$
   p=(157352+16\cdot17)/((d+16)(d+17))=1159/668712.
   $$
   At a hit give every low in the group energy 14336. On a miss use 4800 or 4799, with unconditional masses $17-(d+17)p$ and $(d+16)p-16$ respectively. This preserves both specified low moments exactly. Correlations between low and middle within a group are permitted in this second relaxation. Retain events with two, three or four hit groups, separately by number of hits of each kind. On misses charge only 4799.

3. In the third law use **seven independent groups of twelve five-image columns**, and **428 singleton columns**. Use the second bin with middle miss 9798. Put $d=14000-4816$ and
   $$
   p=(157352+17\cdot18)/((d+17)(d+18))=78829/42333801.
   $$
   This is below the middle limit $35414917/18874000000$. In each nonsingleton group give every low energy 14000 at a hit, and otherwise 4799 or 4798 with unconditional masses $18-(d+18)p$ and $(d+17)p-17$. On a singleton the middle never hits. Both its low sides are fresh independent reference digits. This gives 856 independent reference lows. Retain events with one through four hits. For the other nonsingleton groups use 4798 as the lower energy.

### Placement and further scalar constraints

For the third law take the first 84 eligible five-image columns in increasing index, requiring both low sides to avoid the following 32 physical groups. Using the screening layout i=103, exclude all T0 groups $33i+3u\bmod64$ for $0\le u<11$ and their successors, the eight groups of T1 residue five, 22, 24, 36, 39, 37, 40, 10, 11, 52, 55. This includes the hard marks for the illustrative single-row arrangement with early group 22. For each column j the group indices are $\lfloor(171j\bmod512)/16\rfloor$ and that value plus 32. There are 86 eligible columns. This screening uses the actual low addresses and band counts only. It does not impose the input-energy or address equations of this arrangement on the synthetic variables. All excluded groups have full reference lows with the higher marked moments. The second law does not impose that extra condition.

All three comparison laws also obey every one of the twenty new low event lines in [events.md](events.md). For a line $(a,h)$ it is enough to check $\mathbb E(L-a)_+\le h$. Replace each independent reference low by an independent endpoint variable in $\{0,14336\}$ with the same mean. Convexity in each coordinate makes this an upper estimate. Round each group miss up to its larger value. The sum is now a constant plus two independent multiples of binomial counts, with one count absent for the first two laws. [hybrid.py](comparison/hybrid.py) checks all sixty inequalities by exact integer binomial weights. The largest ratio to h is below .692. The middle lines follow from the one-bin inequalities, so the joint event bounds also hold.

The first and third laws obey both maximum-of-low-pair bounds from pooledcost/lowmarks/maximum.md. In the third law the non-reference pairs are always at most 28000. On a reference pair at level u each side must reach $u-14336$. Multiply the exact two reference tails and sum over at most 512 pairs. This gives less than $10^{-12}$ at each of 28097 and 28193. The second law does not satisfy these additional bounds.

## Why these laws give a positive fee

The estimate uses the original level array directly. The grid and centering calculations from the locked pooledcost/capped/obstruction.py give $\mathbb E x\le0$, $\mathbb E x^2\le.000636360$, $V\le M+gx/\alpha$ with $x=x_D$, $M=509958579976$, $g=S-\alpha M$. The means are over the independent image law. The centered comparison uses only that law and the stated whole, split and residual designations.

For each favorable event e of probability $p_e$, lower bound each column charge by a separate affine price $a T+b$ on total energy T. Choose $a\ge0$ near the slope at the comparison mean, then take $b=\min_i(\mathrm{level}[i]-50ia)$. All relevant energies are within the array and the actual round-up can only help. On the event, let $Z_e$ be the sum of these affine prices on the lower energies described above. Its mean $m_e$ and variance $v_e$ follow by addition using independent image energies and independent low energies wherever the reference law is used. The first group's choice is independent of those random energies. With $c_e=\min(S,m_e)$,
$$
 \mathbb E (c_e-Z_e)_+\le e_e=\sqrt{v_e}/2.
$$
This uses equality of positive and negative centered first moments and Cauchy. When $m_e>S$, the square inequality also gives $e_e=v_e/(4(m_e-S))$ as an alternative.

Put $A=\sum_e p_e(c_e-\alpha M)-\beta_0 M$ and $B=g(\sum_e p_e+\beta_0/\alpha)$. At an enabled prefix the conditional raw proposal mean less credit is at least $A-Bx-r$, with r the sum of the conditional positive shortfalls times their event probabilities. This follows by retaining just the disjoint favorable events, even when their linear lower price is negative. Each of our laws has $0<A\le B$. Disabled prefixes have $x\ge.99$ by the V bound and hence multiplier zero. Apply PooledCost.MiddleComparison.lower on enabled prefixes and MiddleComparison.factor directly on the disabled ones. Integration yields
$$
 \mathbb E D\ge\frac{\gamma}{g}
     [A-5B\,\mathbb E x^2-5\sum_e p_e e_e].
$$
The downward-rounded lower bounds in billionths are **1650060**, **482554** and **544679** respectively. All exceed 100309. [check.py](comparison/check.py) uses exact rational arithmetic, with square roots bounded upward by integer ceilings. The [first log](comparison/check.log) and [third-law log](comparison/hybrid.log) record the individual affine prices, means and variances.
