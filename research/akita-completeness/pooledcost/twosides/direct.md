# A direct upper bound on the actual pooled charge

For the [same experiment](README.md#law-and-geometry), under the no-merge image comparisons in `pooledcost/columns.md`, I obtain
$$
 \mathbb E[1_{R_2} D]\le 12.304657178.
$$
This improves the prior 12.328955858. It is still very loose. The charge can exceed one and no probability conclusion near the 0.000100309 diagnostic follows. The proof uses **activation of the same bit windows** developed in [the low-side argument](bits.md). It does not convert an unweighted mean energy directly into a tariff. The low-side energy estimate remains available for a more sensitive price comparison.

This part uses the locked `pooledcost/centered.md`, `activation.md`, `support.md`, `columns.md` and their cited local probability comparisons. `direct.py` adapts `pooledcost/slope.py` and `cover.py` with the additional positions below. `direct_controls.py` uses the alternative generating-function method of `pooledcost/check_slope.py` and reconstructs the physical row sets from forward placements. All table entries retain their original rounded prices, cap, guards and credit. The [main note](README.md) lists the replay checks.

## Setup positions that make a T2 output uniform

A T2 image at block $b$ and output $r$ uses 1,024 successive small multipliers of the witness S2, times the small setup entries occupying big slots $64r,\ldots,64r+63$. Each big slot holds sixteen length-128 entries. Use the same slots on every reuse. If a designated subset of the slots can vary uniformly while the **whole block source** stays fixed, one nonzero source multiplier in the subset gives that output uniformly in $R_{128}$ by shortness. We can use disjoint subsets for several outputs in a block. Other blocks are estimated on their own fibers. The active branch and the choice of nonzero multiplier within free slots must be invariant on this variation, or a separate comparison must have been taken first.

Use the following root-support data. The root is nonzero. Its first occupied column is $k_0$. For any nonzero column choose its first nonzero L0 response digit slot on a raw pass. The failure probability for the whole column to cancel is at most $2^{-41}$ by the sign-injection proof in [assembly](README.md#assembly). Only one such column test is needed below. Put
$$
 h_i=\lfloor(16768+11i)/256\rfloor,\quad
 W(h)=\{\lfloor(15808+128h+64e)/1024\rfloor:e=0,1\}\setminus\{29\}.
$$
For each active root row $i$, define $S(i)$ as follows.

* Include both blocks in $W(h_i)$ when they differ and otherwise the one present. The set can be empty for $h_i=109$.
* Include block 14 if $h_i\le95$.
* For the eleven columns $c=(16768+11i+v)\bmod256$, $0\le v<11$, include $b=\lfloor3c/64\rfloor$ when $3c\bmod64\le61$ and $b\in\{0,1,2,3,4,5,10,11\}$. Each such response triple is wholly in one block, and the **entire block** avoids the nonlinear suffix of S1.

Let $S_*$ be the union over active rows. It is nonempty since a first slot at height 109 always has an available response somewhere in the eleven. Ties in choosing witnesses or blocks are resolved by increasing order, independently of setup.

Here are the inherited source and output comparisons used with this set.

1. A T0 slot from a specified active row is nonzero except on mass below $2^{-767}$ by `pooledcost/support.md`. At least one complete lower radix-eight plane of 256 words is present. A selected L1 response triple at its column is nonzero except with another $2^{-129}$ cost. At fixed S1 and other masks, at most one embedded unfiltered mask can cancel the convolution with this short unit. An arbitrary extension off the local pass is enough for nonnegative charges.
2. On an active S1 row an E1 partial is nonzero except on $12/q^4$ by the Boolean witness in `pooledcost/activation.md`. Block 14 contains the full E1 partial of rows 64 through 95. Block 12 or 13 contains that of an early fixed row below 32 or in 32 through 59, respectively.
3. In $W(h)$ for $h\le108$ at least one whole T1 half is in each indicated block. At a live row its vanishing is bounded by the [ordinary T1 projection](setup.md#ordinary-t1-t0-fed-lows-and-e1), using just 128 consecutive words if desired. For fixed early rows the full marginal is uniform. The full ten-output comparisons for blocks 12, 13, 16 through 22 are those of `exterior/argument.md` via `pooledcost/activation.md`. If all occupied root columns are beyond 639, the full ten-output comparisons for all blocks in $S_*$ also apply by `carry/next.md`, local rank extension, with the window rank losses below $2^{-19450}$ per chosen block as in `pooledcost/support.md`. They require no simultaneous independence between the different blocks.
4. If columns 256 through 639 of the root vanish, varying those slots leaves T0 fixed. It also fixes all S1 rows through 108, E1 rows through 95, ordinary T1 through 108 since those products only use slots below 256, and the full source of each response block in $S_*$. Consequently each block in $S_*$ supplies uniform outputs 4 through 9 on the active branch. Nonnegative charges allow dropping all unrelated stops and restrictions before their local comparison.

## Additional tests on free slots

For an enlarged list $I$ containing all active root row indices exclude the following big slots from a proposed free variation.
$$
 U(I)=\bigcup_{i\in I,\,0\le j<11}
 \{11(i\bmod128)+j,\ \lfloor(11i+j)/8\rfloor\}.
$$
These are the B0 and D0 reads of those rows. For these tests also avoid the occupied root column addresses and slots below 32. Such variations hold all of S1 fixed. Indeed T0 and the ordinary A0 relation are unchanged, the B0 and D0 products do not change, and the two compression chains at L0 read only below 32. The chosen response blocks are fixed on this variation even if they meet the nonlinear suffix. If the varying slots are also beyond 255 then T1, its high quotients, D1, both later bit chains and the entire S2 source are fixed as well, as in `pooledcost/columns.md` for block 29.

**F0 response.** Choose any one active B0 slice before the setup. In each S1 column $153\le c\le183$ its plane in row 109 is nonzero outside mass $\rho^{256}2^{-256}+2^{-12000}$, by [the B0 projection](setup.md#each-active-b0-reduction), $\rho=2^{32}/q$. The corresponding L1 response is nonzero except on another $2^{-129}$ by the same fixed-source cancellation argument. Use a whole triple with $64b\le 3c\le64b+61$ in block 7 or 8. If for output $r$ all three addresses $64r+3c-64b+\{0,1,2\}$ avoid $U(I)$, that output has a free unit. Retain each such output in the stated row range. Different outputs may use different triples. The law is not conditioned on the other bit planes being uniform.

**Other response triples.** For $b=6,9$ one can do the same for an active T0 slot landing a whole triple there. Use it only when the actual support supplies such a slot and the following conservative test holds. For every potentially active index in $I$ supplying a whole triple in that block there is at least one such triple with the three free addresses for the chosen output. Select the actual witness and triple by support alone. The same local-pass and cancellation comparison applies.

**E1 in block 15.** At row 109 at least one F0 bit gives a nonzero Boolean witness outside the bit exception. Thus E1[109] is active off another $12/q^4$. Its digits occupy positions $416,\ldots,447$ of block 15 and use big slots $64r+26,64r+27$. If both are free keep that output. When all heights satisfy $h_i\ge96$ also retain any output where $64r+2(h_i-96)+\{0,1\}$ is free for every $i\in I$. This is the partial-opening test of `pooledcost/support.md`, with D0 addresses all beyond 639. Use one specified active row's T0 slot and the Boolean comparison for its partial. The two tests can be combined by taking the union of the output positions and using just one witness for each.

**Consistency in block 29.** Use `moving/points.hpp::nextPartials` and `moving/history.hpp::consistency` and `secondLevel` for the time, mask and quotient coordinates. When all $h_i\ge96$, any chosen active B0 slice $b$ is in $\{5,6,7\}$. Set $a=16((6+b)\bmod8)+15\ge63$. Row 109 at that time has a nonzero Boolean witness unless sixteen whole B0 words vanish. All 32 bit planes are present as S1 columns vary. The marginal exception is at most $q^{-16}+2^{-12000}$. Thus the E1 value at time $a$ is nonzero except for the additional $12/q^4$. At least one basis vector $v$ of that row has polynomial degree $a'\ge a$. Freeze it before the independent raw L1 masks. Holding other masks fixed, vanishing of the consistency high part forces the last $a'$ entries of the row-109 mask by triangularity of the high coefficients of $m_{1,109}v$. At most 65 entries remain, with a prescribed number $j\le31$ selected. Hence the probability of vanishing is at most
$$
 2^{-129}\max_{0\le j\le31}\binom{65}j 2^j
 =\binom{65}{31}2^{-98}.
$$
The Q1 digits occupy positions 192 through 223 of block 29. Take the outputs at which $64r+12,64r+13$ are both free. The calculation uses the true Q1 with its mask dependence.

## Layout rule for every fixed support

* If any occupied root column $z$ lies in $[256,640)$, use full block 12 and one full block in $W(\lfloor6z/256\rfloor)\cap W(\lfloor(6z+5)/256\rfloor)$. The intersection is nonempty and a subset of $\{16,17\}$. Choose the corresponding E1 row and T1 half of the first surviving response slot at $z$. The layout is fixed before the L0 mask.
* Otherwise, if $k_0<1365$, use full block 12 from that column. Its response lies below row 32. If $|S_*|\ge6$, take any fixed six blocks of $S_*$ at outputs 4 through 9 and stop the layout rule there. If smaller, take all at outputs 4 through 9. Record also the subset $A\subseteq\{6,9\}$ in which some actual active row has a whole triple. Let $I$ consist of all indices $i$ with $S(i)\subseteq S_*$ whose extra blocks 6 and 9 form a subset of $A$. Apply all four additional tests at outputs 4 through 9, including the last only if $14\notin S_*$. The enlarged set contains the actual active indices. For $14\notin S_*$ every height in $I$ is at least 96.
* Otherwise $k_0\ge1365$. Take block 12 or 13 according to the first surviving response slot of this column, and the common whole T1 block just as in the first rule, now in 19 through 22. The only ambiguity is $k_0=1365$, when the row can be 31 or 32 but the common block is always 19. Take any fixed three whole blocks in $S_*$ if possible. If $|S_*|<3$, take all of them whole and put $I=\{i:S(i)\subseteq S_*\}$. Apply just the additional F0 response test at outputs 1 through 9. The root column restriction leaves all these setup slots outside the root and the slots below 32.

The fixed-support rule selects **positions**, never large or small prices. The only possible change of whole-block positions with L0 sign choices has block 19 and uses a common constant in the next step.

## Integrating the original charge

Use the occupied-column affine comparison of `pooledcost/columns.md` unchanged except for the selected positions and common padding. In its notation let $r$ be the second ratio from `pooledcost/centered.md`, $v_*$ its threshold, $d=\alpha+\beta_0$ and $H$ the original correction on split pieces. For a physical column with $k>0$ selected cells in band $i$, take
$$
 s=p_i(\lfloor4816k/m_i\rfloor+1)-p_i(\lfloor4816k/m_i\rfloor),\quad
 u=m_i\max_t(st-p_i(t)+p_i(0))+(m_i-1)s .
$$
The contribution to $C$ is $6200ks-u$. Count each selected cell, including a split one, exactly once. Take the grid deficit for its actual energy $t$ to be $s(6200-t)_+$ plus $(L_i(t)+J_i)/r$, with $L_i,J_i$ exactly the positive payments in `pooledcost/columns.md`, charging $J_i$ on every selected cell in a potentially split block. These charges dominate every permitted designation. If block 19 is included pad $C$ to 60,000,000,000 and add the same padding to the deficit $R$. The replay verifies nonnegative padding and the endpoint and slope hypotheses for every layout.

Indeed the selected line $sT-u$ for energy total $T$ is paid from the joint increment above the image floor while leaving all unselected piece payments in place by the occupied-column inequality. Consequently $x_D\le4/5+(\alpha r/g)(V+R+H/r-v_*-C)$. The checked statement `PooledCost.PhysicalCap.scaled` gives
$$
 D\le(5\gamma/g)\big[S-d(v_*+C)+d(R+H/r)\big].
$$
It uses the original positive part, credit and multiplier. The nonnegative deficit separates into selected cells and a deterministic padding term. Compare each cell separately against its own independent digit grid at density $1.003291\rho^{1280}$, dropping intervening restrictions on nonnegative payments. The grid law is applied to one payment at a time even when many positions share a physical column. The original $H$ correction has the unchanged integral estimate from `pooledcost/centered.md`. Keep the $2^{-76}$ reserve from that calculation. A sufficient additional exception bound is
$$
 1.003291\left[2^{-41}+\binom{65}{31}2^{-98}+
 64\left(2^{-129}+2^{-767}+\rho^{256}2^{-256}+2^{-12000}
 +2^{-289}+q^{-128}+12/q^4+q^{-16}+2^{-19450}\right)\right]<2^{-34}.
$$
The bracket allows one early response cancellation, the one Q1 test, and up to 64 of each remaining type. There are at most six ordinary blocks, 18 F0 triples, 12 extra triples in 6 and 9, six additional E1 witnesses, one early partial and one common window. Earlier vanishing bounds for fixed rows and rank exceptions are included. The deterministic physical bound applies to all exceptional mass.

`direct.py` enumerates 13,608 layouts, including supersets of the actually possible choices. The least $C$ minus rounded expected deficit is 3,948,604,377, with $C=6,439,862,408$ and expected deficit at most 2,491,258,031. This is a minimum of a **comparison**. It does not assert attainability by an honest request. For fixed requests $C$ is constant even at the ambiguous transition, so the uniform deficit comparison can be taken at fixed L0 masks before integration. Since the constant term is positive use reached mass at most one. Including the split correction and exceptional masses yields the stated ceiling of 12,304,657,178 billionths.
