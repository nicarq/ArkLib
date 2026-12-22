# Quotient and last windows

Use the [single-mask test](local.md), [setup law](setup.md) and [notation](README.md). Checks are in `a1.py` and `last.py`.

## A1 high quotient from an early live row

The three A1 groups on uncovered opposite sides are $[240,256),[288,304),[336,352)$. They use the first 128 coefficients of the A1 high half, on digit planes 1, 4 and 7 respectively. Work with the 64 logical positions $\ell=64,65,\ldots,127$, all in different packing orbits. Write $N=2048$. At a fixed S1, changing the L1 mask of one row $r$ changes the high half of
$$
 m_{1,r}T_1[r]-\sum_c (m_{1,r}S_1[r,c]\bmod (X^N+1))U_c
$$
by the same expression with the mask difference substituted. Products outside the explicit reduction are formal. The other rows can be arbitrary functions of the same tape. Their terms in this difference cancel.

### Finding the fixed row before setup

Choose an occupied root column $j$ and in it a nonzero row entry. Let $z_0$ be the response column before digit expansion. Its six base-eight slots lie together or across two adjacent fixed S1 rows. Put
$$
 \mathcal D=\{\delta=\sum_{u=0}^4 d_u X^{16u}:d_u\in\{-2,-1,0,1,2\},\ \delta\ne0\}.
$$
Reduce these up to sign and common multiplication by two to $(5^5-3^5)/2=1441$ directions. On a passing L0 draw we want a row $r$ such that for each direction $\delta$ there is a slot $s$ of these six in $r$ with some coefficient of $\delta s\bmod (X^N+1)$ nonzero at index at least 128.

If this fails choose one failing direction from each of the at most two rows, repeating the same one when necessary. Their product annihilates the coefficients at indices 192 and above in **all** six slots, since the second multiplication has degree at most 64. By linear reconstruction of the passed response the same vanishing holds for the product times $z_0$. For one nonzero stride-16 lane of the chosen root entry, the 41 support signs multiplied by that entry and the two directions have rank 41 in $R_{128}$. All three multipliers are units by [shortness](setup.md). The support uses distinct even shifts within the lane. Deleting indices below 192 in that lane loses at most twelve ranks. Conditioning on the other signs yields failure at most $2^{-29}$ per unordered pair of directions.

Also require some coefficient of $z_0$ at $256\le a<1792$ nonzero. On a nonzero stride-32 root lane omitting the two ends costs 16 ranks, so this fails on mass at most $2^{-25}$. On a pass choose a slot $s$ of the six with $s_a\ne0$. This slot may be in a different row from $r$. These two exceptions together cost
$$
 a_* = 1441\cdot1442/(2\cdot2^{29})+2^{-25}<.001936.
$$
Both choices are made before the setup is read.

### Uniform differences in the 64 field coordinates

If the two assignments to mask row $r$ differ within just the five shifts $0,16,32,48,64$, their difference is in $\mathcal D$. For each selected $\ell$ the first formal term of the high difference is zero since all shifts are at most $\ell$. For tape slot $c$ holding the corresponding input slot $s$, the coefficient of $U_{c,i}$ in the difference is
$$
 -1_{i>\ell}\,(\delta s\bmod (X^N+1))_{N+\ell-i}.
$$
Choose the slot guaranteed above and its last nonzero product index $a\ge128$. Each row of this scalar map has first nonzero at $i=N+\ell-a$, which runs through 64 distinct valid indices. The map has rank 64. Thus all 64 differences are independent uniform field words after integrating that slot of the setup. The two assignments themselves can have dependent and nonuniform absolute values.

If none of the five shifts occurs, use instead the slot having $s_a\ne0$ with $256\le a<1792$. There are at least four available shift indices $j'<117$ with $N-a\le u=16j'\le N-a+64$. Use a single such shift and reverse its sign. Here $u>\ell$. For that tape slot the coefficient difference, up to the common nonzero sign factor, is
$$
 1_{i\le\ell}s_{N-u+\ell-i}.
$$
This follows by expanding the two formal terms, whose contributions at $i>\ell$ cancel. The first nonzero $s_{a'}$ with $a'\ge N-u$ satisfies $a'\le N-u+64$. The last nonzero coefficient in each difference row is then at $i=N-u+\ell-a'$. These distinct pivots again give rank 64. If the slot lies in a different row from the five-shift family, use its independent support without requiring any five-shift restriction in this second row.

### Turning differences into a gain

Call an assignment weak in the 64 selected positions if it has fewer than four nonbinary logical entries. Otherwise the single-mask estimate gives gain at least 2149. This uses the four disjoint marked-orbit implication of [local.md](local.md). If two assignments are weak then at least 58 positions are hard in both. In each such position the digit difference modulo 16 belongs to $\{0,8\}$.

For plane $d$ set $D=16^d$. A given digit difference class between two canonical representatives forces the difference of the representatives modulo $16D$ into an interval of $2D-1$ residues. Indeed after adding the same bias $8(16^8-1)/15$ the balanced digits become ordinary digits plus 8, and the lower digits contribute less than $D$ in absolute difference. The representatives span an interval of length $q$. For the actual residue $r\in[0,q)$ either $r$ or $r-q$ was that integer difference, so at most $(4D-2)16^{7-d}$ field residues work. Let $b$ be the maximum of this count divided by $q$ over the eight planes. Under either of our rank-64 differences, the probability of both assignments being weak is therefore at most
$$
 B=\sum_{j=58}^{64}\binom{64}j (2b)^j(1-2b)^{64-j}<4.515\cdot10^{-12}.
$$
This comparison uses only the uniform differences and is independent of the unknown offsets.

For an L1 colex layer $(n,k)$ with $n\ge117$, fixing all choices outside the first five sites and $t>0$ sites selected there gives $M=2^t\binom5t$ equally weighted assignments. Apply `PooledCost.PairOrbit.total` to their weak indicators. The average chance of weakness is at most
$$
 P_M=\min\left(1,\min_{m\ge1}\left[\frac{m+1}{2M}+\frac{(M-1)B}{2m}\right]\right).
$$
When $t=0$ and one auxiliary shift is available, the two sign assignments give mean gain at least $2149(1-B)/2$. If the auxiliary shift is in the same row the eligible support count is at least $\binom{n-5}k-\binom{n-9}k$. When it is in a different row a separate comparison is needed, since that row's colex layer is independent. In that case take the lesser conditional frequency described below.

For the common-row case the exact expression before rounding is
$$
 \frac{2149}{2^{98}}\sum_{n\ge117}
 \left[
 \sum_{t=1}^5\binom5t\binom{n-5}{k-t}(1-P_{2^t\binom5t})
 +\left(\binom{n-5}k-\binom{n-9}k\right)\frac{1-B}2
 \right].
$$


For the different-row case replace the second count after summation by
$$
 2^{-98}\left(\sum_{n\ge117}\binom{n-5}k\right)
 \left(\sum_{n'\ge117}\left[\binom{n'}{k'}-\binom{n'-4}{k'}\right]\right).
$$
This is the product calculation for independently drawn supports in the two rows. In either case the gain exceeds 1706 before charging $a_*$. I use the weaker 1662 in [assembly](README.md#assembly).

## L1 carried-middle access to F0

The two remaining 16-cell groups $[80,96),[384,400)$ read a carried-middle plane of an S1 column containing the chosen active-slice bit interval. See `support.py`. Fix one logical singleton tap. The bit interval has 16 distinct contributing shifts for it, one per time in the interval, regardless of the starting tap. At least $m=\max(0,n-112)$ lie among the free shifts in layer $(n,k)$. Mark any $m$ of those and let $t$ be the number chosen.

On the comparison grid these $t$ bits are independent and fair. At least eight ones occur with probability $2^{-t}\sum_{j\ge8}\binom tj$. Subtract $256\cdot99/2^{32}+2^{-12000}$ for the total variation of the 256 independent field words from the full unsigned grid and the B0 projection exception. This uses only the input bit marginal. When eight such ones occur fix all signs except eight reading them. Two choices give $z-8$ and $z+8$ for a common offset. Their carried integers $\lfloor(z\pm8+8)/16\rfloor$ differ by one. At least one is nonzero modulo eight, and the resulting singleton is nonbinary. Thus with probability at least $1/256$ over these signs the L2 gain is at least 753. Summing $\binom mt\binom{n-m}{k-t}$ times this comparison at $t\ge8$, over layers and dividing by $2^{98}$, gives more than $0.00011$ raw gain in each such cell. Even using 0.0001 leaves a strict gain after dividing the upper energy by $p_1$.

## Last eight positions

For $[832,840)$ I only have a negligible strict gain. If an ordinary live T1 is present use its marginal as usual before restricting the setup. Otherwise fix the setup event that entries $64j+62$ and $64j+63$ vanish for all $0\le j<64$. This has ideal mass $q^{-128}$. Regardless of all the earlier outputs the formal length-64 products of the second compression stage have high coefficients 61,62,63 equal to zero. Each input has 4096 scalar bits and uses just those 64 native chunks. The two digit planes in each 128-entry cell therefore have logical zeros at 61 through 63 and 125 through 127. These form three complete packing pairs, hence six physical zeros. With this suffix the ordinary argument of [local.md](local.md) works at each fixed such setup, giving at least 1474 gain. Apply the $1/p_1$ comparison **inside** that setup event and the trivial cap outside. Since the L0 coefficient predicate is setup-independent, this gives selected gain at least $1300q^{-128}$ in this last case. This number is too small to affect any reported integer estimate.

## When the stronger opposite-side estimate covers all 512 pairs

The following are **sufficient placement tests**, independent of the main unconditional bounds.

1. If two or more of the root digit matrix columns $0,\ldots,31$ are identically zero, the eight sides $[832,840)$ have ordinary gain 1474 as proved below.
2. If at least thirteen of the root columns $153,\ldots,183$ are zero, select any fixed thirteen as $J$. The proof for [T1 row 109](setup.md#one-address-set-free) required only these addresses, so the whole row including $[80,96)$ gains at least 9333.
3. If no active T0 slot occurs in S1 rows 65 through 81, all S1 rows 55 through 81 are fixed before setup. The [early B1 argument](setup.md#two-early-b1-groups) applies to group 2 as well. This covers $[384,400)$ at either 9519 or 1474. A sufficient test is that the first 384 root rows vanish.

Together these tests give the 20,698 selected pair bound on every physical column. They permit, for example, a single active root row at index 384 with one unit in root column 32. No condition on the ordinary query is needed.

For the first test fix two such zero columns and vary those two big setup slots only. This holds T0 fixed. Observe the eight reduced B0 products. On this variation they are linear up to a fixed translation. Let $d$ be the greater component rank. We use only the first high quotient in the F0 bit chain. It starts $50688+65536+8192=124416$ scalars after the beginning of the S1 suffix, at column 188 offset 1536. The four initial base-eight digit planes of width 128 fill out this slot. Every $p\in[832,840)$ has a low L1 source at column 188.

Fix $h=0,4,8,12$. The first compression formal product takes inputs of width 128. Its coefficient at $128+h$ has pullback on each native tape chunk with entries $y_{128+h-i}$ for $i>h$ and zero otherwise, where $y$ is the negative bit input. Rank loss on the observation fiber implies that this vector belongs to the row space of dimension at most $256d$. For each free big tape slot, it exposes positions $h+1$ through 127 of each 128-word half of all eight slice outputs, on that slot's bit plane. The two planes are distinct.

When $d\ge1$ choose one full output and $d-1$ more first halves, exactly as in [the last T1 proof](setup.md#one-address-set-free). The failure test prescribes $2(127-h)(d+1)$ bits of the $128(d+1)$ independent words on each of at most $2^{256d}$ possible binary pullbacks. This costs at most $\rho^{128(d+1)}2^{256d-230(d+1)}$. At $d=0$ the pullback must be zero. Use the unconditional active B0 marginal after dropping $d=0$, costing at most $\rho^{256}2^{-460}+2^{-12000}$. The sum with the maximum of the former bounds is below $2^{-21}$.

On the good fibers the one high coefficient is uniform, so the chance all four initial digits vanish is at most $(\lfloor q/4096\rfloor+1)/q$. Otherwise this singleton lane of S1 column 188 is active. Apply the rank-seven test to each lane separately, retaining the exact support bound $p=2^{-98}\sum_{j=24}^{31}\binom{121}j$. By linearity the four disjoint markers have expected gain at least
$$
 2149\left(1-2^{-21}-\frac{\lfloor q/4096\rfloor+1}{q}\right)(1-p)>1474.
$$
This step does not condition the bit chain on the rest of S1. Its only output for the next step is an unconditional bound on lane activity, which the L1 rank test uses at fixed S1. See `extra.py`.

### All 512 pairs for roots with at most six occupied early columns

It suffices that **at most six of root digit columns 0 through 255 are occupied**. The other columns are unrestricted. This implies the first two tests above. In place of the third test we can also handle active T0 rows among the first 384.

Let $J$ consist of the unoccupied columns among the first 256, and vary those setup slots after fixing the rest. All T0 images are fixed on this variation, so in particular S1 rows 55 through 81 feeding B1 group 2 are fixed. If any of the first 384 root rows is active, its eleven T0 slots all lie in rows 65 through 81 since $16768+11\cdot384=256\cdot82$. Their column indices are distinct. At least five slots have column in $J$. Choose one in advance. It is nonzero except on mass at most $(2^{33}/q)^{512}8^{-2048}<2^{-5631}$ by the one-slot count of `shifts/argument.md`. On the complement, observing T1 rows 55 through 81 on this variation has maximum component rank $R\ge1$.

For each half of the high part of the group 2 formal product retain just four coefficients, $h=0,4,8,12$ or $128,132,136,140$. Repeat the [B1 triangular pullback argument](setup.md#two-early-b1-groups) for a fixed nonzero functional on that set, with $k=255-h$ for its first nonzero index. Now $k\ge115$ and there are fewer than $q^4$ choices. The pivot count uses at most $2R-1$ big slots because a single nonzero column is nonzero in both components by shortness and can be extended to both bases. Thus the pullback has at most $16^{8k(2R-1)}$ patterns.

A fixed pattern determines the last $k$ words of each native group in a free big slot. At $R=1$ one nonzero T1 row is uniform on the full ring and at least two of its eight groups belong to free slots. For $R\ge2$ choose $R$ rows independent in the larger component and fix all opposite components. Corresponding positions of their two halves give invertibly related coordinates in each such row. Of the $4R$ original pairs of groups at most three pairs can have both slots deleted since only six slots total are outside $J$. Thus at least $(4R-3)k$ independent words are determined. With $f(1)=2$ and $f(R)=4R-3$ otherwise, the total loss per half is bounded by
$$
 \max_{R\ge1,\ 115\le k\le255}
 q^4\,16^{8k(2R-1)}q^{-k f(R)}<2^{-3500}.
$$
On each good projection the four singleton sites give the [local four-mark bound](local.md) at gain exceeding 1474 after both exception allowances. Hence the previously missing 16 opposite sides at $[384,400)$ qualify as well. This is a deterministic support test. It does not require a query of any special form or limit occupancy outside the first 256 columns.

### More individual sufficient tests

The following refinements are independent of the main numerical total.

* If E0 is nonzero, one of its fixed radix-eight polynomials is a short unit. The D0 reduction is uniform in $R_{256}$. Its negative bits occupy 8192 scalars starting at offset $50688+65536$, and plane 26 starts exactly at column 188. Applying [the binary-window argument](bits.md) to this plane gives gain at least 6598 on $[832,840)$.
* If a fixed E0 digit polynomial has a nonzero coefficient of degree at least one, the first high D0 coefficient is uniform by varying the corresponding tape chunk. D0 high digits start at column 151 offset 768. The first five digit planes there give a nonzero entry of singleton lane 0 except on mass $(\lfloor q/8^5\rfloor+1)/q$. Using just one active lane in the rank-seven test gives gain above 368 on $[80,96)$.
* If the last B0 slice is active then its 255 high coefficients are uniform outside mass below $2^{-47}$. Apply the same triangular pullback as for early B1, now observing the T0 rows of the slice. With maximum component rank $R$, a fixed dual of first nonzero index $255-k$ has at most $8^{16kR}$ pivot patterns, each determining the last $k$ words of all eight 256-word groups per row. Conditioning the opposite components of $R$ independent rows gives $4kR$ uniform words. The union costs at most $\sum_{k\ge1}(q8^{16}/q^4)^k$. The last three digit planes of this high half fill the beginning of column 151. Plane 8 contains sixteen independent field digits in each singleton lane, all before the terminal zero, so each lane is active except on mass at most $2^{-47}+\rho^{16}4^{-16}$. Using the exact rank-seven cost gives gain at least 1474 on $[80,96)$.
* If any root digit polynomial has a nonconstant term of exponent $a\ge1$, there is also a gain above 137 on $[384,400)$. Choose a nonzero such term in advance and fix the L0 support of its row. One of its 41 shifts has $32\le u\le1248$. In the high A0 expression change just the sign there. Use $h=u$ if $u<2048-a$, otherwise $h=u-1$. The same two coefficient identities used for A1 give a nonzero difference on the setup slot of the selected polynomial. The second identity here only needs $h<u$, and the first only $h\ge u$. Thus for at least one sign the high coefficient is a nonzero linear form of the setup. The raw mass of that case and a passing L0 draw is at least $1/2-0.0032792826$. Its value is uniform given the pre-setup choices. Plane 7 of A0 starts at column 136 offset 768, containing the chosen $h$ in this slot. With probability at least $1-\rho/4$ the digit is not divisible by four. For lane 0 or 15 containing that digit, its polynomial then divides 4 modulo eight by the calculation in [local.md](local.md). Apply the same binary projection argument over $\mathbb Z/8$ to the eight taps. All eight logical entries being hard requires zero modulo eight, giving at least seven support constraints. Otherwise at least one orbit is marked, even if this is lane 15. This proves the stated gain by multiplying $2149/4$ by the three lower probabilities. No independence between high and low response digits is needed.

`extra.py` checks the placements and conservative rational arithmetic for these refinements.
