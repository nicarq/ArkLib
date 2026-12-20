# Counting completions with a fixed input

Use [the six windows and the earlier observation space](README.md#two-ways-to-qualify-without-seeing-the-target). Let $q=2^{32}-99$. Each big field has size $q^{1024}$. A slot of an earlier image consists of 2,048 digits of alphabet size eight. Knowing all eleven slots recovers the image. A single field component identifies a short slot by the [short-coefficient argument](../carry/argument.md#local-linear-observations).

## What one row costs

Fix a row $j$, a sign and an extra observation space $Z$ before drawing the setup. Take $Z=0$, the span of the one extra coordinate, or the full target band. Let $H$ be the part of $L+Z$ supported entirely on low positions. Choose any set $S\subseteq I_b$ of $s$ earlier images. Write
$$
 r_S=\operatorname{rank} M[I_b]-\operatorname{rank} M[I_b\setminus S]
$$
in units summed over both large fields. Let $I$ be the column positions in row $j$ supplied by $S$. Set
$$
 \nu=\max(0,\ |I|-8-\dim(H\cap F^I)),
$$
where $F$ here is the field of the chosen sign and $F^I$ is the coordinate subspace supported on $I$.

Given the earlier images outside $S$, the remaining images are uniform on an affine set of size $q^{1024r_S}$. Suppose row $j$ lies in $H$ plus the span of the other eight rows. Encode all slots of $S$ outside $I$, including the missing portions of boundary images. This fixes the other eight rows, even if a boundary image touches two rows. It also fixes row $j$ outside $I$. The possible completions of row $j$ now lie in an affine space of dimension at most $|I|-\nu$. Indeed, adding eight rows can increase the dimension of the intersection with $F^I$ by at most eight. Choose pivots deterministically from the known space. Encode the short entries at those pivots and pad unused positions to a fixed length. Their projections determine the entire row and recover $S$.

Consequently the probability of dependence on this sign is bounded by
$$
 \min\left(1,\frac{8^{2048(11s-\nu)}}{q^{1024r_S}}\right).
$$
This formula holds for arbitrary linear dependencies among all earlier observations. The code works separately at every value outside $S$. It needs no independence of the slots. Since $r_S\le422$, the inequality
$$
 16r_S>3(11s-\nu)
$$
gives probability below $2^{-2047}$. [boundedCompletions](Completion.lean) and [dependentRowCode and entryBudget](Middle.lean) give the finite injection and integer bound. Choose $S$ using only the fixed matrices and layout.

The same proof applies with no row dependence on a particular sign established in advance. It measures the costs of the exceptional events where the row is dependent. One such test per target on one sign is enough for the first method in [the overview](README.md#two-ways-to-qualify-without-seeing-the-target).

## Near-full observation rank

Put $\delta=2|I_b|-r$. Choose $S$ to be all earlier images touching one entire variable row, so $|I|=256$, $s\le25$ and $r_S\ge2s-\delta$. This choice is possible in each window.

* In windows 24–28 use $Z=0$ or one extra direction. On either sign $\dim H\le211+1$. Thus $\nu\ge36$. For $\delta\le5$, the gap is at least $108-25-16\cdot5=3$. Apply the test to every row and use the one-extra-direction proof.
* In window 23 choose one of rows 66–68. With the full target band fixed, the smaller of the two low dimensions is at most $\lfloor(164-\delta)/2\rfloor+64$. Thus $\nu\ge256-8-64-\lfloor(164-\delta)/2\rfloor$. For $\delta\le19$ the gap is at least seven. This gives one free component per target.

The numerical implications are [fullRows and firstWindow](Middle.lean). The three full rows of window 23 have widths 24, 25 and 24 in [the layout enumeration](bounds.log).

## Privately variable images

This argument uses only the locations touched by individual earlier images. For each $i\in I_b$ with $r_{\{i\}}=2$, mark every column $k$ occupied by its slots anywhere in the window. Let $m$ count distinct marked columns in $0,\ldots,255$.

Fix a target and sign. Write $W=L+Z_a+\operatorname{span}B$ using the whole target band. Suppose no row gives a free component. Then every row is redundant modulo $L+Z_a$. For a marked column $k$ choose one row $j$ and image $i$ supplying its slot there. Fix all other images and encode the other ten slots of $i$. This fixes $B$ except for the slot under consideration. On the event of redundancy $W$ is already determined by deleting row $j$. If $e_k\notin W$, at most one value of the missing projected slot puts the row in $W$, by [missingDirection](Completion.lean). Shortness identifies the slot. This branch costs at most $8^{20480}/q^{2048}<2^{-4095}$.

Outside the counted exceptions, an uncovered position forces **both signs of every marked coordinate** into $W$. Let $t$ be the prior whole rank increment and $d$ the integer slice rank as in the [window notation](../reverse/README.md#tests-before-observing-the-target). An uncovered position has $d>0$ and the forward test failed. Hence $Z_a$ intersects $L+\operatorname{span}B$ in dimension at least $8d$ in total. This proves
$$
 2m+8d\le r+t+128.
$$
Since $t\le2d$, window 23 needs $2m+6\le164+128$, or $m\le143$.

For the other windows let $j$ now be the smaller sign increment. The earlier [pattern bound](../frequency/argument.md#counting-low-rank-observations) on $G$ implies
$$
 16r\le64+3(249j+(9-j)(211+j)).
$$
Use $r\le422$, $2j\le t$, $t\le d+2$ and $t\le2d$. The [integer proof](Middle.lean) gives $m\le246$. The [separate enumeration](bounds.py) attains this numerical relaxation at $(r,t,d,j)=(376,4,2,2)$. No realizability of that tuple is assumed. A fixed root can use the inequality with its actual $r$ for a lower threshold.
