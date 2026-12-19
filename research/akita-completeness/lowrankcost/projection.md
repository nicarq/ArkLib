# One partially free cell suffices

## Local test

Use the [shared setup](../historymass/README.md#experiment). The root matrix $M$ has 1,024 rows and 2,560 columns of big entries over $\mathbb F_q[X]/(X^{2048}+1)$ for $q=2^{32}-99$. A single uniform tape $U$ of 2,560 big entries gives $T_0=MU$ and $T_1=S_1 U_{[0,256)}$. Take a single prospective proposal at each earlier level. Retain the L0 response pass where its six digits are needed. This pass is determined by the fixed request and setup-independent coins.

For each of the [character terms](collision.md#one-target-per-term) consider blocks 16 through 22 and 24 through 28. For cell $r$ in block $b$, write
$$
 1024b+r-15808=128x+u,\qquad 0\le u<128 .
$$
The 128 logical digits in the cell come from plane $\lfloor u/2\rfloor\bmod8$ of consecutive words starting at $256\lfloor u/16\rfloor+128(u\bmod2)$ of row $T_1[x]$. See [the assembly](../moving/history.hpp#L158) with the [corrected L0 digits](../reference/model.py). The raw word sets for distinct cells are disjoint or identical. If identical the planes differ.

* In an early block the rows $4,\ldots,60$ used here are known as linear forms in the tape given the setup-independent coins. This includes the ordinary opening row 60.
* In a late block, observe just the images of $T_0$ that fill the relevant rows of $S_1$. There are at most four such rows. After that linear observation, the tape remains uniform on its affine fiber, and the relevant $T_1$ coordinates are affine on it.

For a permitted target fix its 128 word indices $P$. Let $O$ be all the other words read by any participating physical cell in this block, excluding **all** of $P$. Compute the rank over $\mathbb F_q$ added by $P$ after the local observations and $O$. Write this increase as $128-k$. Let $s$ count the different participating digit planes on $P$, including the target, and $m$ be the order of the target frequency as in [the collision calculation](collision.md#counting-signed-collisions). Accept the block if a permitted target has
$$
 k(\log_2 m+4(s-1))\le h_* .
$$
Choose the first such target in a fixed order before observing the values of $O$. At $h_*=48$, the worst order $m=16$ allows $k\le12,6,4,3$ for $s=1,2,3,4$, respectively. The allowed choice of target can vary by term, block and local observation. The estimate below also allows every other block to be inactive or dependent.

## Why missing words cost only the indicated bits

Given $O$, choose $128-k$ independent word coordinates in $P$. By equal fiber sizes they are uniform field elements. The remaining words are fixed affine functions of these and the observations. Each independent field word injects into the [balanced eight-plane grid](../law/prefix.hpp#L11), including the tail adjustment. A nonnegative estimate on that grid costs at most
$$
 D=(2^{32}/q)^{128}<1.000003 .
$$
For each missing word replace the actual value **inside the square** $|\gamma_b|^2$ by a sum over all possibilities read by the phase. The target plane is used modulo $m$ only. Keep every other plane read there in full, since the offset can include leading terms. This costs at most $2^{h_*}$ times the average on independent missing digits, by nonnegativity. The same missing value applies to both copies of the mask in the square. Now fix all co-read planes, including those of the independent words. The target plane has the full product law modulo $m$ and the offset is fixed as a function of the mask. This recovers exactly the collision estimate. Revealing a full co-read word before making this comparison could destroy it.

## Selection and averaging

Let $H$ denote success for this term in at least one candidate block. On each early-coin outcome with an early success, choose the first such block before exposing the tape. On the other outcomes use
$$
 {\bf1}_H Z^2\le \sum_{b=24}^{28}{\bf1}_{H_b}|\gamma_b|^2 ,
$$
with $H_b$ the local success in just block $b$. All other history restrictions can be dropped on the right hand side before averaging the tape, separately for each summand. There is no conditioning on which of the late blocks succeeded first. The first branch costs one comparison and the second at most five, so the uniform factor is five. With one prespecified tested block the factor is one.

Use the [first-pass comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) through L1 once, and denote its upper factor by $\alpha=1.009$. For any further restriction $E$ on reached prefixes,
$$
 \int_{R_2,E}{\bf1}_H Z^2\,d\Pr \le \alpha nD\,2^{h_*}p,\qquad n=5
$$
where $p$ is the worst collision probability among the permissible target choices for this term. This is a bound on a submeasure. There is no division by the probability of $E$ or of rank success. If the term can use a double of order four use $2^{-103}$, if pure parity use $2^{-66}$, and otherwise use $2^{-123}$. For the special result on a fixed block take $n=1$. The [sparse test](sparse.md) supplies such a block outside a small common exception.

## What eligibility forces

Here $G$ includes the explicit tests in [phase.cpp](../harmonics/phase.cpp#L78), including $D_1\ge900000000$ and $D_2\ge784000000$ from the [weighted deletion bounds](../harmonics/argument.md#mixed-moments-with-the-low-pair). Require the actual lower-bound formulas in that code for this activity conclusion. A different proof of large weighted distances may omit the deletion penalty and would need its own activity calculation.

For a given low cell let $m_0$ be the number of blocks with some nonzero entry modulo eight in this cell, $a$ the union count with its other cell. For a residue $x$ write $d(x)=\operatorname{dist}(x,8\mathbb Z)^2$, $g_i(x)={\bf1}_{x=i}-{\bf1}_{x=i+4}$ modulo eight and $s(x)=g_0(x)$. Then
$$
 4d(x)+2d(2x)+4d(3x)+d(4x)=64(1-s(x)),\qquad
 s(x-y)=\sum_{i=0}^3g_i(x)g_i(y).
$$
Let $\mu_b$ be the mean of $s$ over the 128 sites of active block $b$. This statistic is invariant under signs. For a single row the two retained sums in the weighted test are bounded above by the average after translating the two deleted intervals. Mixing the four labels with weights $4,2,4,1$ gives
$$
 900000000\le256\cdot30595\cdot(64/11)\sum_b(1-\mu_b),
$$
where $30595=190\cdot126+55\cdot121$.

For the two-row test use labels $k,-k$ on all ordered distinct rotations of this cell. The implemented minimum covers every such pair by simultaneous shift, possible individual sign changes and exchange. At a fixed site the signed entries of the 128 rotations give the original block up to signs and permutation. The mean of $s(x-y)$ on ordered rotation pairs **including the diagonal** is a sum of four squared means. Its first summand is $\mu_b^2$. The other three can depend on the signs. Averaging over sites gives some $S_b\ge\mu_b^2$. Dropping the diagonal with distance zero and summing 128 sites gives
$$
 784000000\le256\left(245\frac{128^2}{127}\frac{64}{11}
 \sum_b(1-S_b)-16\cdot765a\right).
$$
Inactive blocks contribute zero to the sums. Since $1-S_b\le1.01+\mu_b/5$ and $a\ge m_0$, substituting the first inequality makes the last upper bound increasing in $m_0$. At 18 it is only $3042333198508032/3885565<784000000$. Therefore $m_0\ge19$. The twelve candidate blocks omit only eighteen blocks, so every such low cell has at least one active candidate. [necessaryActivity and candidateExists](LowRankCost.lean) check the scalar implication and the finite covering argument.

This removes pure inactivity as the sole obstruction **inside** this $G$. A nonzero cell can still be determined by the other observations. Nor does this give an upper bound on the probability of falling outside $G$.
