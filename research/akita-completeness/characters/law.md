# Low and carried middle digits under the shared setup

## Statement

Take a fixed root under any of the [row hypotheses](rows.md#experiment-and-sufficient-conditions) and a fixed ordinary query, independent of setup and coins. Let $I$ be arrival at L2 nonce search. At that prefix take a **single fresh prospective** vector of 30 masks. The same mask in a block acts on all its cells. For each physical column use the [two pairs](rows.md#which-rows-are-needed) for the low and middle digits. Write $z_i$ for each scalar integer response in its own pair. Define
$$
 x(z)=((z+8)\bmod16)-8,\quad
 y(z)=x((z-x(z))/16),\quad
 f(z)=x(z)^2-43/2,\quad g(z)=y(z)^2-43/2 .
$$
The carry is present in $y$. The actual integer sums have magnitude at most $930\cdot16$ so field reduction does not change their centered values. The low and middle energy deviations are
$$
 L=\sum_{i\text{ low}}w_i f(z_i),\qquad M=\sum_{i\text{ middle}}w_i g(z_i),
$$
each centered at 9,632. In each 128-coefficient cell, $w_i=1$ for coefficient indices divisible by four and 2 otherwise. Keep [the first harmonic $A$ and remainder $R$](../harmonics/argument.md#splitting-the-middle-digit) with $M=A+R$. Use $\mathbb E$ for the prospective expectation at a fixed prefix. It includes draws that fail.

Let $\mu_t$ be the moments of $L$ on an auxiliary grid of 256 **independent** uniform low digits. They are
$$
    \mu_1=0,\quad\mu_2=314704,\quad\mu_3=8241600,\quad
    \mu_4=296808632440.
$$
For $1\le n\le4$ and $G=M,A,R$, define
$$
 E_n(G)=\sum_{t=1}^n\binom nt\left|
   \mathbb E[L^t G^{n-t}]-\mu_t\mathbb E[G^{n-t}]\right|.
$$
In the ideal shared-setup experiment with actual earlier first-passing draws,
$$
 \Pr\!\left[I\land\{\exists j,n,G:\ E_n(G)>\eta_n\}\right]<4.2\cdot10^{-7},
 \qquad(\eta_1,\eta_2,\eta_3,\eta_4)=(10^{-16},10^{-8},1,10^9).
$$
The union includes **all 512 columns** and the three choices of $G$ together. The error units are powers of energy. For example on the good event the conditional covariance of the low and carried middle energies has absolute value at most $5.002\cdot10^{-9}$. Indeed $2|\mathbb E LM|\le10^{-8}$, $|\mathbb E L|\le10^{-16}$ and $|M|\le19040$. See [covariance](Characters.lean). This statement concerns the prospective mask law. Selection at L2 is treated separately in [the application](cost.md). No assertion of independence of digit planes or approximation of all events is needed.

## Fourier expansion before selection

Use full cyclic characters at denominators 16 for $f$ and 256 for $g$. Normalize Fourier coefficients by the size of the group. The sum of their absolute values is at most 43 and 69 respectively, checked by [interval transforms](digit_law.py) using the earlier [cosine enclosures](../digits/spectrum.py). The two conditional parity grids of the middle calculation lift to the full spectrum by pairing frequencies $k$ and $k+128$. Projecting to the pair $\pm1$ on each parity grid is exactly keeping the four full frequencies $1,127,129,255$. Thus $A$ and $R$ retain disjoint parts of the expansion of $M$. A single envelope using the absolute coefficients of $M$ covers all three choices. This is why there is no factor three on the probability.

Expand $L^t$ and group equal low frequency vectors $u$ modulo 16 **at each output index**. The zero vector has coefficient $\mu_t$ by averaging over the auxiliary digit grid. To check the constants, use the following single-site averages over $x=-8,\ldots,7$.

| Power | Uniform coefficient | Parity coefficient, weighted by $(-1)^x$ |
|---:|---:|---:|
| 1 | 0 | $1/2$ |
| 2 | $1513/4$ | 42 |
| 3 | 5151 | $20665/8$ |
| 4 | $5300209/16$ | 137991 |

The sums of the first four powers of the weights are 448, 832, 1,600 and 3,136. In particular $\mu_4=3\mu_2^2+3136(5300209/16-3(1513/4)^2)$. Only the nonzero low vectors remain. Expand the $m=n-t$ middle factors by ordered indices and frequencies. Their total absolute coefficient mass is at most $(69\cdot448)^m$.

## The second moment of a single mixed character

At a fixed prefix the expectation factors over the 30 independent mask draws. Each factor has modulus at most one. Discard all but the $s$ blocks selected by the [position rule](rows.md#which-rows-are-needed) for the cells with a nonzero frequency, including middle cells. We can do this **before** averaging over the prefix. In particular no law conditioned on the discarded setup values is used. Factors in retained blocks still use one common support and sign vector for every involved output.

Under the good row conditions the selected T1 values are jointly uniform conditional on the L0 measurements. The at most six cells read at most 768 different words. Use the [balanced-digit grid comparison](../slices/collisions.md#from-uniform-rows-to-a-fourth-moment), paying density $\rho=q/(q-99\cdot1280)$ once for each squared expectation bound. On this grid logical low digits in each selected source cell are independent uniform modulo 16. The logical source digits for the middle cells occupy other rows. We may fix those digits while averaging the retained factors over the low source digits.

For a single block write $b$ for the signed support, including its zeros. For a low cell with logical digits $a$ and [packing matrix](../law/prefix.hpp#L32) $P$, the mixed phase includes
$$
   \exp(2\pi\mathrm i\,a^\top P^\top D_u b/16).
$$
Here $D_u$ is the correlation map with labels $u$ in the negacyclic ring. A reflection interchanges correlation and convolution. It only reverses the binary positions or the indicator and preserves the kernel counts below. The other phases are unit complex weights depending on $b$ after the other logical digits are fixed. For a second independent signed support $b'$, expanding the squared absolute value and averaging over $a$ kills every term except
$$
        P^\top D_u(b-b')=0\pmod {16}.
$$
The normalized surviving sum is at most the probability of this equality by the triangle inequality. See [translateSum and weightedCollision](Characters.lean). Keeping the condition from just one low cell suffices. This proof would fail if a middle term reused the hidden logical digits. [A negative control](controls.py) demonstrates the failure.

If a single-block collision bound is $p$, the second norm over prefixes of that character's prospective bias on good observations is at most $\sqrt{\rho}\,p^{s/2}$. We used independent grid coordinates only on the selected blocks for this particular term. Different terms can use different blocks. We add their bounds by the second-norm triangle inequality, [secondNorm](Characters.lean).

## Nonzero low frequencies other than parity

First consider $u$ having at least one entry outside $\{0,8\}$. Choose a cell containing a label of minimum 2-adic valuation among nonzero labels. Divide that cell's labels and modulus by this power of two. The remaining modulus is a multiple of four. The packing is made of signed sum and difference pairs and unpaired coordinates. The transpose congruence modulo four therefore forces every coordinate before that transpose to be even. Indeed $a+b=b-a=0\bmod4$ implies $2\mid a,b$. One cannot cancel two while retaining the original modulus.

Reduce modulo two. The signs on the supports disappear and subtraction becomes XOR. Let $k$ be the number of odd labels left in the chosen cell, so $1\le k\le t$. Multiplication by the corresponding binary indicator takes place in $\mathbb F_2[X]/(X+1)^{128}$. If its order at one is $v$, the input difference must be divisible by $(X+1)^{128-v}$. The [valuation count](../slices/collisions.py) gives the following bounds, also checked directly in [controls.py](controls.py).

| $k$ | Maximum $v$ | Necessary condition on the support difference | Weight enumerator of allowed differences |
|---:|---:|---|---|
| 1 or 3 | 0 | Zero | $1$ |
| 2 | 64 | Even in each pair of positions 64 apart | $(1+z^2)^{64}$ |
| 4 | 96 | Even in each group modulo 32 | $(1+6z^2+z^4)^{32}$ |

The last two follow by reducing modulo $1+X^{64}$ or $1+X^{32}$. With $k$ distinct indices in the chosen low cell there can be at most $\min(2,1+t-k)$ active low cells and $\min(2,m)$ middle cells. Use the number of blocks guaranteed at that total, including when fewer positions are actually active. The total nonparity contribution to the norm with $\sqrt\rho$ factored out is at most
$$
  (43\cdot448)^t(69\cdot448)^m\max_{1\le k\le t}p_k^{s(k)/2}.
$$

## Pure parity frequencies

Suppose every remaining label is 0 or 8. Let $D$ be the set of $d$ indices with label 8. The modulus after division is only two. Use the [binary packed ranks and general collision bound](../slices/collisions.md#binary-ranks-and-collision-counts) on the two indicator valuations. Two refinements are useful when $d\le2$.

* If a cell has one active label, multiplication modulo two just permutes sites. The packing transpose forces 32 coordinates of the difference to zero and 48 disjoint pairs to agree. Use enumerator $(1+z^2)^{48}$.
* For a two-site indicator of valuation 64 the sites are opposite. Up to a common permutation the intermediate vector has identical halves, each the XOR of the two halves of the input. The transpose forces the first 16 half-coordinates to vanish and the ranges 16–31 and 48–63 to agree. This imposes even parity on 16 disjoint pairs and 16 disjoint four-sets, leaving 32 free sites. Use $(1+z^2)^{16}(1+6z^2+z^4)^{16}(1+z)^{32}$.

For every enumerator $P$ above use the collision upper bound
$$
       p(P)=2^{-196}\sum_{j=0}^{31}[z^{2j}]P(z)
                      \binom{2j}{j}\binom{128-2j}{31-j}.
$$
The numerator counts all ordered weight-31 pairs at the given XOR. The denominator uses the actual $2^{98}$ allowed colex supports per draw. Counting all pairs in the numerator is an enlargement. Any dropped signed constraints can only reduce the required probability.

For fixed $D$ use the single-site parity coefficients $a_i$ in the table. Assign multiplicities $i_x\ge1$ to each $x\in D$ and let $h=t-\sum i_x$. At every other index use frequency zero. Their aggregate coefficient is the $h$th independent moment on the remaining indices, bounded by $\mu_h$ with $\mu_0=1$ since $h\le3$ and the relevant terms are nonnegative. Hence the absolute coefficient for this $D$ is at most
$$
   K_{td}=\sum_{h\ge0,\ (i_x)}
       \frac{t!\,\mu_h}{h!\prod_x i_x!}\prod_x 2^{i_x}a_{i_x}.
$$
The sum uses the indicated constraint on $h$. Multiply by $(69\cdot448)^m$. Sum $p^{s/2}$ over all such subsets using the [valuation histograms](digit_law.py) on each side. The number of active low cells is one or two according to whether $D$ meets both cells. No information about the unobserved middle frequencies is needed beyond the bound on their number of cells. The [small exhaustive checks](controls.log) verify the parity formula against all 65,536 vectors of four low digits with nonconstant weights.

## Averaging and the exceptional mass

For each degree let $B_n$ sum the preceding ordinary and parity bounds with multipliers $\binom nt$. These bounds apply to a common nonnegative envelope formed by the grouped absolute low coefficients and the ungrouped absolute middle coefficients. The same envelope dominates each $E_n(G)$, even if the choice of $G$ differs by column. [The arithmetic](digit_law.log) gives $B_1<10^{-19}$, $B_2<6.01\cdot10^{-16}$, $B_3<1.51\cdot10^{-6}$ and $B_4<28368$. The probability calculation uses the unrounded values with upward square-root enclosures.

Apply the squared Markov inequality in each column and degree on the good observations. Outside those observations charge the single [rank reservation](rows.md). Restore the [L0 and L1 first-passing laws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once. Summing the nonnegative bounds gives
$$
 \frac{251}{250}\left(2^{-220}+512\rho\sum_{n=1}^4(B_n/\eta_n)^2\right)
 \le 414847558\cdot10^{-15}<4.2\cdot10^{-7}.
$$
This estimate removes all low moment inputs from the subsequent test under the stated root conditions. It gives no bound on the marginal concentration of $M$ by itself.
