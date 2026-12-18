# One signed pair test for the middle digit

## Physical rows

Use the [mixed moment experiment and hypotheses](../characters/rows.md#experiment-and-sufficient-conditions). At a reached prefix just before the L2 search, one fresh proposal uses 30 independent supports, each uniform on the first $2^{98}$ colex ranks of size 31 among 128 sites. Given the supports, all outputs share the same 930 independent signs.

For the middle digit in column $j$ take $r=171(j-1)\bmod512$. Use physical cells $r,r+512$ of $S_2$ in each of the 30 blocks. For each cell and each output coefficient $i$ there is a row $x$ of 3,840 integers in $[-16,16]$. Entry $(b,s)$ is the coefficient at $i-s$ of that cell in block $b$, with a sign change when crossing zero. Give this output weight 1 if $4\mid i$ and 2 otherwise. The 256 weights sum to 448, their squares to 832.

For integer response $z$ define $d(z)=((z+8)\bmod16)-8$ and $y=d((z-d(z))/16)$. Keep the [actual carry and parity-dependent Fourier expansion](../harmonics/argument.md#splitting-the-middle-digit) of $y^2-43/2$. Write $A$ for the weighted sum of first harmonics and $R$ for the weighted remainder. These are defined on all prospective draws.

## The test

Put $\rho_s=.245$ for $0\le s\le120$, $.190$ for $121\le s\le125$ and zero otherwise. Define
$$
 F(u,v)=\frac{301000(u^2+v^2+6uv)-120(u+v)^4}{10^9},\qquad
 C(x,y)=\sum_{b,s}\rho_s F(x_{bs},y_{bs}).
$$
For **different output indices** require $C(x,y)$ and $C(x,-y)$ both at least $c=8.3$. Include $C(x,x)$ for each index. The omitted opposite signs at equal indices are the exact cancellations in the fourth moment.

The [integer test](pairs.cpp) uses a sufficient lower bound. Fix both cell choices and the relative lag. Move the first index to zero. Compute the 128 sums $s_t$ of $F$ over the blocks, once per relative sign. Write $D_g$ for their total less the largest sum on a circular interval of length $g$. Take the minimum of $.190D_2+.055D_7$ over all representatives and signs, omitting only the cancellations. Call this minimum $C_{\min}(r)$. Its stored scale is $10^{12}$. The two deletions can be optimized separately, even on signed inputs. A simultaneous [rotation](../residue/argument.md#rotations) changes the common site signs and can reverse the relative sign, both allowed here. Thus $C_{\min}(r)\ge c$ suffices. All 512 row pairs are used since 171 is odd.

## First three frequencies

For phases with denominator 256 put $\ell(z)=1-|\cos(\pi z/128)|$. Average over the common signs given the supports. Bound coefficients by envelopes valid at both parities before averaging the product of absolute cosines over supports. The [colex bound](../powers/argument.md#two-facts-about-the-colex-law) gives the upper bound
$$
 \Phi(v)=\exp(-\sum_{b,s}\rho_s\ell(v_{bs})).
$$
On $[-16,16]^2$ the [integer certificate](mode_bounds.py) verifies
$$
 \ell(ku+lv)\ge a\big(p F(u,v)+(1-p)F(u,-v)\big)
$$
using [rounded lower bounds](../powers/fees.txt) for all cosine losses. The four tuples $(k,l,p,a)$ are
$$
 (1,1,2/3,.99),\quad (2,2,.67,3.9),\quad
 (2,3,.70,2.4),\quad (3,3,.67,1.28).
$$
Apply both signs and exchange the rows when needed. On the diagonal $\ell(2u)\ge.49F(u,u)$ and $\ell(3u)\ge1.12F(u,u)$. Thus the [linear and matching sums](../harmonics/argument.md#four-first-harmonics) satisfy
$$
 L_1\le199872e^{-.99c}+416e^{-.49c}\le62,\qquad
 P_1\le(199872+416)e^{-c}\le50.
$$
Here $199872=448^2-832$ counts weighted ordered distinct indices. Half of the diagonal sign mass survives. Using 64 for each sum gives
$$
 \mathbb E A^2\le327840,\qquad \mathbb E A^4\le318615718912 .
$$
See [signedLoss, firstSecond and firstFourth](ShortSpan.lean).

For the [remainder](../harmonics/argument.md#remainder) the constant term of the squared single-coordinate remainder costs at most 38. Its first harmonic contributes a nonpositive expectation. Charge the second harmonic mass 23, and allow the entire remaining mass 466 at the third. For distinct indices the masses for $(2,2),(2,3),(3,2),(3,3)$ are at most $45,21,21,10$. These terms together contribute at most
$$
 832(38+23e^{-.49c}+466e^{-1.12c})+
 199872(45e^{-3.9c}+42e^{-2.4c}+10e^{-1.28c})\le32029 .
$$
Reserve 32,100. The leftover terms require a different estimate. At $u=v=16$, $\ell(4u+4v)=0$ while $F(u,v)>0$.

## A fourth moment over the earlier draws

Let $\Delta_j$ be the nonnegative sum of the following remaining bounds, including the output weights.

* For equal indices take the absolute masses of the Fourier coefficients of the squared remainder at $4\le k\le64$, multiplied individually by $\Phi(kx)$. The sum of the masses is at most 466 by [interval arithmetic](../harmonics/accuracy.py).
* For distinct indices use the product of the remainder masses at $2\le k,l\le64$ with $\max(k,l)\ge4$. Take absolute coefficients times $\Phi(kx\pm ly)$ with the corresponding signs.

Group both signs at each frequency, counting 64 only once on the parity grid. The two parity grids have the same coefficient magnitudes, since the functions at $2t$ and $2t+1$ agree, including after subtracting the first harmonic. Thus a common mass envelope works term by term. The [transform check](mode_bounds.py) rounds each grouped remainder mass upward to millionths. Their total is at most 37. We will bound the fourth norm of each term separately and then add. In particular the diagonal use of 466 multiplies the largest individual **norm** after summation by the triangle inequality.

For a term, discard all but the [selected blocks](../characters/rows.md#which-rows-are-needed) in its $\Phi$, and within them keep only shifts 0 through 120. This increases the bound at every prefix. One physical cell uses four blocks. Two cells use three blocks, hence six T1 rows. On the good L0 observations the selected words are jointly uniform. Restrict to the needed row event and drop any other restrictions on this nonnegative integrand before using the [grid comparison](../characters/law.md#the-second-moment-of-a-single-mixed-character). Its density $\rho_0=q/(q-99\cdot1280)$ is paid once on the fourth power. Each term may select different rows on the same tape. The rank reservation for the joint event is $2^{-220}$ before first-passing transfer.

The reference logical digits are independent uniform integers in $[-8,7]$. In each cell 32 sites have form $X$ and 96 have form $X+Y$ or $Y-X$, up to signs, for independent digits $X,Y$. In one cell each digit occurs in at most two packed sites. For two outputs from different cells the same bound holds, since their selected words are disjoint. For two distinct outputs from the same cell a digit occurs in at most four factors. At a fixed shift the two sites can also use **the very same pair**. Among the 128 shifts this occurs 32 times at each of lags 32, 64 and 96, and never otherwise. [controls.py](controls.py) enumerates all 127 lags and checks the multiplicities.

For nonnegative factors $f_s$ of independent variables with each variable used by at most $d$ factors,
$$
 \mathbb E\prod_s f_s\le\prod_s(\mathbb E f_s^d)^{1/d}.
$$
Integrate one variable at a time. Apply Hölder to the factors using that variable, padded with ones up to $d$. Replace each affected factor by its conditional $d$-norm. Each subsequent integration then averages its $d$-th power. This proves the inequality by induction using Cauchy–Schwarz for $d=2$ and [fourthHolder](ShortSpan.lean) for $d=4$.

For each frequency choice, bound the single-site average of $\exp(-4d\cdot.245\ell(v))$ by the following maxima, including both relative signs. Here $v$ is $kx$ or $kx\pm ly$. For two frequencies take $k\ge l$ by interchanging indices.

* $M$ allows every packed type for each site with disjoint inputs.
* $P$ restricts the first site to a paired type, still with disjoint inputs.
* $S$ uses the joint law of $X+Y,Y-X$ in either order with the same two digits.

Of 121 retained shifts at most 32 have singleton first site. At most 32 paired first sites share the same inputs with the other output. Since $M\ge P$, the resulting grid fourth norms are bounded as follows.

| Term | Blocks | $d$ | Upper bound |
|---|---:|---:|---|
| Diagonal | 4 | 2 | $(M^{32}P^{89})^{1/2}$ |
| Different cells | 3 | 2 | $(M^{32}P^{89})^{3/8}$ |
| Same cell, different indices | 4 | 4 | $(M^{32}P^{57}\max(P,S)^{32})^{1/4}$ |

The outer power is the number of blocks divided by $4d$. The [computation](mode_bounds.py) sums the digit laws exactly using counts modulo 128. For $x\ge0$ it uses $e^{-x}\le(1+x/2^{18})^{-2^{18}}$, rounding the reciprocal and each squaring upward on a $10^{-12}$ grid. It brackets roots with integer powers. The [direct sums](controls.py) include $k=l=64$, where using independent inputs at shared sites would underestimate the cost.

Applying the mass bounds above and the output weights $832,2\cdot224^2=100352,199872-100352=99520$ gives [three contributions](mode_bounds.log) at most $.037180,4.829578,1.041250$. Write $B=5.908008$ for their summed upper bound. The fourth-norm triangle inequality on the actual earlier experiment restricted to good observations gives $\|\Delta_j\|_4\le\rho_0^{1/4} B$ before transfer. Consequently
$$
 \Pr[I\land\exists j:\Delta_j>1400]\le
 \frac{251}{250}\left(2^{-220}+512\rho_0(B/1400)^4\right)
 \le 163031\cdot10^{-12}.
$$
Reserve $10^{-6}$ in the [cost calculation](cost.md). Outside this exception a column passing the signed pair test has $\mathbb E R^2\le33500$ and $R_+\le7520$ on prospective proposals. The union bound does not assume independence between columns.
