# Counting upper digits in the fourth difference

Take a centered field word and four independent uniform increments as in [the local calculation](../localsteps/words.md). Let Z be the alternating sum of the first ten balanced digits on the sixteen vertices. For r independent scalar equations on Z with arbitrary prescribed values,
$$
 \Pr[\text{all hold}]\le 2^{-.540r}\qquad (1\le r\le10).
$$
Use $M=2^{32}$, $q=M-99$, $B=8^8$ and $p=19192/32768$. The field interval is $[-M/2+50,M/2-50]$, the enlarged interval $[-M/2,M/2)$. For digit j put $R_j=4(8^j-1)/7$. The digit is $D(\lfloor (x+R_j)/8^j\rfloor)$, with $D(x)$ the representative modulo eight in $[-4,3]$.

Use the [fourth-difference comparison](../localsteps/words.md#local-shifts) first. It suffices to bound the probability of zero after replacing each increment by a difference of two independent copies from any law. Pivot the equations from digit 9 down. The sum at each pivot is prescribed by sums on lower digits. Let h count consecutive pivot digits starting at 9, **stopping at two**. If $h=0$, all pivots lie among the first nine and the previous low-digit argument gives the bound $p^{r+k-9}+\mathrm{error}(k)$ for $10-r\le k\le9$. The [previous estimate](../localsteps/words.md#two-or-more-equations) $p^{r+k-10}+\mathrm{error}(k)$ with $11-r\le k\le9$ is also available for every $r\ge2$. Here $\mathrm{error}(k)=4(8^{2k}-1)/(3\cdot8^k q)+99/M$.

## Integer counts on the upper part

For $h=1,2$ write $w=8^h$, $s=8^{10-h}$, $N=4w$ so $Ns=M$. Choose $l=8,32$ respectively. Take a base T uniform on $[-N/2,N/2)$ and four steps $v_i$, each the difference of two independent uniform integers in $[0,l)$. Put $T_S=T+\sum_{i\in S}v_i$. For $c=0,1$ use the vector
$$
 D_c(T)=\big(D(T+c),\ D(\lfloor(T+c+4)/8\rfloor)\big)
$$
with just its first entry for $h=1$. It has period w. The [counter](topdigits.cpp) gives the following upper bounds, maximized over c separately.

| h | A, all inside and signed vector zero | W, any outside | P, sum of largest atoms by signed wrap |
|---|---:|---:|---:|
| 1 | $221672448/2^{29}$ | $21/64$ | $320597344/2^{29}$ |
| 2 | $97078553473440/2^{48}$ | $341/2048$ | $115989364399360/2^{48}$ |

For A require all $T_S$ inside the base interval. For W the outside probability is the mean span divided by N, namely $(l^2-1)/(3wl)$. The span is $\sum_i|v_i|<N$. To count A and W, orient steps positively by moving the base to the least vertex. This is bijective on the all-inside configurations and only changes the overall sign of the alternating sum. For P take nonnegative absolute steps and the full base interval. Group outcomes by the alternating sum of $1_{T_S\ge N/2}$. For each sum keep the largest joint probability of that sum and any one value of the alternating digit vector. Add over sums. Each absolute step a has weight l at zero and $2(l-a)$ otherwise. The counter sorts the steps, includes the number of permutations and tests both offsets. Its origin is shifted by $N/2$, a multiple of w.

## Only upper pivots

If $r=h$, localize to the increments $s v_i$. Negating any step and translating the uniform field base interchanges the two faces, preserving the zero event. Use absolute steps. On the enlarged base $sT+y$, $0\le y<s$, the lower digits are constant up to the first wrap. Exclude $y<50$ and $y\ge s-149$. The vertices requiring reduction are exactly those with $T_S\ge N/2$. These have lower argument $y+99$ and upper argument $T_S-N$. Exclude also the at most 99 values where $\lfloor(y+R_{10-h})/s\rfloor$ changes on adding 99. Thus the upper tuple uses the same c everywhere. At each fixed y the lower signed sums are determined by the signed wrap count. Both upper pivot values, or the one when $h=1$, are then prescribed. Hence the probability is at most $(M/q)(P+300/s)$.

## Lower and upper pivots

If $r>h>0$ the other $r-h$ pivots lie below digit 8. Now take increments $s v_i+u_i$ with $u_i$ independent differences of uniform integers in $[0,B)$. All pairs are independent. Work on the enlarged base t and keep only $t$ in the field interval. Multiply the result by $M/q$ at the end. We claim the upper bound before this multiplication is
$$
 p^{r-h}(A+W)+16(.409 B+300)/M .                              \tag{1}
$$

### No field wrap

Write $t=sT+y$ as before. For vertices that do not require reduction the lower sums in the first $10-h$ digits depend just on y and the small steps u. In particular the $r-h$ lower equations pass with probability at most $p^{r-h}$ on the unreduced law. This follows from [the one-digit estimate](../localsteps/words.md#one-digit-with-arbitrary-offsets) since $y,u_1,\ldots,u_4$ are independent uniform modulo B. Do not condition this bound on the absence of wrap.

Fix y and u. Enlarge the inside test to the M-element interval for every vertex. Put $y_S=y+\sum_{i\in S}u_i$ and $d_S=\lfloor y_S/s\rfloor$. Then $T_S+d_S$ must be in the N-element interval. The upper tuple there is
$$
 D_{c_S}(T_S+d_S),\qquad c_S=\lfloor(y_S+R_{10-h})/s\rfloor-d_S\in\{0,1\}.
$$
The target for its alternating sum is fixed. Even with these different shifts and carries the probability with all the inside indicators is at most A.

Indeed, at each frequency on the h entries, use at vertex S the function of one integer with this interval indicator and the character of $D_{c_S}$, translated by $d_S$. At a nonzero target multiply one face entry by the corresponding unit phase. Sum the base over all integers, normalized by N. This gives the same sum because $d_\varnothing=0$. Write each $v_i$ as a difference of independent copies and translate the summation variable by the sum of the subtracted copies, so each vertex reads the common base plus one copy from each pair. Holding the other variables fixed, the real part of the product of the two face means with one conjugated is bounded by the average of their squared magnitudes. This is [TruncatedFaces.split](../pool/modules/TruncatedFaces.lean) after summing over the remaining variables. Expand both squares, duplicating the corresponding face into the opposite position. The unit twist disappears. Iterate along all four directions. All sums have finite support. The result is the arithmetic mean of sixteen averages, each with one function repeated at every vertex with alternating conjugation. A common integer translate cancels in each. Apply Fourier inversion to the real parts. Each replicated probability is an all-inside zero count for one c, bounded by A. This proves the first part $p^{r-h} A$.

### Field wrap

Recentering the small increments here reduces the error in locating every crossing. Put $C=\lfloor(\sum_i u_i)/2\rfloor$ and let $\bar t$ be $t+C$ returned to the M-element interval. This is uniform independently of both step lists. Use the reference wrap integers
$$
 j_S=\left\lfloor(\bar t+s\sum_{i\in S}v_i+M/2)/M\right\rfloor\in\{-1,0,1\}.
$$
They depend only on the high part of $\bar t$ and v. The chance of any nonzero value is W. For the moment use $\bar t-C$ as the integer base. The low input at S after the reference correction is $\bar t-C+\sum_{i\in S}u_i+99j_S$ modulo B. Given the reference high part and v, the initial residue $\bar t-C$ and the four small step residues are still independent uniform modulo B. This follows by translating the uniform low base at fixed u. The offsets $99j_S$ are fixed. Thus the lower equations cost at most $p^{r-h}$ even on this reference wrap event.

For completeness put $e_S=\sum_{i\in S}u_i-C$. After subtracting $Mj_S$ the reference integer is uniform on the enlarged interval at fixed u and v. To use the field interval instead, shift it by $e_S+99j_S$. A disagreement requires that reference integer to be within the two endpoint strips of total length at most $|e_S|+300$, since $|j_S|\le1$ and 99 endpoints were removed. This also handles $S=\varnothing$. Without that disagreement $\bar t-C$ lies in the field interval and equals t. Thus away from these sixteen exceptions the reference reductions are exact. Before rounding C, the displacement is a signed half sum of four independent centered differences and has variance $(B^2-1)/6$. Rounding changes its magnitude by at most one. More precisely the two strips cost at most $|e_S|+297$ (99 deletions and 99 extra at either end), so the expected total per vertex is at most $.409B+300$. A union bound gives (1). No independence of a successful crossing test from the digit equations is needed.

## Result

[The calculation](top_rates.py) uses rational bounds and compares thousandth powers. Its [log](top_rates.log) rounds each displayed probability upward to billionths. At $r=3,h=2$ the upper probability is .325084990. This calculation permits .540 and fails at .541 bits per equation. Each word can now be processed as in [the independent-word argument](../localsteps/words.md#several-independent-words), after projecting off the entire span from dependent words.
