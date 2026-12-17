# Joint moments across response digits

## Experiment and event

Use the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) and the [ideal experiment and physical layout](../residue/argument.md#statement). Fix the admitted root and ordinary query independently of setup and coins. Freeze a reached prefix just before L2 nonce search, including its physical witness $S_2$ and the actual 300 images $T_2$ under the common setup. Draws at new ideal labels are fresh. Extend unused draws across earlier stops. The target is the joint event of reaching L3 and exhausting all 4,096 coefficient attempts there.

A proposal uses 30 independent masks on 128 sites, each uniform over the first $2^{98}$ colex ranks of size 31. Conditional on supports, the same 930 fair independent signs drive all rows. A physical pair consists of cells $r,r+512$. Write $a_i$ for row $i$ of its 256 by 3,840 signed rotation matrix. All entries lie between $-16$ and $16$. Set $w_i=1$ if $4\mid i$ and 2 otherwise, $W=448$, $W_2=\sum w_i^2=832$.

On a pass column $j$ has energy $E_j\le c+L+M+H+D$. The three energies use pairs $171(j-d)\bmod512$ for $d=0,1,2$. The fixed part includes the image energy, binary cap and opening center. The deviation $D$ comes from one shared opening point independent of the proposal before selection. The [earlier fourth moment of the low pair](../powers/argument.md#fourth-moment-for-the-low-pair) applies to $X=\sum w_i(x_i^2-22+p_i)$, where $p_i$ is response parity and $x_i$ the balanced low digit. Thus $L\le9856+X$. Keep the [earlier high bound](../residue/argument.md#raw-quadratic-forms). The low and middle digits are defined on every proposal. Only the implication from proxy to passing energy needs the pass.

## Loss for signed rows

Put $\rho_j=245$ on shifts 0 through 120 in each block, 190 on 121 through 125 and zero on the last two. For a deterministic phase vector $v$ write
$$
 \Phi(v)=\exp\left(-\sum_j \rho_j(1-|\cos(\pi v_j/128)|)/1000\right).
$$
Averaging the character $\exp(\pi\mathrm i\sum_{j\in B}v_j\varepsilon_j/128)$ over signs gives a product of cosines. [Equation (1)](../powers/argument.md#two-facts-about-the-colex-law) bounds the expectation over supports of its absolute value by $\Phi(v)$. We may first bound absolute Fourier coefficients by deterministic per-mode envelopes. A bound on total mass separately at each support would need the additional argument that the product being charged is common within a group.

A simultaneous row translation permutes the 128 shifts in every block and changes some site signs in common. Individual row signs can also reverse at wraparound. Sum over both relative signs and use a bound valid for every translation. If $s_j$ is a cost summed over blocks at shift $j$, a lower bound for its weighted sum is 190 times its total after removing a heaviest circular two-shift interval, plus 55 times the total after removing a heaviest seven-shift interval. This remains true for signed costs. For two rows the sum of products of output weights over one orbit is 416 for lags divisible by four and 384 otherwise. The [lag reduction](../residue/argument.md#rotations) covers both orders.

## Splitting the middle digit

Let $z$ be the integer response, $y$ the balanced middle digit after carrying out the low digit, $g=y^2-43/2$ and $\chi_k(z)=\exp(\pi\mathrm i k z/128)$. On the 128 points of parity $p$ take Fourier coefficients by averaging against the conjugate character. Let $h$ be the pair of modes $\pm1$ and $r=g-h$. Then
$$
 h(z)=-\beta\cos(\pi z/128+\delta_p),\qquad
 26.1\le\beta\le\sqrt{683},\qquad \delta_1=0,\quad \delta_0=\pi/128 .
$$
Indeed $g(2j+1)=g(2j)$, and the odd grid is even under negation, with a negative first coefficient. A shift changes only the phase. [Interval arithmetic](accuracy.py) checks the real parts and magnitudes. With $A=\sum w_i h_i$ and $R=\sum w_i r_i$,
$$
 M=9632+A+R .
$$

### Remainder

We have $|r|\le16.78$, $r^2\le282$ and $|R|\le7520$. The constant coefficient of $r^2$ is at most 38. Its first pair gives a nonpositive expectation because its real coefficient is negative and the sign products are nonnegative. Its second pair has mass at most 23. The higher mass is at most 466. Thus the diagonal price is at most
$$
 \min(282,\ 38+23\Phi(2a_i)+466\max_{3\le k\le64}\Phi(ka_i)).
$$
The implementation can use a weaker common bound on the last term by retaining only the first 121 shifts and using squared distance to $128\mathbb Z$ divided by 4,096 as the cosine loss.

For distinct indices use the following absolute frequency pairs. Each displayed mass multiplies the average of the two relative signs, with the indicated order.

| Frequencies | Mass |
|---|---:|
| 2 and 2 | 45 |
| 2 and 3, in each order | 21 |
| 3 and 3 | 10 |

For a 4 against 2 through 4 allow mass 22 in each direction. For a frequency at least 5 against any remaining frequency allow $25\cdot37$ in each direction. Use [partner elimination](../residue/argument.md#middle-digits-and-the-mixed-term) starting at 4 or 5 respectively. It uses the weaker valid weight .239 on the first 114 shifts. Cap the pair by 282. Summing all ordered terms with output weights gives $V_R\ge\mathbb E R^2$. The check reconstructs $h(z)$ as $\sum_{w\equiv p\bmod2}2g(w)\cos(\pi(z-w)/128)/128$ over one period and transforms the interval enclosure of $r^2$ directly.

### Four first harmonics

Expand each cosine with an independent formal sign $\sigma_i\in\{-1,1\}$ and weight $1/2$ per occurrence. A cancellation is two occurrences of the same row **index** with opposite formal signs. Distinct indices stay distinct even when the rows are identical. For a signed row pair $x,y$ define
$$
 F(x_j,y_j)=301000(x_j^2+y_j^2+6x_jy_j)-120(x_j+y_j)^4,\qquad
 P(x,y)=\exp(-\sum_j\rho_j F(x_j,y_j)/10^{12}).
$$
Let $L_1$ and $P_1$ be the sums over ordered pairs and formal signs excluding cancellations, weighted by $w_iw_k/4$, of $\Phi(x+y)$ and $P(x,y)$ respectively. The two sums are evaluated by [phase.cpp](phase.cpp). A negative lower bound for any exponent cost disables the use of $P_1$ for that column.

The second moment is at most $683(W_2/2+L_1)$. The fourth moment satisfies
$$
 q_A=683^2\left(3(W_2/2)^2+3W_2 L_1+P_1^2\right)\ \ge\ \mathbb E A^4 . \tag{1}
$$
Use $683^2 W^4$ as a separate cap, including if the matching calculation is disabled.

* Two disjoint cancellations are covered by three perfect matchings. Each cancellation has mass $W_2/2$.
* With some cancellation and no complete pairing there are six choices of a cancelled pair. The remaining two positions contribute at most $L_1$.
* With no cancellation, write $t$ for the sum of the four signed entries at one site. For $|t|\le64$, the cosine loss is at least $(301000t^2-15t^4)/10^9$ by the integer check. Three times its numerator is at least the sum of $F$ over the six pairs. The quadratic terms agree exactly. For each perfect matching use $(u+v)^4\le8(u^4+v^4)$ on its two pair sums. This is [pairLoss](Harmonic.lean).

After weighting and summing over sites, convexity of the exponential bounds the character by the average of three products $P(x,y)P(z,t)$, one per matching. See [matchingExp](Harmonic.lean). In each matching enlarge the sum by excluding only cancellations within its two pairs. The resulting nonnegative sum factors into $P_1^2$ algebraically. This step takes place after the common signs and supports have been bounded. It imposes no independence between the two pairs.

In particular the fourth root of the fourth moment of $M-9632$ is at most
$$
 q_A^{1/4}+(282W^2 V_R)^{1/4}.
$$
This follows from $R^4\le282W^2R^2$ and the norm triangle inequality. The price calculation retains $R$ separately.

### Moving the center

Let $\gamma$ be the nonnegative rounded saving in [the first-frequency estimate](../powers/argument.md#a-single-scalar). Dropping the costs of all higher frequencies only makes its lower bound on $-\mathbb E A$ stronger. The latter is always nonnegative.

All terms of $-\mathbb E A^3$ are nonnegative after taking real parts. Conditional on supports, the three-row signed sum at any site has absolute value at most 48, and the parity phase has absolute value at most $3\pi/128$. Both cosines are nonnegative. Keep just a cancelling pair and one other row index. The pair has three possible placements and opposite signs with probability $1/2$. For each singleton, the sum of eligible squared weights is at least $W_2-4$. The pair cancels before averaging over supports. Thus
$$
 -\mathbb E A^3\ge(3/2)\beta^2(W_2-4)(-\mathbb E A)\ge844000\gamma .
$$
For $B=A+s$, $s\ge0$, $v_A\ge\mathbb E A^2$, use
$$
 v_B=v_A+s^2-2s\gamma,\qquad
 q_B=q_A+s^4-4s^3\gamma+6s^2v_A-4s\cdot844000\gamma .
$$
These bound the second and fourth moments by [shiftSecond and shiftFourth](Harmonic.lean). Try $s=0$ and $\min(800,\lfloor\gamma/2\rfloor)$, subtracting $s$ from the energy center each time.


## Mixed moments with the low pair

Use the weighted squared distance $d(v)^2=\sum_j\rho_j\operatorname{dist}(v_j,128\mathbb Z)^2$. If a low phase has squared distance at least $D_0$ and a sum of middle terms has squared norm at most $N$, the triangle inequality and the pointwise cosine loss give
$$
 \Psi(D_0,N)=\exp\left(-(\sqrt{D_0}-\sqrt N)_+^2/(4096\cdot1000)\right)
$$
as a bound on the absolute sign product averaged over supports. The [distanceGap](Harmonic.lean) inequality permits a lower bound on the first root and an upper bound on the second.

For low rows $b_i$, nonconstant phases are $16k b_i$, $1\le k\le7$. The common coefficient envelope over both parities is
$$
 (8+4\sqrt2,4,8-4\sqrt2,2,8-4\sqrt2,4,8+4\sqrt2)
$$
with sum 42. Use the exact even spectrum and the [odd bounds](accuracy.py) $(13,3,1,1,1,3,13)$. Thus the coefficient mass can be used after averaging over supports, even when the parity changes with the support.

Compute lower bounds $D_1$ for a nonzero frequency on one low row and $D_2$ for one such row or nonzero frequencies on two distinct low indices. Here nonzero refers to the frequency label. The phase itself can vanish. Reduce modulo eight before squaring distances, then multiply by 256. For one row use the two circular deletions. For two rows enumerate all relative lags and the joint histogram of the two residues. Simultaneous negation permits the first frequency in 1 through 4 and the other in 1 through 7. If the minimum full unweighted sum of squared distances is $m$ and $a$ blocks have any coefficient nonzero modulo eight in either low cell, use
$$
 D_2=\min(D_1,256(245m-16\cdot765a)_+).
$$
Indeed each affected shift can lose at most 16 per active block and $190\cdot2+55\cdot7=765$. A block containing only even coefficients can still be active. The adjacent low pair is at $r+171\bmod512$ given middle pair $r$.

For middle rows let $m_0$ bound $\sum_j\rho_j a_{ij}^2$ and $c_0$ bound the absolute weighted dot product of any two distinct rows. Use 245 times the maximum full row norm squared and the signed deletion calculation for both signs of every distinct pair. Suppress the first argument $D_0$ of $\Psi$ in the following expressions. For $k$ occurrences of a first harmonic, the sums over ordered middle indices weighted by the products of output weights are bounded by
$$
\begin{aligned}
 J_0 &= \Psi(0),& J_1 &= W\Psi(m_0),\\
 J_2 &= (W^2-W_2)\Psi(2m_0+2c_0)+W_2\Psi(4m_0),\\
 J_3 &= W^3\Psi(3m_0+6c_0)+3W_2W\Psi(9m_0).
\end{aligned}
$$
For three distinct indices expand the squared norm. For repetitions the union over three possible coincident pairs has weight at most $3W_2W$. We have allowed the full mass in the distinct term as well.

Set $C_0=1,C_1=27,C_2=683,C_3=27^3$ and
$$
 T_k(D_0)=\sum_{h=0}^k\binom kh s^{k-h}C_h J_h(D_0).
$$
The [integer calculation](joint.py) uses
$$
\begin{aligned}
 |\mathbb E XB| &\le42 W T_1(D_1),\\
 \mathbb E X^2B^2 &\le420 W_2 v_B+42^2W^2 T_2(D_2),\\
 |\mathbb E XB^3| &\le42 W T_3(D_1).
\end{aligned}
$$
Only the second line can have zero aggregate low frequency at each row. That part comes from a repeated low index. The constant coefficient in its square is at most 420 on either parity grid. Multiply by the nonnegative $B^2$ before averaging. All other terms use $D_1$ or $D_2$, including actual phase collisions between distinct indices. This handles the dependence between planes.

For $v_X,q_X$ from the earlier low calculation, take $b$ to be the smaller of the second line and $\sqrt{q_X q_B}$. The second moment of $X+B$ is bounded by the smaller of $(\sqrt{v_X}+\sqrt{v_B})^2$ and $v_X+v_B+84WT_1(D_1)$. Its fourth moment is at most
$$
 q_X+q_B+6b+4\sqrt{q_X b}+4\min(42WT_3(D_1),\sqrt{q_B b}).
$$
Apply Cauchy–Schwarz to $X^2$ and $XB$, then to $B^2$ and $XB$. See [mixedCubic](Harmonic.lean).

## Raw fourth moment from rotations

Let $G$ be the Gram matrix of a physical pair with the output weights included, $T=\operatorname{tr}(G^2)$ and $U=\operatorname{tr}(G^4)$. Write $Z$ for raw energy minus its trace conditional on the support, as in the [edge expansion](../powers/argument.md#the-raw-quadratic-form). For each unordered distinct-site edge use $c_e=2G_{ij}$. Write $S=\sum c_e^2$, $D_e=\sum c_e^4$, and $A_e,B_e$ for sums of $c_e^2c_f^2$ over unordered pairs of different edges that are adjacent or disjoint respectively. Then
$$
 S\le2T,\qquad S^2=D_e+2A_e+2B_e,\qquad
 D_e+2A_e\le\sum_i\left(\sum_{e\ni i}c_e^2\right)^2\le16U.
$$
The last inequality uses $\sum_{e\ni i}c_e^2\le4(G^2)_{ii}$ and includes all off-diagonal squares of $G^2$ on the right.

### Inclusion probabilities after averaging

Translate every site by the same multiple of four among 32 choices, wrapping within blocks. The matrix entries change by a sign at each wrapped vertex because the output weights have period four and the rotations are negacyclic. Every surviving product has even degrees, so these signs cancel. Translation permutes the summands in each edge class. This lets us average inclusion probabilities against fixed products, even though colex sampling itself is not rotation invariant.

For four distinct sites the averaged inclusion probability multiplied by 256 lies in $[.68,.94]$. To see this, partition the four positions according to their blocks. For a block requiring $d$ distinct shifts and a colex layer $(n,k)$ put
$$
 p_{n,k,d}=4^d\binom{n-d}{k-d}/2^{98},\quad
 s_d=\sum p_{n,k,d},\quad e_d=\sum p_{n,k,d}d\lceil(128-n)/4\rceil/32 ,
$$
taking zero for $k<d$. The [first positions maximize inclusion](../powers/argument.md#two-facts-about-the-colex-law), so the upper bound is $\prod_d s_d$ over blocks with multiplicity. For the lower bound restrict to shifts falling in the free part of each layer. The common rotation misses this part at most $\lceil(128-n)/4\rceil$ times per required position. A union bound at fixed layers, then summation over independent layers, gives $(\prod_d s_d)(1-\sum_d e_d/s_d)$. [rotation](accuracy.py) verifies all five partitions. For two or three sites keep the upper bound $4^{-d}$ for $d$ total sites.

### Signed cycles

Let $C$ sum the signed products of four edge weights over distinct undirected four-cycles counted once. Their sum of absolute products is at most $B_e$. On each four-site set the three matching products $a,b,c$ satisfy $|ab|+|ac|+|bc|\le a^2+b^2+c^2$.

We also have $C\le2U$. Write $D_g=\operatorname{diag} G$. The trace of $(2(G-D_g))^4$ includes eight orientations per cycle and nonnegative repeated walks. It is at most $16U$. Indeed the difference between $\operatorname{tr}((G-D_g)^4)$ and $U$ is
$$
 -4\operatorname{tr}(D_gG^3)+4\operatorname{tr}(D_g^2G^2)
 +2\operatorname{tr}(D_g G D_g G)-3\operatorname{tr}(D_g^4).
$$
The third trace is at most the second without the factors 2 and 4, by $2d_i d_j\le d_i^2+d_j^2$. Positive semidefiniteness gives $d_i(G^3)_{ii}\ge r_i^2$ for $d_i=G_{ii},r_i=(G^2)_{ii}$ by Cauchy–Schwarz in the Gram form on $e_i,Ge_i$. Each remaining term is bounded by $-4r_i^2+6d_i^2r_i-3d_i^4\le0$.

The inclusion interval is $.81\pm.13$ after rescaling. Keep the signed part at .81 and use the absolute cycle bound only for the error. By the even edge multiplicities 1, 6 and 24,
$$
\begin{aligned}
256\mathbb E Z^4
&\le16D_e+24A_e+6(.94)B_e+24(.81 C+.13 B_e)\\
&\le16D_e+24A_e+9B_e+39U\\
&\le4.5 S^2+12(D_e+2A_e)+39U\\
&\le18T^2+232U .
\end{aligned}
$$
See [TraceCost.lean](TraceCost.lean) for the scalar inequalities. The final constant has one unit of slack. For a scaled proxy $kZ$ with $v\ge k^2T/8$ use the minimum of $16v^2$ and $(18T^2+232U)v^2/(4T^2)$, or zero when $T=0$. [traces.cpp](traces.cpp) computes the traces by cyclicity from the smaller 256 by 256 output Gram matrix $K$. Specifically $U=\sum_{ij}w_iw_j(K\operatorname{diag}(w)K)_{ij}^2$. Rotation by four leaves each squared term invariant, so the first four rows in each cell suffice with multiplier 32.

## Charging a pass

Use the [existing second and fourth power price](../powers/argument.md#from-moments-to-rejection). For the cap, raw and joint choices substitute the sharper fourth norms for raw proxies. For split and shift take the center $c+9856+9632-s+h_0$, with $h_0$ the high center. Use the positive part of $R$ for the second-power term with cap 7,520. Use the absolute value of $X+B$ plus the raw high proxy and the common opening deviation, all inside one absolute value, for the fourth-power term. Apply the norm triangle inequality to add the high proxy. It has mean zero, so the absolute mean of the resulting sum is at most the second norm of $X+B$. Then apply the [shared-point correction](../powers/argument.md#the-shared-partial-opening-point) before selection.

Round centers up to multiples of 50, retain exact caps and test the [finite choices](policies.py) before drawing. With fixed cost $a$, expected penalty bound $b$ and $S_0=512\cdot10^9$, return 1 if no valid choice exists or $a\ge.995S_0$. Otherwise the [first-passing argument](../residue/argument.md#first-passing-proposal-and-l3-attempts) gives
$$
 \Lambda_H(S_2,T_2)=\min\left(1,\frac{200b}{199(.995S_0-a)}+(199/200)^{4096}\right).
$$
The proposal comparison uses the uniform L2 rejection bound below .005. The last term uses fresh L3 attempts on the reached history. This choice of cutoff is only for the analysis. No additional message, random draw, rejection rule or verifier check is required.
