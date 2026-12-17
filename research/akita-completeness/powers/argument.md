# A second and a fourth power for each column

## Scope

Use the [earlier experiment, stream and layout](../residue/argument.md#statement) on the [direct dense fp32 schedule](../refs/schedule-catalog.tsv#L94). Fix the root and ordinary query independently of the ideal setup and prover coins. Freeze a reached prefix before the L2 nonce search including the packed $S_2$ and the actual $T_2$ images under repeated setup addresses. The following estimates hold for arbitrary such inputs. All choices among valid upper bounds depend only on the frozen inputs. Continue unused independent ideal draws through earlier stops for the analysis.

Each of 30 independently drawn challenge masks has 31 sites chosen by a uniform rank among the first $2^{98}$ colex subsets. Given the supports, the signs are independent and fair. All response rows use the same signs. For each of the 512 columns, retain the [packing convention](../residue/argument.md#column-layout) and write
$$
 E\le c+L+M+H+D
$$
on a passing proposal. The fixed term $c$ includes the exact images, the binary cap and the partial-opening center. $L,M,H$ are the low, middle and high energies for the three corresponding pairs. Each pair has 256 scalar entries with weights $w_i=1$ on multiples of four and 2 elsewhere, $W=\sum w_i=448$, $W_2=\sum w_i^2=832$ and cap $K=64W$. The common opening point supplies the deviation $D$. Its coordinates are independent of the proposal before selection. We never require independent deviations at different columns.

## Two facts about the colex law

Use the [30-layer decomposition](../residue/argument.md#sampling-without-replacement). In layer $(n,k)$ the free sites form a uniform $k$-subset of $[0,n)$ with some additional forced sites. Its probability is $\pi_{nk}=\binom nk/2^{98}$. The [enumeration](constants.py) checks that all $n\ge4$.

For $1\le d\le4$, the first $d$ positions maximize the probability of joint inclusion. To see this, replace any required position $j$ by a smaller unrequired position $i$. Keep supports already containing both. In all others exchange $j$ for $i$. The colex rank decreases, the changed supports omit $j$, and reversing the exchange recovers the original. Iteration reduces to the first $d$ sites. The favorable count is then $\sum_{n,k}\binom{n-d}{k-d}$ with zero terms for $k<d$. Dividing by $2^{98}$ gives at most $4^{-d}$, and at most .246 when $d=1$. Different blocks multiply, so these bounds apply to any indicated sites in the full matrix.

For one block take $0\le f_j\le1$, put $t=\sum_{j<121}(1-f_j)$ and $v=\sum_{121\le j<126}(1-f_j)$. We use
$$
 \mathbb E_B\prod_{j\in B} f_j\le e^{-.245t-.190v}. \tag{1}
$$
Discard forced factors. In each layer the [elementary symmetric product inequality](../residue/Layers.lean) bounds the expectation by $\exp(-(k/n)\sum_{j<n}(1-f_j))$. The sum in that exponent is at least
$$
 \ell_{nk}=\max(0,t-(121-n)_+)+1_{n=126}v .
$$
After normalization, it suffices to check $\sum\pi_{nk}\exp(.245t+.190v-(k/n)\ell_{nk})\le1$. This function is separately convex between consecutive breakpoints $t=0,121$ and $t=121-n$ for $n<121$, and throughout $v\in[0,5]$. [chord](Powers.lean) interpolates affine exponents in either variable. The origin gives equality. [constants.py](constants.py) checks all other vertices with outward rational bounds. Multiplying (1) over the 30 blocks preserves the exact without-replacement support law.

## The raw quadratic form

For a physical pair let $A$ be the 256 by 3,840 integer matrix of all rotations and $G=A^T\operatorname{diag}(w)A$. Write $B$ for the selected sites, $Q$ for the weighted squared response, and $Z=Q-\operatorname{tr}G_{BB}$. As in the [earlier trace calculation](../residue/argument.md#raw-quadratic-forms), use $V=\lceil\operatorname{tr}(G^2)/8\rceil$ and the deterministic trace upper bound $T$. We now have
$$
 \mathbb E Z=0,\qquad \mathbb E Z^2\le V,\qquad
 \mathbb E Z^4\le16V^2. \tag{2}
$$

To prove the last claim, use unordered distinct-site edges $e=\{i,j\}$, weights $c_e=2G_{ij}$ and
$$
 Z=\sum_e c_e\,1_{e\subset B}\varepsilon_i\varepsilon_j .
$$
The signs eliminate every ordered four-edge term with an odd vertex degree. Each surviving product needs at most four vertices. Repetitions count with their multinomial multiplicities.

* On two vertices the same edge occurs four times. Its charge is at most $c_e^4/16$.
* On three vertices there are two adjacent edges twice each. A triangle with one edge doubled would have two odd degrees. The six orderings cost at most $(6/64)c_e^2c_f^2$ per unordered pair.
* On four vertices every degree is two. On this fixed vertex set let $p,q,r$ be the products of edge weights in its three perfect matchings. The contribution before multiplying by the common inclusion probability is
$$
 6(p^2+q^2+r^2)+24(pq+pr+qr).
$$
  The first part counts doubled disjoint edges. Each pair of different matchings makes a four-cycle. Using $pq+pr+qr\le p^2+q^2+r^2$ and inclusion at most $1/256$ bounds this by $(2/16)(p^2+q^2+r^2)$ after weighting. This treatment allows negative coefficients.

Together these give at most $(\sum_e c_e^2)^2/16$. Now $\sum_e c_e^2\le2\operatorname{tr}(G^2)\le16V$. See [twoVertices through rawMoment](Powers.lean) and the direct ordered-edge check in [constants.py](constants.py).

The [raw middle and high lines](../residue/argument.md#raw-quadratic-forms) each give a center and a centered upper proxy $R=aZ$ on a pass. Taking the deterministic cap gives the zero proxy. A sum of two such proxies with second-moment bounds $v_1,v_2$ has second moment at most $v=(\lceil\sqrt{v_1}\rceil+\lceil\sqrt{v_2}\rceil)^2$ and fourth moment at most $16v^2$ by the triangle inequalities for the two norms. This does not use independence across pairs.

## Fourth moment for the low pair

Use the [parity-grid characters](../residue/argument.md#joint-residue-moments) $\chi_k(z)=\exp(\pi\mathrm i k z/128)$ on the 128 residues of fixed parity $p$. The balanced low digit is $x=((z+8)\bmod16)-8$. Put $f_i=x_i^2-(22-p_i)$ and $X=\sum_i w_i f_i$. Then $L-9856\le X$. Conditional on supports the parities are fixed, whereas all signs still vary.

Compare to independent uniform samples on those same parity grids for the sole test $X^4$. The functions have mean zero, second moments at most 420 and fourth moments at most $3\cdot420^2$, by finite enumeration. In the independent comparison only single fourth powers and pairs of squares survive. This gives at most $3(420 W_2)^2$ by [uniformFourth](Powers.lean).

### The character error

Each nonconstant frequency has the form $16k$, $1\le k\le7$. For either parity the sum of Fourier magnitudes on odd $k$ is at most 32 and the sum on nonzero even $k$ at most 10. On the even grid this follows from the exact values over $\mathbb Q(\sqrt2)$, and on the odd grid from the [interval calculation](constants.py).

In a product of four factors, add frequency indices on repeated rows modulo eight. If every aggregate vanishes, the character product is constant on the grids and the expectation matches the independent comparison exactly. Otherwise take $D_0$ to be the set of rows whose aggregate is odd. If it is empty, divide the nonzero aggregates by their largest common power of two and form $D_0$ from the resulting odd entries. Let $h(D_0)$ be the number of odd sites in the sum of those rows of $A$. This is a bitwise XOR count.

At these sites the absolute cosine in the [shared sign product](../residue/Charge.lean) loses at least .076 when some aggregate is odd, or .292 when all were even. Indeed the unreduced phase index modulo eight is respectively odd or nonzero even. In the latter case it can also be four. Let $a$ count input blocks with any odd coefficient in either cell. Translating all rows together preserves $h$. Across active blocks at most $2a$ of the odd sites lie beyond shift 125 and $5a$ in shifts 121 through 125. By (1) and [retainedLoss](Powers.lean) a valid attenuation bound, with $\lambda=76$ or $292$, is
$$
 B_\lambda(D_0)=\exp\left(-\lambda(245h(D_0)-765a)_+/10^6\right).
$$
For a fixed set $D_0$ the bound **before** averaging is the same product for every frequency tuple in the group. Each selected odd site costs a factor $1-\lambda/1000$, each other site a factor one. At each support we can pull that common product outside the sum over frequencies, then use the uniform mass bounds. Only after that step do we apply (1). In the all-even aggregate case the union estimate below allows the full mass separately for each possible set. This order matters because the parity grids themselves depend on the supports.

Define
$$
 R_{d,\lambda}=\frac{d!}{W^d}\sum_{|D_0|=d}
 \left(\prod_{i\in D_0} w_i\right)B_\lambda(D_0).
$$
[parity.cpp](parity.cpp) bounds these eight values from above. The pair is indexed by $2i+b$ for coefficient $i$ and cell $b\in\{0,1\}$. For each nonempty subset put an origin just before a smallest circular gap by shifting its starting index to 0 or 1. Thus a two-element representative has offsets $0,j$ with $j\le128$. A third offset satisfies $2j\le k\le256-j$, a fourth $k+j\le l\le256-j$. Translate back by all 128 even shifts. Equal minimum gaps and stabilizers can overcount, which increases this sum of nonnegative terms. Weights repeat every four shifts. The program uses the same offset convention to rotate the parity bits, storing two 64-bit words per input block.

### Counting repeated rows

If exactly $k$ among the four indices are odd and the odd aggregate set has size $d>0$, then $k-d=2p$. For fixed $D_0$, choose one distinguished occurrence for each of its rows and pair equal occurrences among the remaining odd indices. Every allowed tuple has such a description. The number of choices of positions and pairings is $k!/(2^p p!)$. Summing paired row weights costs $W_2^p$. The other $4-k$ positions are unrestricted. The absolute error from these terms is bounded by
$$
 \sum_{d=1}^4\ \sum_{\substack{d\le k\le4\\k-d=2p}}
 \binom4k 32^k 10^{4-k} W^{4-k+d}
 \frac{k!}{d!\,2^p p!} W_2^p R_{d,76}.
$$
If no aggregate is odd but some aggregate is nonzero, cover the possible $D_0$ after division by marking one occurrence of each of its $d$ distinct rows. Use full coefficient mass $42^4$ and allow arbitrary other positions, giving at most
$$
 42^4 W^4 \sum_{d=1}^4\binom4d R_{d,292}.
$$
Adding the two error sums to the uniform fourth moment gives [low_fourth](combine.py). This treats coincident rows as separate indices. Linear dependencies, including identical entries, are allowed and can make the result weak.

## A sharper middle second moment

For the balanced middle digit after the low carry put $g=y^2-43/2$, $Y=\sum_i w_i g_i=M-9632$. The values at $2i$ and $2i+1$ coincide, so shifting parity changes the phases of the Fourier coefficients but preserves their magnitudes. See the [earlier inversion convention](../residue/argument.md#joint-residue-moments). We use (1) on the same absolute cosine products for all masks. The [integer fees](fees.txt) lower bound $1-|\cos(\pi d/128)|$ in units of $10^{-5}$ for distances $0\le d\le64$. Simultaneous translations use the worst circular deletions of two and seven shifts, as in the [lag argument](../residue/argument.md#rotations). Both deletions use the same orientation across all input blocks.

### A single scalar

For row $a$, all cosines at frequency one are positive since $|a_j|\le16$. A per-site negative log upper bound $b_j$ from [constants.py](constants.py) gives by Jensen and one-site inclusion
$$
 \mathbb E_B\prod_{j\in B}\cos(\pi a_j/128)
 \ge\exp(-.246\sum_j b_j)=F_1 .
$$
The implementation rounds this lower bound down. Let $F_2$ bound the absolute product in expectation for the second harmonic using (1). Let $F_3$ be a common upper bound on these expectations for absolute frequencies 3 through 64. It uses the least retained squared distance on the first 121 shifts, the loss lower bound $d^2/4096$ and the coefficient .245. With either parity the [interval transforms](constants.py) give
$$
 -\mathbb E g\ge26.1F_1-7F_2-30F_3,\qquad
 \mathbb E g^2\le\min(1807,379-213F_1+443F_2+1810F_3).
$$
Indeed twice the real part at frequency one is at most $-26.1$ for $g$ and $-213$ for $g^2$. Bounds for both signs at frequency two are 7 and 443. The mass on the remaining frequencies is at most 30 and 1810, respectively. The constant of $g$ vanishes and that of $g^2$ is $1513/4$.

### Two different scalars

For distinct row indices $a,b$, the two absolute frequencies 1 and 2 paired with one another give a nonpositive total. For either parity the signed first coefficient has real part below $-3$, the second above 3, and each imaginary part has absolute value below 1. This applies to negative representatives by conjugation. Every real part of the products is negative and all cosines in the sign average are nonnegative since $|a_j\pm2b_j|\le48$, also after swapping. We may drop the contribution for an upper bound.

Let $A_s$ denote the sum of magnitudes at $\pm s$ for $s=1,2,3$. The [pair calculation](spectral.cpp) uses the following covering.

* For ordered absolute frequencies $(1,1),(2,2),(1,3),(3,1)$ use combined mass bounds 683, 45, 81, 81. Each multiplies the average of the two relative sign bounds. In each pair of magnitudes the two frequency signs have equal weight.
* For a 3 partnered with a 2 or 3, use $A_3(A_2+A_3)\le32$ times the [partner elimination bound](../residue/argument.md#middle-digits-and-the-mixed-term) starting at 3. Charge both directions, covering $(3,3)$ twice.
* For any absolute frequency at least 4 use the same elimination starting at 4. Its mass is at most 27 against total mass at most 63. Both directions are charged.

Cap the result at 1807 and sum with the original orbit weights. Let $M_2$ denote this upper bound on $\mathbb E Y^2$, and $s$ the nonnegative part of the rounded-down total mean saving. Then $s\mathbb E Y\le-s^2$, so $M$ has center $m=9632-s$ and proxy $Y+s$ of second moment at most $M_2-s^2$. For a joint low and middle proxy use the [earlier mixed coefficient bound](../residue/argument.md#middle-digits-and-the-mixed-term) with this new saving, or Cauchy–Schwarz if smaller or the mixed bound is unavailable.

## The shared partial-opening point

At a fixed column take $n=0$ if the projected set is empty. Otherwise use the [earlier second moment](../residue/argument.md#one-shared-opening-point) $n=\lceil(1513/4)\sum_{i\in P}w_i^2\rceil+1$. For the same deviation $D$,
$$
 |\mathbb E D|\le .001,\qquad \mathbb E D^2\le n,\qquad
 \mathbb E D^4\le4n^2 .
$$
For the last bound each independent centered squared digit has fourth moment at most three times its variance squared. The independent fourth moment is therefore at most three times the squared sum of variances. The [one-block comparison](../excess/argument.md#the-shared-point) and the digit mass bound increase this to at most $3(2^{32}/q)^{128}n^2+(9/q^4)(224\cdot1200)^4\le4n^2$ for $n\ge1$. Use $D=0$ at $n=0$. Cauchy–Schwarz gives $|\mathbb E D^3|\le2n\sqrt n$.

Write $U$ for a sum of raw proxies and possibly the low proxy, chosen before the proposal. If $\mathbb E U^4\le u^4$, $\mathbb E U^2\le v$ and $|\mathbb E U|\le m_0$, then
$$
 \mathbb E (U+D)^4\le
 u^4+.004u^3+6vn+8m_0 n\sqrt n+4n^2.
$$
Use independence before selection, the expansion and Hölder's inequality for the third absolute moment. In [fourth](combine.py) $u$ and $\sqrt v$ are rounded upper bounds obtained by the triangle inequality. Only the low proxy can contribute to $m_0$, for which the [earlier absolute mean bound](../residue/argument.md#low-digits) suffices. See [weightedFourth](Powers.lean) for positive norm bounds and [pointCorrection](FourthPrice.lean) for the scalar inequality. A proxy with zero norm is zero almost surely.

## From moments to rejection

For each column pick a fixed center $u$ including the fixed energy and the three chosen plane centers. We need $E-u\le X+Y$ on a pass, $0\le X\le t$, $Y\ge0$ and unconditional bounds $\mathbb E X^2\le v$, $\mathbb E Y^4\le w$. The following table gives the choices. Use the positive part of the first indicated proxy and the absolute value of the second. Add $D$ **inside** that absolute value. Raw middle and high use (2). The middle residue proxy uses the preceding Fourier estimate.

| Choice | Proxy for $X$ | Proxy for $Y$ before adding $D$ | Cap $t$ before rounding |
|---|---|---|---:|
| cap | 0, with low center $K$ | raw middle and high | 0 |
| raw | low | raw middle and high | $K-9856$ |
| joint | 0 | low, raw middle and high | 0 |
| mixed | low and middle residue | raw high | $2K-9856-m$ |
| middle | middle residue | low and raw high | $K-m$ |

For the first proxy in this table, take the **actual** low energy minus 9856 whenever low is included. Its positive part after adding any middle term is dominated by the positive part using the parity-centered low proxy. The latter gives the second-moment bound, while the former gives the cap. For $Y$ always use the parity-centered low proxy if low is included. All the extended proxies used for moment estimates are defined even on failed draws.

Round $u$ up to a multiple of 100 and $t$ up to a multiple of 1,000. For a price step with left endpoint $e>u$ put $g=e-u$. For $D_0=10^9$ and a positive integer $k$, minimize $D_0x^2+k(g-x)^4$ over $0\le x\le\min(g,t)$. This lower bounds $D_0X^2+kY^4$ whenever $E\ge e$ by using $x=\min(X,g)$. The derivative has the sign of $D_0x-2k(g-x)^3$. Integer bisection brackets a minimizer by $l,h$ with $D_0l\le2k(g-l)^3$ and either $h=t$ or $D_0h\ge2k(g-h)^3$. Thus
$$
 b(g)=D_0 l^2+k(g-h)^4\le D_0 X^2+k Y^4 .
$$
[energyPrice](FourthPrice.lean) verifies this bound, including the endpoint minimum. For $t=0$ use $k g^4$ directly.

Take an initial fixed price $a=C(u+\mathrm{cut})$ from the [existing table](../columns/argument.md#the-scalar-table). For every higher step at $e$, the first integer is 49 below its listed capacity. Set $B=2^{112}$ and choose the maximum $b_*$ of $(C(e)-a)\lceil B/b(g)\rceil$ and zero. The final table interval already reaches the saturation price. Thus on every pass
$$
 C(E)\le a+(b_*/B)(D_0 X^2+kY^4).
$$
Round the variable cost $b_*(D_0v+kw)/B$ up. The [selection calculation](combine.py) can use any combination of these offers made before drawing the masks or the point. With fixed prices summing to $A$ and variable costs to $P$, the one-proposal probability of a pass with total price at least $.995S$ is bounded by $p=\min(1,P/(.995S-A))$ for $S=512\cdot10^9$ if $A<.995S$, or 1 otherwise. This is Markov's inequality on the sum of the nonnegative penalties, with no independence across columns.

The [same first-passing argument](../residue/argument.md#first-passing-proposal-and-l3-attempts) gives
$$
 \boxed{\Lambda_4(S_2,T_2)=\min(1,(200/199)p+(199/200)^{4096}).}
$$
It uses the one-draw L2 rejection bound below .005 and fresh independent L3 attempts at the reached history. The bound concerns reaching L3 and exhausting its coefficient attempts jointly. Integrating over earlier prefixes still requires the joint law of $S_2$ and $T_2$ under setup reuse.
