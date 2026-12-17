# The two partial openings and the shared image map

[Summary](argument.md) · [span and moment code](partial.py) · [harmonic certificate](harmonic.json) · [joint arithmetic](budget.json)

Use the [prior probability model](../rawjoint/argument.md#scope), its 56-entry family, either placement test and the zero ordinary opening. The independent uniform setup is an auxiliary measure. The final change of measure and the honest selection rule are included in the budget statements. The field has $q=2^{32}-99$, $K=\mathbb F_{q^4}$ and $Q=q^4$. Row indices start at zero.

## A marginal rank argument that avoids the ordinary quotients

In the [layout](../row4/rank.md#what-the-row-reads), response $j$ at L2 occupies columns $3j,3j+1,3j+2$ in the concatenation of the 512-column S3 rows. Take complete triples at the following positions.

| S3 row | L2 positions inclusive | Number | Tail of S2 block 29 used here |
|---|---|---:|---|
| 1 | 171–223 | 53 | End of T1 and the consistency quotient |
| 2 | 432–511 | 80 | Bits of reduced B1 values |

We exclude 224–431 from this argument. These positions contain ordinary A1, B1 and D1 quotients. The full partial openings still include their contributions.

For the first marginal vary only the [block-20 groups](../zrows/argument.md#where-the-probability-of-rank-failure-is-evaluated) at even big addresses 72–88. This leaves S1, all late T1 products and the consistency quotient fixed. The latter uses Z1, E1 and the fixed point, as in the [formal observation list](../placement/rank.md#what-can-change-with-these-variables). The variable groups change no other contribution to the 53 chosen L2 responses. On the second marginal first apply the [odd-slot comparison](../row4/rank.md#joint-rank-on-odd-slots) to the reduced products, then vary the same block-20 groups. The selected response offsets are fixed because the required tail uses only these reduced values. A possible inactive fourth slice is unaffected. The failure allowance $2^{-246}$ from that argument suffices. The two comparisons need only bound the two marginal failure probabilities. We never condition one on the success of the other.

The balanced-digit injection costs at most 1.001 for each marginal test. In the independent digit comparison the selected low vectors are independent across positions. Each is uniform on a coset invariant under all shifts by even vectors modulo 16, by the [odd challenge inverse and packing calculation](../zrows/argument.md#where-the-probability-of-rank-failure-is-evaluated). The 128 scalar entries of the low vector represent 32 elements of $K$ before the invertible packing. For any fixed affine $K$-space of dimension $d<32$, its preimage has codimension $4(32-d)$ over $\mathbb F_q$. Take scalar pivots and condition on the parity coset and all nonpivots. Each pivot then has eight distinct independent balanced choices. At most one tuple satisfies the equations. The probability of containment is at most $2^{-12(32-d)}$.

After the first vector, each new sample either enlarges the affine span by one or stalls. Failure to fill $K^{32}$ with $m$ vectors requires at least $m-32$ stalls. Group the first $m-32$ stalls by the current dimensions $d=0,\ldots,31$. Once the counts are fixed, the order up to the last such stall is forced, with unit upper bound on each increase. Factor out $2^{-12}$ per stall. The number at dimension 31 is determined by all other counts. Summing their geometric series and allowing one extra factor bounds failure by
$$
 L(m)=2^{-12(m-32)}\prod_{k=1}^{32}(1-2^{-12k})^{-1}.
$$
So $1.001(L(53)+L(80))+2^{-246}<2^{-245}$. The [setup transfer](../nine/arithmetic.md#selection-and-change-of-measure) gives a joint exception below $2^{-223}$, charged before L3. The full 512 inputs of each row span because its subset does. We do not need joint rank across the two rows.

## An endpoint test valid for every full-span row

Fix S3. Its other inputs, including the ordinary quotient positions, may be arbitrary. With $\rho$ uniform in $K^9$ the partial is multilinear evaluation of the 512 entries. For any nontrivial additive character of the 128 output scalars, use the [trace representation](../images/partial.md#what-holds-for-every-legal-input) of the corresponding linear functional. Its polynomial inside the trace has a nonzero nonconstant coefficient. Otherwise the differences of the Boolean input values would lie in a proper $K$-linear kernel, contradicting full affine span. Choose an axis with nonzero derivative. The derivative has degree at most eight in the remaining variables and vanishes with probability at most $8/Q$. Off that zero set the last axis makes the character average exactly zero. Every nontrivial coefficient of the output law therefore has absolute value at most $\epsilon=8/Q$.

Write $D(y)$ for the sum of the seven balanced base-32 digit squares of a centered scalar and $P=\sum_i w_i D(y_i)$ with 32 weights one and 96 weights two. We center at $B=115248=224\cdot514.5$. The maximum excess is $\Delta=344960-B=229712$. The next two bounds for $J(s)=\mathbb E e^{s(P-B)}$ require neither output independence nor separate endpoints.

### Projection onto small groups

For $k=4,\ldots,7$ take the 128 cyclic groups of $k$ consecutive physical scalars. Each scalar occurs $k$ times. Apply Hölder with equal weights and inside each group use tilt $128s/k$. For a group score $F$ the additive Fourier expansion and Cauchy–Schwarz give
$$
 \mathbb E F\le \mathbb E_{\rm unif} F+
 \epsilon\sqrt{(q^k-1)\mathbb E_{\rm unif} F^2}.
$$
Bound each uniform term by the [full-grid digit comparison](../nine/arithmetic.md#centering-and-caps). The four possible starting residues have equal frequency. Taking the fourth root of the product gives the group bound.

### A trigonometric majorant on the prime field

This is the sharper estimate at the useful intermediate tilts. For the low six digits $d_j$ let $n_j$ be the nearest integer to $q/32^{j+1}$. Take these coefficients in order from the least significant digit.

| $j$ | $n_j$ | $a_j$ | $b_j$ | Upper phase error in digit units |
|---:|---:|---:|---:|---:|
| 0 | 134217725 | 35 | 231 | 1.500001 |
| 1 | 4194304 | 46 | 230 | 2.046876 |
| 2 | 131072 | 21 | 237 | .563965 |
| 3 | 4096 | 20 | 238 | .517624 |
| 4 | 128 | 20 | 238 | .516176 |
| 5 | 4 | 20 | 238 | .516131 |

For a centered lift $y$, the distance of $32n_jy/q$ from $d_j$ modulo 32 is at most
$$
 \delta_j=16q|32^{-j-1}-n_j/q|+\frac{16(32^j-1)}{31\cdot32^j}.
$$
The first term accounts for moving the frequency and the second for **all** lower digits. Thus with $m=|d_j|$,
$$
 d_j^2\le a_j+b_j\sin^4(\pi(m-\delta_j)_+/32)
       \le a_j+b_j\sin^4(\pi n_j y/q).
$$
The [integer and rational check](harmonic.py) tests the first inequality for $m=0,\ldots,16$. It uses $3.14159<\pi$ and the sine series through the negative degree-eleven term on $[0,\pi/2]$. The second follows from monotonicity in distance to the nearest multiple of 32. Allow four for the top digit.

For $x=sb_j$ majorize the exponential of $x\sin^4$ by its degree-12 Taylor polynomial in $x\sin^4$ plus $R(x)=e^x x^{13}/13!$. Each $\sin^{4k}$ has Fourier degree $2k$, coefficient absolute sum one and constant term $\binom{4k}{2k}/16^k$ by the binomial theorem. Every product of the six polynomials has zero frequency only when all factors use their constant terms. Indeed $24\sum n_j<q$, and each $n_j$ is greater than 24 times the sum of all smaller frequencies. This avoids treating the six true digits as independent.

With $v=4+\sum a_j-514.5$, an upper bound on the constant coefficient and an upper bound on the absolute coefficient sum of the centered scalar majorant are respectively
$$
 M(s)=e^{vs}\prod_j\left[R(sb_j)+
 \sum_{k=0}^{12}\frac{(sb_j)^k}{k!}\frac{\binom{4k}{2k}}{16^k}\right],\qquad
 L(s)=e^{(v+\sum b_j)s}\prod_j(1+R(sb_j)).
$$
The second bound uses $e^x+R(x)\le e^x(1+R(x))$ at $x\ge0$. Expand the product over the 128 scalar coordinates. Only the all-zero frequency has unrestricted expectation. This proves
$$
 J(s)\le J_*(s)=M(s)^{32}M(2s)^{96}+\epsilon L(s)^{32}L(2s)^{96}.
$$
We also use $J(s)\le J_*(s_0)e^{(s-s_0)\Delta}$ when $s>s_0=.000465$. Take the smallest of these bounds, the group bounds and the deterministic cap. Codes 128 and 129 in the [certificate](budget.json) denote the direct and extended trigonometric bounds.

### A common endpoint for both rows

By Cauchy–Schwarz,
$$
 \Pr_\rho(P_1+P_2>t\mid S3)\le
 e^{-s(t-2B)/2} J(s).
$$
This holds for each fixed source satisfying the two span tests with a fresh endpoint, before endpoint tests or postselection. The [table](partial.json) searches $s=120,125,\ldots,850$ in units of $10^{-6}$. At 400,000 the group bound alone gives 16 bits and the trigonometric bound gives 25. At 500,000 the corresponding numbers are 37 and 57. These are conditional marginal bounds. The full estimate below uses exponential moments directly.

## Keeping the earlier images while charging the two partials

Use the [prior two-plane argument](../rawjoint/joint.md#integrating-the-two-planes-alongside-ten-rows) in its ten endpoint classes and 19 mask bands. At global tilt $t$ and A3 pair weight $x$ expressed as a fraction, put $u=t/x$. Write $O(t)$ for the [old partial estimate](../row4/concentration.md) for rows 0, 3, 4 and 5, and $M_n(u)$ for the [uniform comparison](../nine/arithmetic.md#centering-and-caps) for $n$ images.

Both new partials are functions of S2, the L2 draws and the fresh endpoint. Insert them at global tilt into every comparison, just as for the four older partials. The previous integrations through rows 6 and 7 preserve these inputs and the two span indicators. The S3 sources of rows 0–5 all come from Z2. None uses T2. After the older factors are gone the original tape marginal remains. The earlier short observation argument for the four image rows can change the two ordinary quotient intervals. Therefore the new partials cannot be held fixed inside that shorter image calculation.

On the endpoint class of mass allowance one, split this last integral by Hölder with weights $1-w,w/2,w/2$ for the earlier four rows and each new partial. In the first branch discard the two new span tests. In each of the other branches retain the appropriate span indicator, discard other restrictions and integrate the endpoint at fixed source. The pair image factor occurs in four comparisons, each of weight $x$, so the previous factor $O(t)M_8(u)^{4x}$ becomes
$$
 \left[O(t/(1-w)) M_8(u/(1-w))^{4x}\right]^{1-w}
 J(2t/w)^w.
$$
Choose $w=.10,.15,.20$ or charge the two maximum excesses deterministically. In all smaller classes use the deterministic option. The earlier endpoint and band allowances are still paid exactly once. In particular no small conditional endpoint probability is being divided out of the two new moments.

For $I=\{0,3,4,5,6,7,8,9,10,11\}$ the [190 cases](budget.json) give, except for joint mass below $2^{-171}$,
$$
 U+H+\sum_{i\in I}T_i+\sum_{i=0}^{11}P_i
 \le22630000+.000989W .
$$
No new image-rank condition is needed here. At $W=996000000$ this leaves $24950000-49152-22630000-985044=1285804$ for the missing sixteen images. Their uniform comparison center is 1,843,968. An upper estimate centered there cannot close the separate remaining allowance.

## A second calculation charging the actual image rank

This bound uses a different observation order. Keep the [smaller pre-A2 tree](../images/rank.md#smaller-observation-tree) through S2. In particular keep the full ordinary quotient observations including the high A1 product, formal B1 and D1, the earlier T1 products and the first F1 product. Stop before observing A2 and before retaining the A3 taps. Fix the earlier coins. A leaf is a uniform affine fiber of setup scalars because each observation is affine given the preceding ones. All six S3 input rows 0–5 are fixed on each such leaf.

For each output pair $(0,1),(2,3),(4,5),(6,7)$ consider the linear map on the fiber directions to the 12 ring images for those six source rows. In the 1,536 physical scalar outputs take a maximal independent list by processing weight-two coordinates first, then weight-one coordinates, in index order. Let $D_a$ be the sum of weights omitted in this pair, $D=\sum_a D_a$. This variable uses only the fixed leaf and earlier coins. It is zero for full rank. It measures 48 images across the four pairs, since retaining the extra information can also affect the previously treated rows. It is unrelated to the double rejection event in [the sign calculation](joint.md).

The selected coordinates are jointly uniform on the affine leaf. Each omitted coordinate can cost at most $1540-514.5=1025.5$ times its weight above center. Therefore, after subtracting $1025.5D_a$, the exponential moment of centered image energy at tilt $u$ is at most $M_8(u)M_4(u)$. Unused scalar factors in the comparison are at least one by Jensen on the centered full grid. The choice of list is independent of the unrevealed setup directions. No independence between pairs is used.

To justify the order, insert the corrected image quantity in its own pair comparison. The [earlier replacement](../images/rank.md#smaller-observation-tree) of B2 preserves the leaf data, and the comparisons for T2-fed rows first retain the relevant A3 taps with the earlier answers fixed. The [row-6 and row-7 corrections](../seven/setup.md#what-the-comparison-retains) use only big slots at least 256, keep the active A0 reads and formal B0 and preserve this pre-A2 leaf. After those integrations discard all unnecessary indicators and taps. Return to the original uniform-tape marginal of the remaining factors and integrate the pair on the described affine leaf. The six partials and the new span indicators stay fixed. No rank distribution is asserted after conditioning on A2 or on the A3 taps. There is no such conditioning when integrating this last map.

It remains to integrate six partials in the marginal over leaves. Split by the same Hölder argument, now **after** the image integration. Replace $O(t)M_8(u)^{4x}$ by
$$
 O(t/(1-w))^{1-w}J(2t/w)^w [M_8(u)M_4(u)]^{4x}.
$$
Use $w=.30,.35,.40$ in the full-mass class or the deterministic choice as before. In other classes charge the maximum excess of the two partials. The final probability applies to an observable with a rank penalty. There is no extra protocol test, transmitted rank or changed challenge law.

## Joint transfer and the remaining deficit

The [outward calculation](budget.py) uses the previous compensated position estimates at each chosen tilt. It preserves the prior exceptions, adds the transferred span failure once and charges the restricted likelihood and 4,096 possible proposals in each band. The tilt changes for the first ten bands of the mass-one class only, with indices $161-j$ in the first calculation and $138-j$ in the second for $j=0,\ldots,9$. Every computed slope is below .000989. All changes of moment factors use the original rounded constants in the denominator or an upward evaluation of the ratio including the inverse factor.

The full result outside joint exceptional mass below $2^{-173}$ is
$$
 U+H+\sum_{i=0}^{11}(T_i+P_i)
 \le24520000+.000989W+1025.5D.
$$
With the 49,152 suffix and the [L4 sampler and correlation assumptions](../single/admission.md) including $F_4\le20500000$, it suffices that
$$
 989W+1025500000D\le380848000000.
$$
For example $W\le250000000,D\le130$ qualifies. At full rank the limit is 385,083,923. Adding $(971/1000)^{4096}$ gives joint mass below $2^{-172}$ for reaching the indicated class, selecting at L3 and exhausting at L4. The calculation gives **no upper bound** for paths outside these assumptions or for L3 exhaustion on this family.

The [sensitivity rows](budget.json) re-evaluate the exponential bound at the largest integer intercept compatible with each raw ceiling when $D=0$, including the L4 retry charge. They use the same tilts. Each is a separate estimate and the bit counts are lower bounds on certified exponents. A low exponent is a limitation of the bound. It does not measure a protocol failure rate.
