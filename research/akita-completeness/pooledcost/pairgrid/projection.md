# A projection test using the upper two bits

Use the character and observation fiber of [blocks 6–9](rows.md). Fix the block b. For a length L choose the first interval of L consecutive positions whose low planes are in the block. Among S1 rows 65–108 retain the rows where this whole interval comes from one native product. The [enumeration](window_rank.log) finds $h=4(12-L)$ such rows. The selected products can be identical as random variables. Each is separately uniform because all rows are active.

Fix U and all the masks except these h. Every offset is permitted. For one hit take the vector l of the balanced low digits on this interval, of length $N=2048L$. It is the unmodified integer vector on $[-8,7]^N$. We first bound the real dimension of the span of all such vectors, for the current character, transcript and frozen data.

## Two divisors

Use the projected cap P of [the dimension estimate](rows.md#how-many-equations-concern-one-target), rounding the unprojected width up to the next listed cap first. Form columns from all hits. For $k=1$ the columns are over the integers. For $k=2$ combine the two parts of each pair as Gaussian integers with the imaginary unit reducing to $\sigma$ modulo the prime over q of norm q. The columns reduce into a subspace of dimension at most P. The projection was imposed directly on the low planes, so no response space needs to be added to P.

Modulo 16 the columns factor through $m=128h+1$ coordinates. The actual integer response is affine in the h masks on the frozen data, before the low digit reduction. There is no field wrap by $110\cdot31\cdot4<q/2$. The constant accounts for all other masks. This factorization is valid also for the Gaussian columns, taking the same mask entries.

For a nonzero minor of order $s>P$ the [two-divisor bound](../eightrows/detector.md#two-reductions-of-a-minor) would give
$$
 q^{2(s-P)}16^{2k(s-m)_+}\le(64ks)^{ks}.
$$
Indeed the two rank factorizations lift separately. In the determinant expansion at least the deficiency many columns must come from each lift's error terms for its corresponding divisibility. The divisors are coprime. Each entry has squared magnitude at most $64k$, so Hadamard gives the right side after raising to power $2k$. [window_rank.py](window_rank.py) supplies s and checks the strict opposite by integer arithmetic. Thus the unpaired real vectors span dimension at most $k(s-1)$ even for the complex columns. There exists a real orthogonal projector D of rank
$$
 c=N-k(s-1)-1
$$
killing all hit vectors and the constant vector.

## A test with restricted frequencies

Put $r=l\bmod 4$ in $[0,3]$ coordinatewise and
$$
 y=\frac{(2l+1)-(2r-3)}{\sqrt{80}}.
$$
At a hit, $\|Dy\|^2\le9N/80$. The function of an individual digit takes the four values $-12,-4,4,12$ divided by $\sqrt{80}$ in successive runs of length four. Hence **every** function of y has zero Fourier coefficient when some label is 4, 8 or 12 modulo 16. In particular this applies even if the projector mixes different positions.

Take
$$
 F(y)=(y^\intercal D y/c-1)^{2j},\qquad
 \lambda=(1-9N/(80c))^{-2j}.
$$
The script verifies $80c>9N$. The nonnegative $\lambda F$ covers the hit indicator. On the independent uniform reference grid, y has independent coordinates consisting of two independent signs with coefficients $8/\sqrt{80},4/\sqrt{80}$. Their squared coefficients sum to one and their fourth powers sum to $17/25$. Apply the [independent-grid moment comparison](../eightrows/detector.md#an-even-moment-on-the-independent-grid) with
$$
 d=\lceil c-17c^2/(25N)\rceil,\quad
 H_0=1,\ H_1=0,\ H_t=2(t-1)(dH_{t-2}+H_{t-1}).
$$
Specifically the sign quadratic form has projection matrix of rank c before deletion of its diagonal. After deletion, its trace is zero, its norm at most one and the trace of its square at most d by Cauchy on the diagonal of D. Gaussian replacement one sign at a time increases each even moment. Comparing coefficients of the Gaussian logarithmic moment generating series with a centered chi-square of d degrees of freedom gives the recurrence bound. The reference means of F and $F^2$ are at most $H_{2j}/c^{2j}$ and $H_{4j}/c^{4j}$.

Every monomial of F depends on at most $4j$ sites. Let $\mathcal S_{b,L}$ sum the squared moduli of the conditional characteristic functions of l on the nonzero labels of weight at most $4j$ with all active taps outside $4\mathbb Z/16$. Only the selected masks are averaged here. The other responses shift the residues so they do not affect the moduli. The same sum works for all targets, characters and frozen masks at this b,L. The [spectrum calculation](spectrum.md) gives $\mathbb E_U\mathcal S_{b,L}\le 2S_L$ before any observation restrictions.

By Parseval and Cauchy the conditional hit probability is bounded by
$$
 A+B\,Y_{b,L},\quad
 A=\lambda H_{2j}/c^{2j},\quad
 B=\lambda\sqrt{2S_L H_{4j}/c^{4j}},\qquad
 Y_{b,L}=\sqrt{\mathcal S_{b,L}/(2S_L)} .
$$
Thus $\mathbb E_U Y_{b,L}\le1$. The conditional estimate holds for every projector just constructed. Under the original law the width, and consequently A and B, can depend on U. We use separate deterministic bounds on sums of the coefficients of each $Y_{b,L}$ in [the price calculation](price.md).

| L | h | j | $S_L$ |
|---:|---:|---:|---:|
| 5 | 28 | 6 | $2^{-15}$ |
| 7 | 20 | 5 | $2^{-14}$ |
| 8 | 16 | 4 | $2^{-27}$ |
| 9 | 12 | 3 | $2^{-34}$ |
| 10 | 8 | 2 | $2^{-32}$ |

For $k=1$ use length 5 through width 3000 and 7 above. For $k=2$ use the projected cap P and lengths 7, 8, 9, 10 with respective cutoffs 2500, 3500, 4000, 4856. [The table](window_rank.log) gives every s and c and rounds A and B upward for display. All later costs use the rational upper bounds from the code.
