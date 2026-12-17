# Pricing partial openings before the position point

## Experiment and notation

Take the [one-group direct schedule](../exterior/argument.md#experiment) and [corrected radices](../reference/model.py). Keep the root and ordinary opening point fixed independently of setup and prover coins. Setup follows the original repeated-address rule. Use fresh independent ideal oracle outputs at new labels, including uniform extension-field point coordinates. Write $J$ for reaching L3, and $H$ for exhausting all 4,096 independent coefficient attempts there. The probability below is joint with $J$. The argument does not condition the distribution of a point on the prover having passed a later check.

Put $q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=q^4$ and $R=\mathbb F_q[X]/(X^{128}+1)$. View $R$ as a vector space over $K$ via the basis elements $e_0=1$ and $e_k=X^{16k}+X^{-16k}$ for $1\le k\le3$ of the embedded field. Indeed $X^{16}$ has primitive sixteenth roots as its values in a splitting field. Frobenius acts by exponent $13\bmod16$, of order four modulo sign. Thus the sum of a root and its inverse has degree four, with minimal polynomial $z^4-4z^2+2$. The three nonconstant basis elements are the evaluations of $z,z^2-2,z^3-3z$.

The [tensor endpoint](../selectors/openings.md#point-law) supplies the same $\rho\in K^{10}$ to every block. These are positions 85 through 94 in the archived point tape, counting from zero. Fix the full L2 input $S_2$ before drawing these ten coordinates. The [trace opening](../selectors/points.hpp#L79) and [independent reconstruction](../selectors/reconstruct.py#L48) implement [Akita, equation (66)](../refs/akita.pdf#page=42). With the block index $b<30$ suppressed, let $s_h=S_{2,b,h}\in R$ for $0\le h<1024$ and write
$$
 E(\rho)=\sum_h w_h(\rho)s_h,\qquad
 w_h(\rho)=\prod_{\ell:h_\ell=1}\rho_\ell
            \prod_{\ell:h_\ell=0}(1-\rho_\ell).
$$
The weights sum to one. At Boolean vertex $h$ the value is exactly $s_h$. Conditional on the earlier coins and input, the ten coordinates are uniform and independent. If a stage can stop early, extend the unused draws by fresh coins. We only use an upper bound after dropping any subsequent stopping restrictions.

## Charges before the point

Use ordinary polynomial coefficient indices $i<128$. Apply the [balanced digit map and packing](../law/prefix.hpp#L10) to the coefficients of $E$. Write $d_j$ for digit number $j<8$, starting at the least significant digit. Put $w_i^*=1$ if $4\mid i$ and $2$ otherwise, with $\sum_i w_i^*=224$. This is the squared norm after packing since $(a+b)^2+(b-a)^2=2a^2+2b^2$. One actual digit cell has energy
$$
 A_{bj}=\sum_i w_i^* d_j(E_i)^2 .
$$
Build a matrix over $\mathbb F_q$ with 128 columns and rows given by the coefficients of $e_k(s_h-s_0)$ for $1\le h<1024$, $0\le k<4$. Partition its columns as follows.

* $C$ contains all zero columns. Every $K$-multiple of every difference vanishes at those coordinates, so $E_i=(s_0)_i$ for $i\in C$. See [fixedCoordinate](Openings.lean#L101).
* $P$ is any independent set of columns, selected from the input alone. It can be empty. The [implementation](basis.cpp) tries weight-two columns first and records rows of a nonsingular minor.
* $U$ contains all remaining columns. For them use $d_j^2\le64$ deterministically.

Set
$$
 c_{bj}=\left\lceil
 \sum_{i\in C}w_i^*d_j((s_0)_i)^2+
 64\sum_{i\in U}w_i^*+\frac{43}{2}\sum_{i\in P}w_i^*
 \right\rceil,\qquad
 D_{bj}=\sum_{i\in P}w_i^*\left(d_j(E_i)^2-\frac{43}{2}\right).
$$
Then $A_{bj}\le c_{bj}+D_{bj}$ and $|D_{bj}|\le224\cdot42.5=9520$. The center $43/2$ is the exact uniform mean of a balanced digit square. It need not equal the true conditional expectation. A constant block has $P=U=\varnothing$ and pays its exact energies. Interpreting every nonpivot as constant would be invalid, for example when two columns are identical and nonzero.

## The shared point

For every nonzero frequency on $\mathbb F_q^P$, let $L:R\to\mathbb F_q$ be its dot product with the indicated polynomial coefficients. The corresponding additive character is $\psi\circ L$, where $\psi(x)=\exp(2\pi i x/q)$. Because the selected columns are independent, some row satisfies $L(e_k(s_h-s_0))\ne0$.

Fix a nonzero $\mathbb F_q$-linear $\tau:K\to\mathbb F_q$. For each $h$ there is a unique $a_h\in K$ such that $L(x s_h)=\tau(a_h x)$ for all $x\in K$. Indeed $a\mapsto(x\mapsto\tau(ax))$ is linear and injective since any nonzero multiplier is invertible. The two spaces have equal dimension. See [fieldFunctional](Openings.lean#L44). The row just found implies $a_h\ne a_0$. Hence
$$
 L(E(\rho))=\tau(F(\rho)),\qquad F=\sum_h a_h w_h
$$
with nonconstant multilinear $F$. Along a Boolean path from $0$ to $h$ some edge has distinct endpoint values, as in [activeEdge](Openings.lean#L89). Split off that coordinate $x$. For the other nine coordinates $z$, write $F=p(z)x+b(z)$. The differing edge proves $p\ne0$ and multilinearity gives total degree at most nine.

When $p(z)\ne0$, averaging $\psi\circ\tau$ over $x$ gives zero by translation. Otherwise use the bound one. Schwartz–Zippel gives
$$
 \left|\mathbb E_\rho\psi(L(E(\rho)))\right|\le\epsilon=\frac9Q<2^{-124}.
$$
[endpointBias](Openings.lean#L78) proves the unnormalized bound $9Q^9$ for the sum over $Q^{10}$ inputs, given the displayed slope hypotheses. For $P=\varnothing$ there are no nonzero frequencies.

For any test $f$ on the projected coordinates, let $\|\widehat f\|_1$ be the sum of absolute Fourier coefficients using normalized averages. By expanding $f$, the constant cancels against the expectation for a uniform vector $Z$ on $\mathbb F_q^P$. Thus
$$
 |\mathbb E f(E_P)-\mathbb E f(Z)|\le\epsilon\|\widehat f\|_1.
$$
This uses the triangle inequality as in [spectrumCost](../mixed/DigitMix.lean#L17). Fourier mass is submultiplicative by convolution. The comparison applies separately to each fixed block without fixing any other block's opening. A full-rank projection into 128 base-field coordinates can still have support of size at most $q^{40}$, so treating it as a uniform vector for arbitrary events would give the wrong law.

## The digit spectrum

The [rational calculation](digit_bound.py) certifies
$\|\widehat g_j\|_1\le1200$ for each $g_j=d_j^2-43/2$ on $\mathbb F_q$. The following details specify the comparison between a digit period and the prime field.

Write $m=(2^{32}-1)/15$. All eight-digit balanced strings represent the interval $[-8m,7m]$. The actual canonical representatives occupy $[7m-q+1,7m]=[-8m+99,7m]$, one representative of each residue. The digit equals $\lfloor (z+8m)/16^j\rfloor\bmod16$ minus eight. Translation or a cyclic reindexing of the input changes Fourier phases only. It is enough to restrict a shifted periodic sequence to $q$ consecutive integers.

For a period $p=16h$, $h=16^j$, first study the length-16 sequence $(a-8)^2-43/2$. Its cyclic second difference is $2-32\,1_{a=0}$. Consequently the normalized coefficient at $r\ne0$ has magnitude $1/(2\sin^2(\pi r/16))$. Repeating each entry $h$ times multiplies the corresponding coefficient at $k$ by the normalized length-$h$ geometric sum. The result is zero for $16\mid k$, including frequency zero, and otherwise has magnitude
$$
 \frac1{2h|\sin(\pi k/16)|\sin(\pi k/p)},\qquad 0<k<p.
$$

Next restrict a pure $p$-character at frequency $k$ to the $q$-grid. Its normalized Fourier coefficient at a grid point $u/q$ has magnitude at most one. Away from the nearest grid point it is
$$
 \frac{|\sin(\pi qk/p)|}{q|\sin(\pi(k/p-u/q))|}.
$$
At each offset $r=1,\ldots,(q-1)/2$ on either side of the nearest point, the circular distance is at least $(r-1/2)/q$. For $0<x\le1/2$ we have
$$
 \csc(\pi x)\le(1/x+2)/3 .
$$
For $x\ge1/4$ use $\sin(\pi x)\ge2x$. For smaller $x$ use $\sin(\pi x)\ge\sin(3x)\ge3x-(3x)^3/6$ and $1.5x(1+2x)\le2$. Thus the sum of reciprocal denominators off the nearest point is at most
$$
 \frac23\left(1+\sum_{r=1}^{(q-1)/2}\frac1{r-1/2}\right)
 \le\frac23(3+\log q)<17,
$$
using the integral bound after the first term and $\log 2<0.7$. Since $p\mid2^{32}$ the numerator is $|\sin(99\pi k/p)|$. The restricted character therefore has mass at most $1+17|\sin(99\pi k/p)|$.

Combine that bound with the periodic magnitudes by the triangle inequality. Pair frequencies $k,p-k$. For $h=1$ the unpaired term at $k=8$ costs at most $9$. For larger $h$ the unpaired term vanishes. The [enumeration](digit_bound.py#L17) groups positive frequencies below $p/2$ by residue modulo 16 inside consecutive batches. Within a group from $k_0$ to $k_1$ use the denominator lower bounds
$$
 \sin(\pi x)\ge\max(2x,3x-(3x)^3/6)
$$
at the folded residue divided by 16 and at $k_0/p$, using monotonicity of sine on the half period. Bound the numerator by the smaller of one and
$$
 \tfrac{16}{5}\left(\operatorname{dist}(99 k_0/p,\mathbb Z)+99(k_1-k_0)/p\right)
$$
by Lipschitz continuity and $\pi<16/5$. Each positive group contribution is rounded up at scale $2^{56}$. There are $15h$ nonzero frequencies including both halves. The [largest bound](spectrum.tsv) rounded upward to three decimals is 1,136.816.

## One event for all 240 cells

Set $S_b=\sum_{j<8}D_{bj}^2$, $T=\sum_{b<30}S_b$, $a=1600000$ and $u=21000^2/30-a=13100000$. For $h(s)=(s-a)_+^6$, convexity gives
$$
 1_{\{T>21000^2\}}u^6 \le \frac1{30}\sum_b h(S_b).
$$
See [rowBudget](Openings.lean#L178). This is where the proof permits completely dependent blocks.

For one block, introduce independent auxiliary uniform eight-digit strings for all $i\notin P$ in the centered sums only. Add their centered contributions with the original weights to obtain $D'_j$. They have zero conditional mean, so $\mathbb E_{\rm aux} D'_j=D_{bj}$. Jensen for the square and then the increasing convex $h$ gives
$$
 h(S_b)\le\mathbb E_{\rm aux}\left(\sum_j(D'_j)^2-a\right)^6
$$
as in [fillMissing](Openings.lean#L124). This fills out the reference moment without making any assertion about the missing coordinates of $E$. The actual nonprojected coordinates have already been priced by $c_{bj}$.

For each fixed auxiliary string the polynomial test on the right has Fourier mass at most
$$
 M=\left[8\left((224\cdot1200)^2+200000\right)\right]^6 .
$$
The omitted-coordinate contributions are constants of magnitude at most 42.5 per unit weight. The triangle inequality gives the factor $224\cdot1200$ for each centered sum, followed by submultiplicativity. Apply the character comparison before averaging over the auxiliary strings. It costs at most $\epsilon M$.

Under the uniform projected field comparison the digit map is injective. For the nonnegative test we may dominate the resulting law by the independent full-string law with density factor $(2^{32}/q)^{|P|}\le(2^{32}/q)^{128}$. Averaging over the auxiliary strings now yields 128 independent strings of eight independent digits each. This independence is used only for the reference moment.

For an independent digit $d$ uniform on $-8,\ldots,7$, let $X=d^2-43/2$ and let $Y$ sum 32 copies of $X$ and 96 copies of $2X$, all independent. The [calculation](opening.py#L36) uses
$$
 \mathbb E(A+B)^k=\sum_{\ell=0}^k\binom k\ell\mathbb E A^\ell\mathbb E B^{k-\ell}
$$
for independent summands, through order 12. It gives $\mathbb E Y^2=157352$. Keeping the even moments and convolving eight copies of $Y^2$ gives
$$
 N=\mathbb E\left(\sum_{j=0}^7Y_j^2-a\right)^6
 =1918610343171000339482182481293036448.
$$
The [independent count](verify.py) also checks every even moment against the exact [packed-cell distribution](../reference/prices.py#L35). Thus for every fixed pre-point input
$$
 \Pr[T>21000^2]\le\frac{(2^{32}/q)^{128}N+\epsilon M}{u^6}<2^{-21}.
$$
The two terms are below $3.797\cdot10^{-7}$ and $1.953\cdot10^{-10}$. [Exact comparisons](opening.py#L47) use fractions throughout. Since the bound is uniform before the fresh coordinates, the same cost bounds the joint event with $J$ under the actual early selection and ideal setup law. No division by the probability of reaching L3 is made.

## Return to the L3 test

Use the [general 90-image plan](../columns/argument.md#what-remains-in-a-column) and its column totals $B_j$. It retains the 240 actual partial-opening energies. Their slots $3072+8b+d$ occupy distinct columns $j=8b+d<240$. Replace each $A_{bd}$ by $c_{bd}$ to get $B'_j$. No other cells change. The earlier test already prices eligible low cells, 90 T2 polynomials and binary cells. It keeps the actual middle and high digits, every uncovered low cell and the remaining 210 T2 images. These can share randomness with the partials.

Let $b_j$ be 49,000 for $j<80$ and 44,500 elsewhere. Put $y_j=(B'_j-b_j)_+$, $I=\sum_{j<240}y_j^2$, $O=\sum_{j\ge240}y_j^2$ and $V=5I+2O$. The earlier variable is $W_{90}=\sum_j(B_j-b_j)_+^2$. On an affected column the positive excess is at most $y_j+|D_{bd}|$. Completing the square gives
$$
 W_{90}\le \tfrac52 I+O+\tfrac53 T
 =\tfrac12 V+\tfrac53 T .
$$
Hence if $V\le980000000$ and $T\le21000^2$, then $W_{90}\le35000^2$. Each affected original excess is at most $14000+9520=23520$ and every unaffected excess is at most $\sqrt{490000000}<23520$. These are the [split calculation](Openings.lean#L161) and [range check](Openings.lean#L170). Alternatively, if the **original** $W_{90}\le10^9$ then each integer excess is already at most 31,622.

The [earlier step certificates](../columns/budget.py#L50) only require the individual range through $b_j+13344+31622$ for the actual column energy, off their low and image cutoff exceptions. Both alternatives meet that range, even though the new aggregate bound $35000^2$ exceeds the earlier limit. In the earlier [joint estimate](../columns/argument.md#joint-probability-and-stopping) let $u_0$ denote the uniform one-proposal mass bound for low and image exceptions. Under at most $2^{23}$ independent setup words, each within total variation $q/2^{64}$ of uniform, the setup and first-passing transfer charges $1.009(64u_0^9)^{1/10}$. Repeated addresses use the same draw.

With $S_0=512\cdot10^9$ and the earlier general proposal bound $r_0$ computed before rounding, use
$$
 r=r_0+150(35000^2-10^9)/S_0\le0.973714 .
$$
Either test succeeds under this bound outside the same prior exceptions and the one new opening exception. Conditional on the history there are 4,096 independent L3 attempts. A union bound gives the stronger joint statement
$$
 \Pr[J\land H]\le
 \Pr[J\land W_{90}>10^9\land V>980000000]
 +1.009(64u_0^9)^{1/10}+\frac{(2^{32}/q)^{128}N+\epsilon M}{u^6}+r^{4096}.
$$
The last three terms together are below $2^{-20}$ by [raising the positive remaining allowance to the tenth power](opening.py#L57). Dropping the $W_{90}$ restriction yields the bound in the [summary](README.md) with **no realized partial-opening energy in the residual test**. We have not bounded the probability on the right for arbitrary roots.

## Sources and reproduction

The [Graphify record](graph.json) contains eight searches, a catalog search, snapshot, claim identifiers, PDF hashes and page links. Three comparisons informed this calculation.

* [Modular Sumcheck Proofs with Applications to Machine Learning and Image Processing, Proposition 4.1](http://192.168.1.112:8765/v1/papers/2023/1342/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6) uses a multilinear fingerprint of fixed data at a random point. Here the nonzero polynomial is the slope of a scalar character test. Its degree bound of nine comes from the other nine variables.
* [Fast Bounded-Independence Functions and Their Duals, p. 6](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6) discusses the finite-field XOR lemma and scalar projections. A full distribution comparison would lose too much here. We charge the Fourier mass of one specified sixth-moment test.
* [Locally Computable High Independence Hashing, Lemma 2.11](http://192.168.1.112:8765/v1/papers/2026/622/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=9) records a limited-independence tail inequality. The actual openings do not come with the required independence hypothesis. The moment calculation works via a comparison for a specific test and keeps all block dependence.

Run the [replay](replay.sh) from the local checkout. It recomputes both tables and checks the [fourteen axiom lists](axioms.log) separately from the main ArkLib targets. It regenerates eleven corrected histories, checks physical witness hashes, and uses [Python](histories.py) to verify each minor by independent modular elimination and every purported constant by testing all the basis directions. The recorded noise column is four times $T$ to avoid half-integer digit charges. The [test suite](verify.py) includes a two-variable example $(x,xy)$ with dependent coordinates and small character bias, a direct numerical transform for the two smallest digit periods, and exact field, interval and moment checks. The numerical transform is a diagnostic. The spectral certificate uses outward-rounded rational bounds.

The Lean lemmas assume the relevant linear, polynomial, mean and cost hypotheses. The map from protocol inputs to those hypotheses, the Fourier estimates, moment computation, probability transfers and their composition are still outside the kernel. The argument covers L3 coefficient exhaustion only. It does not prove success of every earlier or later reduction, instantiate a deterministic oracle, or establish recursive completeness.
