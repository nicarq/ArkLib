# L3 low digits and the next matrix images

## Result

This argument bounds a joint event in the [Akita completeness framework](https://eprint.iacr.org/2026/1983#page=73) for the 30-variable fp32 dense schedule. It keeps the original protocol. The strongest conclusion is conditional. The proof does not show that all reached histories meet the hypotheses.

Let $U$ be the packed low-plane energy of the selected L3 response, $H$ its packed high-plane energy, $P$ the partial-opening digit energy, $C$ the binary and alignment energy, and $T$ the packed T3 image energy. The L4 input energy is exactly $U+H+P+C+T$. Work in the ideal model of the [previous analysis](../extension/notes.md). Each event below includes reaching L3 and selecting a response. The last two columns assume zero extra density cost, and no missing T3 coordinates for the joint rows.

| Event within the stated exposure class | Extra challenge condition | Uniform setup upper probability | Independent ideal setup upper probability |
|---|---|---:|---:|
| $U>17000000$ | None | $2^{-211}$ | $2^{-184}$ |
| $U>10800000$ | Four-coordinate test | $2^{-226}$ | $2^{-197}$ |
| $U+T>22000000$ | Four-coordinate test and T3 image condition | $2^{-206}$ | $2^{-180}$ |
| $U+T>22200000$ | Same | $2^{-266}$ | $2^{-232}$ |

The figures already charge all 4,096 possible choices at L3. They are **joint masses**, not conditional probabilities after dividing by the chance of reaching the class. [Rational checks](tail.py) and [results](tail.json) use outward rounding. The universal scalar statement below requires no challenge test, but it still uses fresh digit randomness.

Consequently the joint mass of reaching L4 in the third class with $H+P+C\le2200000$ and exhausting its 4,096 nonces is below $2^{-170}$. This follows by splitting on the exceptional event, then using one-candidate admission above 0.029 at L4 for every fixed prefix of energy at most 24,200,000, as established in the [previous analysis](../extension/notes.md). A loss of up to five bits in the first density comparison still leaves 201 uniform bits and 175 ideal bits. With the fourth row one can pay 65 bits, provided $H+P+C\le2000000$. If $h$ T3 coordinates must be dropped, include an additional $3072h$ in these residual budgets.

## Precisely what must be fresh

The L2 output has 3,072 response polynomials followed by 240 partial-opening polynomials and 2,400 T2 digit polynomials. The remaining 192 cover compression and alignment. The T2 interval $[3312,5712)$ thus contains all of rows 7, 8, 9 and 10 of the L3 input of width 512, numbering from zero. In [the scheduled digit order](../refs/akita.pdf#page=35) these four complete rows take the eight base-16 planes of 256 complete image polynomials, or 32,768 field scalars.

Under uniform setup, require that the subdistribution of the earlier histories being charged, projected to those scalars $x$ and the rest of the L3 input data $w$, satisfy
$$
\Pr[\text{earlier class},x,w]\le 2^\kappa q^{-32768}\nu(w),\qquad q=2^{32}-99
$$
for a fixed probability law $\nu$ and a uniform upper bound $\kappa$. The reference law must leave the four rows free after fixing the other contributions to the response. This is an assumption on a subdistribution before observing success at L3. The prefix can include previous first successes. One may condition on independent tapes, prove the bound with a common $\kappa$, and integrate. The L3 potential trials use fresh independent randomness.

Here is a sufficient route to the comparison. At a leaf of an earlier adaptive linear observation tree, append all needed non-designated outputs, then the designated T2 outputs. Full incremental rank 32,768 makes their conditional distribution uniform. The [outer matrix B and compression chain](../refs/akita.pdf#page=36) can still depend on these outputs. After fixing $x$, their inputs are known when the corresponding linear map is applied. If every additional field-valued observation needed for the remaining input has full incremental rank, its conditional answer is uniform even with $x$ fixed. Replacing these observations by independent uniform reference answers then generates $w$ independently of $x$, provided the assembly of $w$ uses only the prior data and these answers. Include every branch and observation needed for this claim. If an observation loses $d$ dimensions, it costs at most $q^d$ in the likelihood ratio against independent uniform answers. Deterministic observations that do not use $x$ require no charge. The total charge must be bounded along all counted leaves. This sufficient construction does not prove the required ranks on the full protocol.

In particular, simply conditioning on the realized binary suffix would be unjustified. The toy test in [test_selection.py](test_selection.py) exposes $(u+xv,u+v)$ over $\mathbb F_5$. For $x\ne1$ it is uniform. At $x=1$ it loses a dimension, and after seeing equal outputs the law of $x$ changes.

Each field scalar maps injectively to a string of eight balanced base-16 digits. Comparison with independent uniform logical digits therefore costs at most $(2^{32}/q)^{32768}$, once for all the scalars. This uses only the injection and the previous density bound. In this reference experiment the four rows furnish independent groups of 512 logical digits at each of 512 ring positions. All other contributions are fixed offsets after $w$ and the candidate tuple are fixed. Possible reference strings outside the canonical field image are allowed in the upper bound. No field wrap occurs, since $12\cdot31\cdot16<q/2$.

## Mixing modulo 32

At one position write $z=Lx'+a\bmod32$, where $x'$ denotes its 512 logical digits, and $L$ concatenates four matrices $C_i\psi$. Here $\psi$ is the trace packing and $C_i$ is signed negacyclic multiplication by the corresponding length-128 weight-31 polynomial. All four challenges may be the same. Different positions reuse the challenges. Independence in the reference experiment comes from the input digits after fixing the challenges.

For one uniform digit $d$ in $[-8,7]$ the characteristic function at nonzero even frequency modulo 32 is zero. At odd frequency its magnitude is at most
$$
\rho=\frac{319}{500}>\frac{1}{16\sin(\pi/32)}.
$$
The rational comparison follows from $\pi>3.141$ and $\sin x\ge x-x^3/6$ on the relevant interval.

**Every fixed challenge tuple.** One scalar row of each $C_i$ has 31 unit signs. In multiplying by $\psi$, if both physical endpoints of a paired transform occur, one logical coefficient is $\pm2$ and kills the odd character exactly. Otherwise there are at least 31 unit logical coefficients. For an even nonzero character there is always at least one unit coefficient, since 31 is odd and two-endpoint collisions use up two entries. Hence each low scalar is within relative error $16\rho^{124}<2^{-76}$ of $1/32$ in the reference experiment by Fourier inversion. This does not give independence of scalars, and it precedes the acceptance test.

For $b(y)=\operatorname{bal}_{32}(y)^2$ and physical energy weights $w_j=1,2,2,2$ repeated 32 times, $\sum w_j=224$. Jensen bounds the one-position exponential moment by
$$
(1+16\rho^{124})\,32^{-1}\sum_{v=-16}^{15}\exp(224\theta v^2).
$$
Use independence only across the 512 positions with $\theta=42/10^6$ for the first row of the table.

**Four-coordinate test.** Compute
$$
d_*=\min_{1\le |D|\le4}
\operatorname{wt}_{\mathbb F_2}(L^\top 1_D).
$$
Suppose $d_*\ge28$. For any nonzero frequency vector $k$ on at most four coordinates, if some coefficient is odd, the product of digit characters has magnitude at most $\rho^{28}$ by taking $D$ to be the odd indices. Otherwise divide its integer representatives by the largest common power of two $2^v$ with $1\le v\le4$. The test gives at least one odd output after division. Restoring $2^v$ gives a nonzero even frequency modulo 32 and hence an exactly zero factor. This proof avoids any assumption that the packing matrix is invertible modulo 2.

[distance.rs](distance.rs) and an independent calculation from signed convolutions in [the tests](test_selection.py) agree on the weight histograms of all 11,017,632 subsets for each example in [the record](distances.json). The minima for four prescribed supports, two supports each repeated twice, and one repeated support are 52, 40 and 40. Repeating the initial 31 positions gives zero. All four tuples lie in the actual truncated support range. These examples establish neither the probability of passing the test nor the probability of high energy on a failing tuple. The test is an analytical partition, never an extra filter.

## Four moments suffice for the stated numerical tail

Write $f(y)=b(y)-85.5$. Fourier coefficients under normalized counting measure are zero at frequency 0 and $(-1)^k/(2\sin^2(\pi k/32))$ elsewhere, by the cyclic second difference $2-64\mathbf1_{y=16}$. At $y=16$ the terms align. Consequently the sum of their absolute values and the supremum of $|f|$ both equal 170.5.

Set $X=\sum_j w_j f(z_j)$, so $|X|\le M=224\cdot170.5=38192$. Each summand depends on **one** output coordinate. For $m=1,2,3,4$, the Fourier support of $X^m$ is thus limited to vectors with at most $m$ nonzero coordinates, even though each coordinate depends on many inputs. The sum of absolute coefficients is at most $M^m$ by submultiplicativity. The constant Fourier coefficient is exactly the moment for independent uniform output coordinates. The difference from that reference moment is bounded in absolute value by $\rho^{28} M^m$.

With $a_j$ the $j$-th centered moment of the 32 uniform squared residues, the reference moments of orders 1 through 4 are
$$
0,\quad416a_2,\quad800a_3,\quad1568(a_4-3a_2^2)+3(416a_2)^2.
$$
Let $m_j$ denote the resulting upper bounds including the errors, and $m_0=1$. For $\theta>0$,
$$
G(\theta)=\sum_{j=0}^3\frac{m_j\theta^j}{j!}
+\frac{m_4}{M^4}\left(\exp(\theta M)-\sum_{j=0}^3\frac{(\theta M)^j}{j!}\right)
\ge\mathbb E e^{\theta X}.
$$
This follows termwise from $|X|^j\le X^4M^{j-4}$ for $j\ge4$. The product bound for $U$ is $e^{9805824\theta}G(\theta)^{512}$. For the low-only row use $\theta=215/10^6$.

## Joint calculation with T3 and first selection

At a later observation leaf fixing $S_3$ and all data needed for $U$, require that the stacked T3 map have rank increment $12288-h$. Use the [projection argument](../extension/notes.md) to complete the independent coordinates with uniform ones and pay $3072h$ for the missing low digits. The upper T3 planes are charged in full. Conditional on that leaf,
$$
\mathbb E e^{\theta(T-3072h)}
\le e^{86016\theta}
\left[(2^{32}/q)^4 B_1^6 B_2^{18}\right]^{3072},
\qquad B_j=\tfrac1{32}\sum_{v=-16}^{15}e^{\theta j v^2}.
$$
The inequality is used on the designated rank class only. The earlier class and the next rank test must be measurable on these leaves, or bounded by dropping their indicators. Multiply by $e^{\theta U}$, integrate the conditional bound, and drop the rank indicator from the nonnegative remaining term. Only then apply the earlier density comparison. No independence of $U$ from the rank condition is needed. In particular, this does not claim independent input positions after conditioning on a rank test or successful nonce.

For each potential L3 candidate pre-sample a fresh tuple, discard the event that earlier candidates failed, and drop its own acceptance predicate after extending the integer low digits to all outcomes. The test on $d_*$ concerns only the candidate tuple. Each fixed passing tuple has the same upper bound for any offsets under the reference law. Sum over at most 4,096 candidates. Thus for a threshold $u$ on $U+T-3072h$ within the indicated class, the upper bound under uniform setup is
$$
4096\cdot 2^\kappa(2^{32}/q)^{32768}
\,G(\theta)^{512}
\left[(2^{32}/q)^4 B_1^6 B_2^{18}\right]^{3072}
\,e^{-\theta(u-9805824-86016)} .
$$
For the low-only event omit the T factor and its 86,016 shift. For the joint rows use $\theta=205/10^6$ and $215/10^6$ respectively. [tail.py](tail.py) groups the powers into 512 factors. Positive Taylor sums give lower exponential bounds. Upper bounds use a geometric tail after 80 terms and round upward on a $2^{-72}$ grid. The earlier eighth-moment transfer for independent ideal setup words changes $b$ uniform bits to at least $\lfloor(7b-2)/8\rfloor$ ideal bits. This is an unconditional change of measure for the complete exceptional event.

## Remaining proof obligations

The analytical test costs no proof bytes. The probability mass outside its scope has yet to be bounded. In particular we need to account for setup information in earlier matrix products, digit compression and the source itself, then for challenge tuples failing the binary test and the residual $H+P+C+3072h$. The formal result for the full schedule also needs L5 and terminal bounds. The earlier sparse and repeated-row histories are useful tests of selection, but do not demonstrate the fresh-block hypothesis here.
