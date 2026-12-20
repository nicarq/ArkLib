# Repeated rows with a short column period

Let $q=2^{32}-99$, and let the setup use the ring $F_q[X]/(X^{2048}+1)$ with the [two degree-1,024 factors](../retained/argument.md#scope). Fix the same admissible nonzero row at every root row index and allow any fixed ordinary query. Use raw earlier proposals until applying the selection comparison. All indices start at zero.

## The root test

The entry at column $k$ is $P_{k\bmod p}$, a fixed polynomial with its original integer coefficients, for some $p\le40$ with odd part $u\le9$. Write
$$
 P_j(X)=\sum_{h=0}^{31} X^h P_{j,h}(X^{32}),\qquad \deg P_{j,h}<64.
$$
For each $0\le a<u$ and $0\le h<16$, keep the pair $(a,h)$ if $P_{j,h+16}=0$ for all $0\le j<p$ congruent to $a$ modulo $u$. Take the list
$$
 L_{a,h}=\sum_{0\le j<p,\ j\equiv a\bmod u} P_{j,h}
$$
over these pairs. Reduce this list separately modulo 19 and each of
$$
 Y^{32}+6Y^{16}-1,\qquad Y^{32}-6Y^{16}-1 .
$$
The **rank** is the smaller of the two dimensions of the linear spans of these residue lists over $\mathbb F_{19}$. The two polynomials multiply to $Y^{64}+1$ and are irreducible since 19 has order 32 modulo 128. The count concerns 32-coordinate vectors, not rank over the extension field. [witnesses.py](witnesses.py) implements this test and checks positive and negative examples at every allowed period.

## The common mask sum

Write $R(Y)$ for the sum of the 1,024 independent stride-32 masks in the dimension-64 negacyclic ring. Before digit expansion the L0 response at column $j$ is $P_j R(X^{32})$, with the period convention above. The absolute coefficient bound $1024\cdot51\cdot64<q/2$ permits integer operations. On an L0 pass write the six actual [radix-eight slots](../reference/README.md#correction-to-the-root-response) as $z_{j,d}$, so $P_j R(X^{32})=\sum_{d=0}^5 8^d z_{j,d}$ in the integer ring.

Given all supports and magnitudes, the 64 coefficients of R use disjoint independent signs. The [L0 stream](../refs/stream.rs) has 41 sign bits and 87 rank bits, with the 31 positions of magnitude one varying first. Every position belongs to the unit part with probability at least
$$
 \left\lfloor2^{87}/\binom{64}{31}\right\rfloor\binom{63}{30}/2^{87}>12/25.
$$
The sum of the lower binomial tails through 319 over 64 coordinates is less than $2^{-84}$. Outside this support event each coordinate has at least 320 unit signs. Fourier inversion for a sum of independent signs then gives the following atom bounds, uniform in all supports and magnitudes outside that event.
$$
 \alpha=\frac{54}{1000}>
 \frac{1+2\sum_{k=1}^{9}\cos(\pi k/19)^{320}}{19},\qquad
 \alpha_3=\frac{1+2\cdot2^{-320}}{3}.
$$
For 19, permutation and reflection of the nonzero frequencies give the displayed set of absolute cosines. Each other sign contributes at most one. The script uses $3.141<\pi$ and the quartic Taylor upper bound. For either prime, any fixed linear system of rank d in R therefore has probability at most the d-th power of the corresponding atom bound. Fix the nonpivot coefficients first.

One nonzero reduced lane in the root test suffices to make the event
$$
                    L_{a,h}R=0\bmod19\quad\text{for all kept pairs}
$$
cost at most $\alpha^{32}$. Indeed multiplication by a surviving lane has rank at least 32 on the degree-64 ring. This estimate is used on the raw draw with unnecessary stops dropped.

## Two early rows and ten late rows

The early 60 rows of the first folded table read consecutive groups of 256 entries of the repeating string of $6p$ digit slots. The trailing partial period causes no change to these rows. Put $g=\gcd(256,6p)$ and $m=6p/g=3u$. Here $m\le27$, and shifting by 1,024 or 256 generates exactly the translations by multiples of g. A string invariant under translation by g would have constant digit slots in each residue modulo g. For fixed $a$ the sets
$$
        \{6j+d\bmod g:0\le j<p,\ j\equiv a\bmod u\}
$$
have no repetitions and are identical at $d=0,2,4$ and also at $d=1,3,5$. Indeed $g=2p/u$ and the step $6u$ generates the even subgroup. Recombining would give $L_{a,h}R=0\bmod19$ because $1+8^2+8^4=3\cdot19\cdot73$. Hence the string is nonconstant and does not have period g outside the preceding loss.

Any two early rows four rows apart are independent in each large factor. To prove this, each row sees a full period since $6p\le240$. A zero copy in one factor would be zero over the integers by shortness. A dependence would make translation by 1,024 act on the entire projected string by some $\lambda$ with $\lambda^m=1$. For the allowed periods $\gcd(q^{1024}-1,m)$ is 1, 3, 5 or 15, as checked exactly in [witnesses.py](witnesses.py). All these roots lie in the degree-four subfield because $q^4\equiv1\bmod15$.

Here is a short lift that rules out a nontrivial odd multiplier even for dense polynomial slots. Put $T=X^{256}$. In each large factor $T^4=\pm\sqrt{-1}$ and T generates the degree-four subfield since q has order four modulo 16. The powers $1,X,\ldots,X^{255}$ form a basis over this subfield. Every slot has 256 corresponding coordinates $A(T)$ of degree at most seven with integer coefficients bounded by four. Follow one nonzero coordinate around its length-m orbit under translation by 1,024. Write its values as $A_i$. They satisfy
$$
                   A_i^2=A_{i-1}A_{i+1}
$$
in the projected field, with cyclic indices. Reduce the difference in the integer ring with $T^8=-1$. Its coefficients have magnitude at most $2\cdot8\cdot4^2=256$. Vanishing in the projected field forces each pair $a,b$ at distance four to satisfy $a^2+b^2=0\bmod q$, hence both vanish as integers. In the fraction field of $\mathbb Z[T]/(T^8+1)$ the sequence is therefore geometric with ratio an odd m-th root of unity. The only such root is one. Indeed the polynomial is irreducible by Eisenstein after translation. Cancel common factors $1+T$ from numerator and denominator of the ratio. This terminates by the absolute norm two of $1+T$. The equation for their m-th powers shows both remaining factors are nonzero modulo $1+T$. A nontrivial root would give the vanishing geometric sum of m terms, each one modulo that prime, impossible in $\mathbb F_2$. The ratio projects to one, forcing $\lambda=1$. The resulting period g is already excluded. This proves the two-row claim.

All root images equal a single uniform $X_0$. A nonzero polynomial in the repeating row also occurs beyond address 255. Its short unit repairs arbitrary changes of the first 256 setup entries while preserving $X_0$. After fixing $X_0$ and the independent earlier coins these entries are still uniform.

Rows 68–108 read a string of period eleven from the digits of $X_0$. Ten rows distinct modulo eleven have ten independent products jointly with any of the early pairs above, outside one small raw exception. A length-256 vector of periods $6p$ and 11 must be constant, since $6p+11\le256$ and the periods are coprime. It suffices to prove independence of the ten late templates together with the constant vector. Use eleven consecutive columns and perturb the first 256 words of $X_0$ as in [the repeated-template determinant](../rotloss/rows.md#a-joint-projection-allowing-repeated-rows). On each product of at most $(\lceil q/8\rceil+2)^{256}$ pieces only the lowest digit slot varies. Its varying polynomial has degree below 256 and its projection distinguishes all choices on a piece. The ten placements of slot zero occupy distinct columns. The determinant with the constant vector has degree ten in the perturbation and leading coefficient $\pm1$ from the omitted residue. There are only eleven choices of the omitted residue, and two fields. The larger allowance
$$
            2\cdot512\cdot10\left((\lceil q/8\rceil+2)/q\right)^{256}<2^{-700}
$$
covers them all. This counting occurs before fixing $X_0$. Every shorter list of distinct residues extends to a ten-row list. Each resulting joint product comparison is on its own raw fiber.

## Three templates when the period is one

Suppose also that some coefficient of $P_0$ survives modulo three. Multiplication by that lane has rank at least 32 modulo three because 3 has order 32 modulo 128. Thus all coefficients of $P_0R$ being divisible by three costs at most $\alpha_3^{32}<2^{-50}$.

The three early templates have rank three outside that event. Diagonalizing the three-cycle, a rank failure would give a common root of the two triples of slots, indexed by parity. At one, both sums vanish over the integers by shortness, forcing divisibility by three after recombination. At a nontrivial cube root, use that the root belongs to $\mathbb F_q$. In each of the 1,024 coordinates over $\mathbb F_q$, represent each of the three entries as a Gaussian integer $a,b,c$ with parts bounded by four, using $X^{1024}=\pm\sqrt{-1}$. The projected equation implies
$$
                  (a-c)^2-(a-c)(b-c)+(b-c)^2=0 .
$$
The real and imaginary parts are bounded by $3\cdot2\cdot8^2$, so vanishing in the field again implies integer vanishing by the sum of squares test. The equation has no nonzero pair of differences in $\mathbb Z[\mathrm i]$, by reducing modulo $1+\mathrm i$ after common cancellation. Hence the triples are constant. Recombination again forces divisibility by three. The joint projection with ten late products follows by the period-intersection argument already given.

## Openings, old cells and total loss

The earlier low and middle cell estimates and the block-14 opening witness are those of [carriedcost/repeated.md](../carriedcost/repeated.md). All root rows are active, so use the [original opening estimates](../fullcost/inputs.md#opening-moments) in blocks 0–11. Blocks 15 through 29 each see a live half from an early row or a pure late row. In particular block 15 sees the early rows, block 23 sees row 68 and block 29 sees row 108. Use the ordinary affine-half comparison. For blocks 12 and 13 use [the separate opening calculation](opening.md).

The support loss, $\alpha^{32}$, $\alpha_3^{32}$ when needed, and the late determinant loss fit in $2^{-39}$ after the $251/250$ transfer. The calculation additionally includes the pre-existing $427\cdot10^{-12}$ loss from [carriedcost](../carriedcost/README.md), and $5\cdot10^{-12}$ of extra image loss. If the actual comparisons need more, add that excess at cost one for exhaustion and $5\gamma S/g_D$ for expected response, where $g_D$ is the original denominator gap in [the response definition](../residualrank/response.md).
