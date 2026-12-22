# Four shifts of a balanced word

Let $q=2^{32}-99$. Draw $t,h_1,\ldots,h_4$ independently and uniformly in $\mathbb F_q$. For each of the sixteen vertices $t+\sum_{j\in S}h_j$, take its centered integer representative, then its first ten balanced base-eight digits in $[-4,3]$ in order from low to high. Let Z be their alternating sum, with even subsets positive, viewed in $\mathbb F_q^{10}$. The remaining eleventh signed sum is determined by recomposition to zero over the field.

**Claim.** For any r independent linear equations on Z, with arbitrary right hand sides and $1\le r\le10$, the probability that all hold is at most $2^{-335r/1000}$.

## Local shifts

For any field character on these ten coordinates, write f for the unit complex phase of the digit vector of one vertex. Its expectation on Z is a fourth-difference mean of f. For each direction, fix the three other increments and let g be the corresponding third difference. The uniform base and last increment give $|\mathbb E g|^2$, so the character expectation is real and nonnegative. Fourier inversion on the r coordinates thus bounds the specified probability by the probability of zero. This applies after any row reduction. If r is zero take the upper bound one.

We may upper bound the zero probability by replacing each uniform increment with a difference $u-u'$ of two independent copies from any common law on the field. Indeed for one direction with the others fixed,
$$
 |\mathbb E g|^2\le\mathbb E_t|\mathbb E_u g(t+u)|^2
 =\mathbb E_{t,u,u'}g(t+u-u')\overline{g(t)} .
$$
Use this successively in the four directions and sum all frequency inequalities with the positive inversion weights for zero. [FourthAverage.localize](../pool/modules/FourthAverage.lean) proves the single-direction comparison for finite averages. The four replacement pairs are mutually independent and independent of t.

## One digit with arbitrary offsets

Write $D(x)=((x+4)\bmod8)-4$. Let $a_0,\ldots,a_4$ be independent and uniform modulo eight and fix arbitrary offsets $c_S$ on the sixteen vertices. Put
$$
 L=\sum_{S\subseteq[4]}(-1)^{|S|}D(a_0+\sum_{j\in S}a_j+c_S).
$$
For every prescribed value modulo q,
$$
 \Pr[L=z]\le 19192/32768 .                                      \tag{1}
$$

At frequency v put $f_S(x)=\exp(2\pi\mathrm i v D(x+c_S)/q)$. For a family of sixteen functions on the cyclic group of order eight write $\Lambda$ for their cube average with conjugations on odd subsets. Split along one direction, holding the other increments fixed. The two bases are now independent uniform. Thus the average is an inner product of the two face averages, each with its own base. Cauchy–Schwarz bounds its squared modulus by the product of the two cube averages in which each face in turn was duplicated into the opposite face. These averages are real and nonnegative since the bases were independent. Repeat on the remaining three directions. This bounds $|\Lambda|$ by the geometric mean of the sixteen cube averages with a single function at every vertex. For the functions here all sixteen agree by translation of the uniform base. They equal the characteristic function with offsets zero.

Apply Fourier inversion on $\mathbb F_q$ and use the triangle inequality. The average of these upper bounds over v is the zero atom with no offsets. [local_words.py](local_words.py) counts 19,192 such cases among $8^5$ choices. The signed sum has absolute value at most 56, so integer zero and field zero coincide. This use of a digit group of order eight requires no character of that group with order q.

## Two or more equations

Perform elimination with the highest digit first. Each pivot digit is prescribed by lower digits only. For $2\le r\le5$ use $k=9$ and for $6\le r\le10$ use $k=8$. At least $r+k-10$ pivots lie among the first k digits. Put $s=8^k$ and use local shifts with $u,u'$ uniform on the integers $0,\ldots,s-1$. Lift t to its centered interval. The chance that any of the sixteen integer vertices lies outside that interval is at most
$$
 \frac1q\mathbb E\sum_{i=1}^4 |u_i-u'_i|
 =\frac{4(s^2-1)}{3s q}.
$$
Indeed the extremes differ from t by the sums of the negative and positive increments respectively. Pay this chance and bound the remaining event using unreduced integer vertices on the full law. Replacing the starting interval with $[-2^{31},2^{31}-1]$ costs at most $99/2^{32}$ since the original interval is its subset of size q.

On the enlarged law the base and all four increments modulo s are independent uniform. Each increment is a difference modulo s of two independent uniform residues. These are the only residues needed for the unreduced first k digits. Expose the five residues one digit at a time, beginning at the bottom. Given the preceding digits, the next five digits are independent uniform modulo eight. The ordinary addition carries and balancing offsets at the sixteen vertices are now fixed. In detail digit j is D of
$$
 \left\lfloor\frac{x+4(8^j-1)/7}{8^j}\right\rfloor ,
$$
so the low input residues determine all offsets in (1). At a pivot use (1) for the value prescribed by the earlier sums. There is no conditioning on a successful absence of wrap in this argument. Adding the two losses gives
$$
 (19192/32768)^{r+k-10}+\frac{4(s^2-1)}{3s q}+\frac{99}{2^{32}}.       \tag{2}
$$
When $r=1$ and the pivot is below digit 9, the same proof with k equal to 9 uses exponent one in (2).

## A single equation with top pivot

Let $s=8^9$ and now use $u=s a$, $u'=s a'$ with independent uniform $a,a'\in\{0,\ldots,7\}$. We count only configurations giving a **nonzero** value in the equation with right side zero. On the full interval of length $2^{32}$ write $t=s t_0+z$, with $-16\le t_0<16$ and $0\le z<s$. Put $b_i=a_i-a'_i$. All vertices stay in the enlarged interval when
$$
 -16-\sum_i\min(b_i,0)\le t_0<16-\sum_i\max(b_i,0).
$$
All digits below digit 9 then stay constant in the unreduced vertices, so their signed sums vanish. Digit 9 is $D(t_0+c+\sum_{i\in S} b_i)$ with $c=\lfloor(z+4(s-1)/7)/s\rfloor\in\{0,1\}$. At fixed z weight each step by $8-|b_i|$. Of the $32\cdot8^8$ base and pair choices at least 139,037,696 stay inside and give a nonzero signed digit sum, for either c. The [two counts](local_words.log) are exact.

For each fixed step tuple, the lower and upper extreme vertex is a translate of t. Requiring these two vertices to lie in the q-element interval costs at most $198/2^{32}$ on the enlarged law. Every such retained t also belongs to the original centered interval. Its probability there is at least its enlarged probability. Consequently the required zero probability is at most
$$
 1-139037696/(32\cdot8^8)+198/2^{32}.
$$
The script checks the thousandth power of every rational bound against $2^{-335r}$. Rank two is the limiting case of these estimates.

## Several independent words

For a linear system on the signed digit sums of independent words, process whole words in order. At each step project modulo the span of all later columns. The increase in column rank supplied by this word is the number of independent equations after projection. Given earlier word results, the right hand sides are fixed. A violated earlier constraint gives probability zero. Multiply the bounds just proved, using that these rank increases sum to the total rank. This gives the same exponent per equation across words. Only the free words after [eliminating the pivot dependence](rows.md) are used here.
