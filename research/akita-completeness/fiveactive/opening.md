# Paying the affected opening terms

Use [the period and rank test](sources.md) with rank d. The only affected blocks are 12 and 13, hence physical columns 96 through 111. The argument prices the fraction of bad coordinate tuples in each moment. There is no union charge for requiring every four-column test in these blocks to succeed.

## A test on one tuple

Take an ordered r-tuple of physical coordinates, $1\le r\le4$, with repetitions allowed. A tuple is deficient when the distinct coordinate columns of the affine opening matrix have deficient rank as in [the opening test](../shortspan/openings.md#why-four-columns-work). For block 12 take the underlying $S_1$ rows 0 through 31. For block 13 take rows 32 through 59. Let $W_b$ be the length-128 E1 partial over $K=\mathbb F_{q^4}$ before its four basis arrays are separated. Each entry is a polynomial of degree at most twelve in the twelve common E1 point coordinates, with Boolean evaluations reading one common position and one lane of each row. This is the formula for nextPartials in [moving/points.hpp](../moving/points.hpp).

Use the two maps $P,e_1P$ of [jointcost/normals.md](../jointcost/normals.md), where P packs the logical digits and $e_1$ is the sum of forward and backward negacyclic shifts by 16. Form the integer rows given by differences between two underlying rows at identical basis and digit indices, for each of these two maps. A deficient tuple implies that the restriction of this matrix to its s distinct coordinates has rank below s over $\mathbb F_q$. Every entry has magnitude at most 60. All s-row minors have absolute value at most $s^{s/2}60^s<q$. Thus the rank also drops over the rationals. Choose a primitive nonzero integer normal v supported on these coordinates. Cofactors of a maximal nonsingular submatrix with one extra column give bounds
$$
       |v_i|\le H_r,\qquad (H_1,H_2,H_3,H_4)=(1,60,7200,864000).
$$
Indeed the largest absolute determinants for dimensions 0 through 3 of a matrix in $[-1,1]$ are $1,1,2,4$, by multilinearity and sign vertices. The same upper bound works when $s<r$.

Recomposing all eight radix-16 digits and all four basis arrays implies $v L(W_b-W_{b'})=0$ at the actual E1 point for both maps L and every row pair. If any of those polynomials is nonzero, the exceptional probability is at most $12/q^4$ for this fixed v. Choose one witness before drawing that point. Union over at most $(2H_r+1)^r$ normals for this tuple. This part of the argument uses linear recomposition after the digit equalities. It never treats digit extraction as a polynomial operation.

## Normals surviving every polynomial test

Otherwise evaluate all those identities at the Boolean choices. Every resulting integer expression vanishes exactly. Indeed the absolute bound $4H_4\cdot4\cdot8<q$ uses the four coordinates, four possible taps and the difference of two small digits. The rows traverse all $m=3u\le27$ rotations of the slot string in either block. Consequently, for any fixed lane, the scalar value after applying $vL$ to a slot is constant on each residue class modulo $g=\gcd(256,6p)$.

Use a kept pair $(a,h)$ from the root test. At that lane all relevant odd logical coordinates vanish, since exponent residues $h+16$ are absent and the masks have stride 32. For the remaining coordinates, sum over the columns congruent to a modulo u. The common-residue calculation in [sources.md](sources.md#two-early-rows-and-ten-late-rows) and recomposition of the six digits give
$$
                    w\cdot (L_{a,h}R)=0\bmod19 .
$$
Here w is the restriction of $vL$ to the 64 even logical positions. The same w works for all kept pairs. Zero odd entries are only needed in the columns used in this sum.

Since v is primitive, some coefficient survives modulo 19. Call a physical coordinate even or odd according to the parity of $\lfloor i/16\rfloor$. Under P the even logical space maps isomorphically to the even physical space, and under $e_1P$ it maps isomorphically to the odd physical space. These claims hold modulo 19. Packing consists of singletons and sum/difference pairs, and $e_1$ is invertible because $Y^2+1$ is coprime to $Y^8+1$ in this odd characteristic. Choose P if the even part of v survives, and $e_1P$ if the odd part survives. At least one nonzero w is available. Its possible projective classes number at most
$$
                  \frac{19^{s_e}-1}{18}+\frac{19^{s_o}-1}{18},
$$
where $s_e,s_o$ count the distinct coordinates of the two types.

For fixed nonzero w these equations in R have rank at least d. The coefficient rows are the products of w by the involuted lanes $L_{a,h}(Y^{-1})$ in the dimension-64 negacyclic ring. This follows by transposing multiplication by Y. Involution permutes the two factors, and w is nonzero in at least one. The root test ensures dimension at least d in that factor. Thus on the good support branch the raw probability for that class is at most $\alpha^d$ with $\alpha=.054$.

## Weighted incidence

Let the coordinate weights be $w_i=1$ on multiples of four and 2 elsewhere. To average ordered monomial incidences, give each slot of an ordered tuple formal weight $w_i/224$. This device only counts terms of a power. The two physical parities each have weight one half. Repetitions can only decrease the class count above. If k of the r positions are even, use k and $r-k$ instead of $s_e,s_o$. The binomial average of the class bound is $(10^r-1)/9$. Thus the expected weighted fraction of deficient tuples on reached good prefixes is at most
$$
         p_r=\frac{251}{250}\left(\frac{10^r-1}{9}\alpha^d
                      +\frac{12(2H_r+1)^r}{q^4}\right).
$$
For any fixed tuple use $p'_r$ with $(19^r-1)/18$ instead of $(10^r-1)/9$. The bounds use the raw earlier experiment, dropping unnecessary restrictions before the corresponding comparison. In particular the unnormalized prefix bound includes the earlier selection factor once.

## Errors in the four signed moments

Write $g_i=x_i^2-43/2$ for one digit of the opening and $O=\sum_i w_i g_i$. The ideal comparison has independent uniform field coordinates before digitization. On every full-rank tuple the error in its monomial is at most $9\cdot1200^r/q^4$ by [the opening projection](../shortspan/openings.md#why-four-columns-work). Summed over such tuples these errors are within the original allowance. Keep the resulting bounds $.001,157353,2\cdot157353\cdot397,3\cdot157353^2$ on the first through fourth moments, with absolute values on odd powers. Add only the following errors from deficient tuples.

Use the positive part of actual minus ideal for even r and its absolute value for odd r. Let $G_r$ be the weighted sum of these errors over the deficient tuples, with the normalized weights just defined. Pointwise $0\le G_r\le43^r$. For this and subsequent bounds, the reference moments of one digit on the complete balanced grid are $0,378.25,5151,331263.0625$. Replacing the grid by the field changes any scalar moment by at most $2(99/q)42.5^r$. With the projection error a good singleton has absolute mean below .001, second moment below 379 and fourth below 331500. The reference third moment is positive and below 5152. A negative product of three centered squares has magnitude at most $21.5\cdot42.5^2$. For even powers any negative ideal monomial has a singleton mean factor. These facts give the displayed pointwise bound, including repeated indices. The additive errors in the full opening moments are at most $224^rG_r$.

With $a,b,c,e=p_1,p_2,p_3,p_4$, respectively, the unnormalized upper means of $G_r$ are
$$
 \begin{aligned}
 A_1&=43a,\\
 A_2&=381b+2\cdot43^2a,\\
 A_3&=20000c+3\cdot43^3a,\\
 A_4&=145000e+332000\big(b+(416/224^2)p'_3\big)+4\cdot43^4a.
 \end{aligned}
$$
To see this, charge every bad singleton by the pointwise bound and a union over r positions. With good singletons, Cauchy bounds the actual quadratic by 379 in magnitude. For the cubic, Hölder gives $331500^{3/4}<14000$ before adding the reference magnitude. For the fourth, use
$$
       g_i g_j g_k g_l\le (g_i^2g_j^2+g_k^2g_l^2)/2 .
$$
A distinct pair of full rank contributes below 144000 by comparison with two independent digits. If the pair fails or repeats, good singleton fourth moments give at most 331500 by Cauchy. A negative ideal fourth monomial has magnitude below six. The failed-pair incidence costs at most b. Equal indices occupy weight $416/224^2$ and the whole four-tuple then has at most three distinct coordinates, giving the $p'_3$ term. The same bounds apply to each of the two pairs before averaging.

## Inserting the errors

Let f be the event-conditional fourth bound on the raw core before adding O in [the price calculation](moments.md). Let the prefix event have mass z with $0<z\le1/8$. At each prefix the core masks and the opening point are independent after the binary cap. The fourth moment needs the extra amount
$$
 \sum_{r=1}^4\binom4r 224^r f^{1-r/4}
      \left(43^{4-r}\min(43^r,A_r/z)\right)^{r/4}.
$$
Apply Hölder to the core power and $G_r$ on the same event, using $G_r^{4/r}\le43^{4-r}G_r$. This is [weak.py](weak.py). The same point still supplies every opening. The proof uses one marginal estimate per tuple and no joint success probability for the projections.
