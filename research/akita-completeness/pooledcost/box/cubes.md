# A product bound for nine common coordinates

Write $F=\mathbb F_q$, $q=2^{32}-99$, $K$ for the degree-four point field and $Q=q^4$. Use the eight slot bits and four low bits of the [point evaluation](../../moving/points.hpp#L87). Fix the earlier observations before taking the point. In [the four outputs](comparison.md) keep the lowest five slot bits and four low bits common. Their nine independent uniform K coordinates form $\rho$. Write $\beta_{h,i}$ for the multilinear interpolation weight on $\rho$ at $(h,i)$, $0\le h<32$ and $0\le i<16$. Use a fixed nonzero F-linear functional $\tau$ on K.

## Factors in one table

Use [the same complete native groups](../openings/opening.md#the-coordinates-we-keep) in S1 rows 66 through 108 and [the same ten adjacent differences](../openings/sums.md#ten-factors-per-word). For each row r put $a_r=8(256r-16768)$. The candidates are g with $[11g,11g+11)\subseteq[a_r,a_r+2048)$. Consider the difference from digit l to digit $l+1$ for $0\le l<10$. Write
$$
 11g+l-a_r=8(32u+h)+j,\qquad j<8,\quad h<32.
$$
Ignore $j=7$, replacing that factor by one. Otherwise for offsets $16k+i$ within the group, record the factors in the table indexed by $(r,t,u)$ with $t=16j+k$. There is at most one factor for a given $(h,i)$ in this table since $11g+l$ determines g and l. There are $43\cdot112\cdot8=38528$ tables. Before erasures the nonempty weights for a given h are identical for all i.

Let $c_l=.12876$ for $l<7$, $c_7=.124$ and $c_8=c_9=.095$. These round down the coefficients of the squared sine in the cited bound. The required product over retained positions is
$$
 P(\alpha)=\prod_{h,i}
 \left(1-c_l\sin^2\left(\pi\tau(\alpha\beta_{h,i})/q\right)\right).
$$
For any pattern of deletions independent of $\rho$, write L for the number deleted in this table. We prove that, simultaneously in every table and every $\alpha\in K$ other than zero,
$$
 P(\alpha)\le 2^{-9.1+.061 L}                                \tag{1}
$$
except on common-point probability at most $2^{-20}$. At zero the product is always one.

## Power moments

Choose a positive integer p in the [list](cubes.log), depending on L. The Fourier coefficients of each factor raised to p are probabilities on $[-p,p]$, given by p convolutions of the masses $c_l/4,1-c_l/2,c_l/4$. The largest mass is at zero, since all values of the powered factor are nonnegative. Its exact value is
$$
 a(p,c_l)=\sum_{j=0}^p\binom pj (-c_l/4)^j\binom{2j}j .
$$
Indeed $p<q$ so the constant term is unchanged by passing to F. Let $\nu$ be the table of these independent indices with zero on all absent positions. Its multilinear interpolant through the $2^9$ values is $V_\nu$. Orthogonality in $\alpha$ and [the multilinear zero count](../../columnlaw/eqweights/eqweights.md#4-zeros-of-multilinear-polynomials) give
$$
 \mathbb E_\rho\sum_{\alpha\ne0} P(\alpha)^p
 =Q\Pr_{\rho,\nu}[V_\nu(\rho)=0]-1
 \le \frac{56}{Q}+(Q-1)\Pr[\nu=0]+9\Pr[\mathrm{Red}].          \tag{2}
$$
Red means a nonzero table of matrix rank one on a split of the nine bits into two nonempty parts. Every nonconstant reducible multilinear polynomial factors on disjoint variable sets. A nonconstant irreducible uses at most nine bits and gives the numerator $8\cdot7$ above. Nonzero constants contribute a negative correction.

## Counting rank-one tables

First do the count without erasures. Give a present cell weight $-\log_2 a(p,c_l)$ and an absent cell zero. Let S be a lower bound for the total weight, D a lower bound for the weight on either side of any one-bit cut and H an upper bound for the largest cell weight. Thus the all-zero term costs at most $2^{-S}$. Write $x=2p+1$.

* For a one-bit split either one slice vanishes or the slices are proportional by one of at most $x^2$ ratios, found at a nonzero entry. In a fixed-ratio comparison the first slice determines the second. Hence $18(2+x^2)2^{-D}$ suffices for these splits, counting both orientations.
* For smaller side size $j=2,3,4$ a nonzero column gives at most $x^{2^j}$ directions. For each, the allowed tables form a linear space of dimension at most $2^{9-j}$. Choose that many or fewer coordinates that determine a member. Their weight is at most $H2^{9-j}$. The remaining independent entries must match prescribed values. Sum the resulting upper bound $x^{2^j}2^{-S+H2^{9-j}}$ over the $\binom9j$ choices.

To erase L positions condition the original index table on zero there. This costs at most $2^{HL}$ on the two probability terms in (2), leaving $56/Q$ unchanged. This is a bound on the mean for a fixed deletion pattern. It does not require (1) for patterns chosen after seeing the point.

[The certificate](cubes.py) enumerates all 29 uncut layouts. It bounds weights in thousandths of a bit using dyadic lower and upper approximations to each atom. For powers it uses $2^{b+v}\le 2^b(1+v)$ for integer b and $0\le v\le1$. For every L from zero to 149, the indicated p gives (2) strictly below $2^{-36-p(9.1-.061L)}$. For larger L the result is automatic. Markov and the union over fewer than $2^{16}$ tables prove (1). No independence between tables is used.
