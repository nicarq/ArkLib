# A bound for two sorted frequency lists

For this note let u and v be finite nonnegative vectors, padded by
zeros to the same length at least k. Suppose T is nonnegative with
row sums and column sums at most one and every entry at most $1/k$.
Sort both vectors in decreasing order, relabeling the rows and
columns accordingly. For any prefixes of sizes s and t the sum
over the rectangle is at most $\min(s,t,st/k)$. The matrix with
$1/k$ throughout its first $k\times k$ square and the identity
on the remaining indices has exactly these sums. It is a comparison
matrix and need not obey the same entry cap in the tail. The [Lean comparison](SortedCap.lean) bounds each rectangle by
summing over its shorter side. It applies Abel summation twice,
first with u and then with v. Extend the vectors by zeros after
the last index. The resulting bound and Cauchy–Schwarz give
$$
 u^T T v\le \frac1k\sum_{i\le k}u_i\sum_{j\le k}v_j+
                 \sum_{i>k}u_i v_i \le N_k(u)N_k(v),
 \qquad N_k(u)^2=\frac1k\left(\sum_{i\le k}u_i\right)^2+
                             \sum_{i>k}u_i^2.
$$

We will know a coordinatewise lower approximation $0\le b\le u$
and $\|u\|_2^2\le E$. Sorting both gives $b_i^\downarrow\le
u_i^\downarrow$ at every index. After sorting, $N_k$ is the
Euclidean norm after an orthogonal projection averaging the first k
coordinates. It follows that
$$
             N_k(u)\le N_k(b)+\sqrt{E-\|b\|_2^2}.
$$
Indeed the squared distance of the two sorted vectors is at most
the difference of their squared norms. This allows a calculation
using only selected Fourier coefficients.

## Lower approximations on the actual prime grid

For digit d put $h=16^d$, $p=16h$ and
$g_j=(j-8)^2-43/2$ for $0\le j<16$. The
[actual digit spectrum](../excess/argument.md#the-digit-spectrum)
before centering uses $g_{\lfloor n/h\rfloor\bmod16}$ for
$99\le n<2^{32}$, up to translation. Indeed the word interval after
adding $8(2^{32}-1)/15$ is $[99,2^{32})$.

For $0<u<q$ set $z=\exp(2\pi i u/q)$ and $w=z^h$. Write
$G(w)=\sum_{j=0}^{15}2g_j w^j$. Across all $2^{32}$ entries the
geometric sum, divided by q, has magnitude
$$
      \frac{|1-z^{99}|\,|1-w|\,|G(w)|}
           {2q\,|1-z|\,|1-z^p|}.
$$
The actual interval omits the first 99 entries. Subtract $99\cdot43/q$ from the magnitude
and take the positive part as a lower bound for the nonzero Fourier
coefficient of the centered digit square. No denominator vanishes,
since $\gcd(q,p)=1$. The total squared norm on nonzero frequencies
is at most $E=378.251$ by Parseval, using $378.25\cdot2^{32}/q<E$.

The [integer calculation](spectrum_one.py) chooses distinct
frequencies strictly between zero and $q/2$ and includes their
negatives. The selection only affects sharpness. All missing
coordinates use a lower bound of zero.

## Rounding in the replay

Use $L=2^{112}$ as the unit for complex coordinates. Machin's
identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and 40 terms of
each alternating series give error below $1/L$. For the root at
index one use the Taylor polynomials through degree five at the
computed angle. The bound $L(2\pi/q)^6<1$, the angle error and
rounding to nearest give complex error below $4/L$.

Each complex multiplication rounded down in both coordinates costs
less than $2/L$. A product representing index m, made with m copies
of the first root, has error at most $(7m-3)/L$ for $1\le m\le
2^{32}$. For positive subindices the product of the two preceding
errors is below $1/L$, giving the induction. Products with the
exact identity are exact in this arithmetic. This covers both the
radix-256 table and assembly of the four digits of a reduced index.
Use the larger bound $D/L$ with $D=32q$.

The exact partial Horner values have modulus at most $16\cdot85$.
At each of sixteen steps the accumulated error in units of $1/L$
is multiplied by at most $1+D/L$, then increased by at most
$1360D+2$. Thus $30000D$ suffices for G. The code takes integer
square roots of the sums of squares. Subtract the respective errors
for numerator magnitudes, and add the errors plus one for denominator
magnitudes. Every retained coefficient is rounded down at scale
$2^{38}$. The norm and remaining square roots are rounded up.

The two lists needed for the matching bound are the coefficient
magnitudes a and the products $a\otimes a$, with energy limits E
and $E^2$. For the latter use the tensor square of the same lower
list. To sum its k largest entries, find the largest integer
threshold with at least k ordered products at or above it. Take
all products strictly above the threshold and fill the rest at
equality. Binary search on the sorted list and its prefix sums
gives both the sum and the sum of squares without storing the
full tensor.

In [spectrum_one.log](spectrum_one.log) each row gives the digit,
k, the number of nonzero lower bounds, and upper bounds in
thousandths for
$$
 N_k(a)^2,\qquad N_k(a)N_k(a\otimes a),\qquad
 N_{\lfloor 2k/3\rfloor}(a\otimes a)^2.
$$
The last adjustment allows the [choice among three pairings](opening.md#sorting-the-surviving-frequencies).
