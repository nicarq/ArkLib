# A partial opening over the actual shared point

Fix an S1 row with eight consecutive slots beginning at a multiple of eight, all from **one** active native product. For instance, in block 15 use native label 768. Its run starts at $16768+11\cdot768=25216$, slot 128 in row 98. In block 14 label 0 works in row 65. No independence from other rows, digits or products is assumed. Work under the [raw experiment](../../historymass/README.md#experiment) on one proposed draw. Fix the earlier coins through the passing L0 draw. The chosen product is marginally uniform over its 2,048 base words by [the short-entry condition](../../retained/argument.md#scope).

Write $F=\mathbb F_q$ with $q=2^{32}-99$, and K for the [degree-four point field](../../moving/points.hpp#L31) of size $Q=q^4$. Write $\rho_m=(2^{32}/q)^m$. The [partial opening](../../moving/points.hpp#L87) of this row is a vector V of 128 elements of K. At time j its table entry for slot h and lane i is the [actual S1 word](../../moving/history.hpp#L119) at $16j+i$. The weight is the Boolean multilinear basis at the four lane coordinates and eight slot coordinates. Evaluate first in the five high slot variables $\xi$, then the seven remaining variables. These twelve coordinates are independent uniform in K. All times and all targets use **the same draw**.

Choose a nontrivial additive character $\psi$ on K. Any frequency of the 512 scalar readings is $\psi(\sum_j u_j V_j)$ for some $u\in K^{128}$ by the nondegenerate trace pairing. We use only nonzero u supported on at most sixteen times. On the actual U, including all input-dependent correlations, write $f_u$ for this phase polynomial before applying $\psi$.

## A common event for every sparse frequency

Specialize $\xi$ to the Boolean choice of the eight slots. In the resulting $128\times128$ table, a column j runs over eight slots and sixteen lanes. Its layers within the native digit array have offsets $\lfloor j/16\rfloor+8h$ for $0\le h<8$ relative to the first chosen slot, in units of 256 scalars. They are distinct modulo eleven. At most one is the top layer. Each of the 128 entries uses a distinct digit variable. All entries of the entire table are distinct digit variables, even when several belong to a single word.

Suppose r entries in one column are prescribed by all remaining digit variables of this product, with at most v prescribed top digits. The cost of success is at most
$$
 D(r,v)=\rho_{2048}(5/4)^r 2^v 8^{-r}.
$$
Use the [full 32-bit grid comparison](../strips/repair.md#counting-actual-digit-solutions). The ten lower digits per word are free on $[-4,3]$ and the top digit has four choices given those digits, always in $[-2,2]$. For every word where at least one lower digit was removed, allow all five possibilities for its top if retained. An omitted top saves a factor four. An omitted lower digit saves a factor eight. Counting the remaining assignments and allowing one completion proves the bound even when several deleted digits are in the same word.

For each set of sixteen times require linear independence over K modulo the constant column. If this fails on the Boolean specialization, one column lies in the span of the other fifteen and the constant, of dimension at most sixteen. With the other columns fixed, a deterministic pivot set of at most sixteen entries determines that column. There are at most $8^{16}$ pivot values on the digit alphabet. Thus the cost is at most $16\cdot8^{16}D(128,16)$ per set. Otherwise choose a witnessing minor of the columns and the constant. It has degree at most 80 in $\xi$, so it vanishes on at most $80/Q$ of fresh outer points. Remove the common event of failure for any set, denoted by C. By [the exact calculation](phase_cost.py),
$$
 \Pr(C)\le {128\choose16}\bigl(16\cdot8^{16}D(128,16)+80/Q\bigr)<2^{-55}.
$$
The event depends on the native products and $\xi$, before evaluating the seven inner variables. Outside C every $f_u$ is nonconstant in the inner variables. Averaging a variable with nonzero slope polynomial gives absolute character mean at most $6/Q$, since that slope has degree at most six. This bound always concerns a particular u after the common exclusion.

## A stronger estimate for a fixed frequency

Fix u **before** sampling the native product. Choose three lane bits $x,y,z$, leaving four inner variables t. The table of $f_u$ on the inner Boolean cube has values in K. At the chosen Boolean $\xi$ test the following rectangular arrangements of its differences. In each require rank at least two.

1. For each choice of z among the three, take differences in the other two variables against 00 for every z and t. For each subset S of the four t variables put z and S on the row index, the three differences and the remaining variables on the column index. Dimensions are $a=2^{1+|S|}$ by $b=3\cdot2^{4-|S|}$.
2. Take all seven differences against 000 for fixed t. For every **nonempty** S put S on the row index and the differences and remaining variables on the column index. Dimensions are $a=2^{|S|}$ by $b=7\cdot2^{4-|S|}$.

A matrix of rank at most one is determined by a row and column through a nonzero pivot, including the all-zero possibility using the same rule with zero pivot and zero matrix. For each pivot location the other $r=(a-1)(b-1)$ entries are forced. At each corresponding nonreference vertex, solve for the single digit at one fixed time with $u_j\ne0$. These variables are distinct, absent from all reference values, the pivot row and the pivot column. Freeze all other digit variables of this native product. No other native product enters at this Boolean specialization. There are at most 12 top digits among those solved in the first family and 14 in the second, since at a fixed slot the excluded reference lanes number four and two respectively. This costs $abD(r,12)$ or $abD(r,14)$. Denote the union by $B_u$. Summing over all 63 arrangements gives
$$
 \Pr_U(B_u)<2^{-105}.
$$
There is **no union over frequencies** here. On its complement choose one nonzero two-row minor per arrangement. Each persists at the sampled $\xi$ except on a set of measure at most $10/Q$, by degree. The loss for these additional exceptions uses the common $6/Q$ estimate outside C.

## Algebra of the three variables

Fix a surviving $\xi$. Write the phase as
$$
 a xyz+bxy+cxz+dyz+e x+f y+g z+h
$$
with coefficients in $K[t]$, multilinear in t. We need two consequences of the rank tests.

* The matrix with rows $(e,f,b)$ and $(c,d,a)$ has rank two over $K(t)$, and likewise for both permutations of the distinguished variable z. Otherwise the three differences in x,y against 00 are a vector of the form $A(z,t)B(t)$ with polynomial entries. Indeed the constant and z rows are proportional over the fraction field. Divide a nonzero row by its polynomial gcd, then the other row is a polynomial multiple of this primitive row by unique factorization. The differences are an invertible linear change of the three coefficient entries. Each variable appearing in A is absent from all entries of B, by additivity of the degree in that variable. Taking S to be the variables in A other than z contradicts the first family, also when S is empty or the phase is independent of z.
* The seven coefficients other than h have no common nonconstant divisor. Such a divisor would also divide all seven differences, leaving factors independent of every variable in the divisor. This contradicts the second family with S the variables in the divisor.

The probability over t that all seven vanish is at most $128/Q^2$. Here are details to allow small or zero coefficients. A nonzero constant coefficient suffices immediately. Otherwise take a nonzero one and a linear combination of the seven coprime to it. For each of at most four irreducible factors the combinations divisible by that factor form a proper subspace over K. Their union cannot cover the coefficient space. A nonzero constant combination also suffices. For positive degrees choose a common direction where both highest homogeneous parts are nonzero, possible by the polynomial zero bound since their degrees sum to at most eight. Use this as first coordinate direction. Both polynomials now have constant nonzero leading coefficients in that variable. Their resultant is nonzero by coprimality and Gauss's lemma and has degree at most 32 by its determinant of size at most eight. For at most $32/Q$ of the other coordinates the resultant vanishes, and on each such fiber at most four values of the first coordinate are common roots.

Failure of one of the three rank-two conditions at t costs at most $24/Q$ by a nonzero minor of degree at most eight per condition. Unless all seven coefficients vanish, averaging a variable with a nonzero slope gives at most $2/Q$ on these bad t.

For a good t use the following character means.

* If $a=0$ and $bcd\ne0$, the quadratic part has rank three since the characteristic is odd. Diagonalization and the elementary quadratic Gauss average give absolute value $Q^{-3/2}$. For a nonzero square coefficient the squared modulus in one variable is $1/Q$ by averaging the difference at all shifts. If for instance $b=0$, rank two for z forces $ed-fc\ne0$. The two slopes in x and y cannot vanish together, so the mean is zero. Permuting variables handles a missing c or d.
* If $a\ne0$, translate the variables to remove $b,c,d$, leaving $a xyz+E x+F y+G z+H$. Each rank condition is unchanged. Translation of z combines the two rows invertibly, and translation of x and y changes the three nonconstant coefficients in those variables by an invertible common map. Thus at least two of $E,F,G$ are nonzero. Relabel so $EF\ne0$. Averaging x forces $yz=-E/a$. The absolute mean is
$$
 Q^{-2}\left|\sum_{y\ne0}\psi(Fy-GE/(ay))\right|\le 2Q^{-3/2}.
$$
For $G=0$ the sum is $-1$. Otherwise this is the two-variable case of the [Kloosterman bound, Katz, Theorem 4.1.1](https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=28), with exponents one, trivial multiplicative characters and nontrivial additive character. The rank is two and the weight is one. This external theorem is used in the written proof.

Combining the common zeros, rank exceptions and good t gives $2Q^{-3/2}+176/Q^2$. The outer-minor errors contribute at most $630\cdot6/Q^2$. At each fixed tape the result is
$$
 \left|\mathbb E_{\rm point}[1_{C^c}\psi(f_u)]\right|
 \le 3Q^{-3/2}+(6/Q)1_{B_u}.
$$
The proof applies on the actual pre-point transcript as long as it fixes the S1 table and imposes no restriction on the point. The bounds on the **probabilities** of C and $B_u$ use the original law before those observations. [The projector argument](projection.md) retains this distinction when adapting to the tape.
