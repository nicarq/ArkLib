# Signed digits on eight corners

Use the centered field of order $q=2^{32}-99$ and the [eleven balanced digits](../affine/rows.md#exact-carry-probabilities). A single free word contributes the signed sum of its digit vectors on the eight points
$$
 t+\epsilon_1 a+\epsilon_2 b+\epsilon_3 c,\qquad \epsilon\in\{0,1\}^3,
$$
where $t,a,b,c$ are independent uniform field elements. A global reversal of signs has no effect on atom bounds. Use positive signs for even parity and pair each such value $x_i$ with the opposite value $y_i$. The four sums $x_i+y_i$ are equal over the field and $\sum_i(x_i-y_i)=0$. Conversely these conditions specify exactly the cubes. In the order $t,t+a+b,t+a+c,t+b+c$ for the even points, the last three opposite values give $t+c,t+b,t+a$. Thus the coordinates of the draw can be recovered. [OppositePairs.necessary and sufficient](../pool/modules/OppositePairs.lean) give both implications in odd characteristic. Every legal tuple therefore has probability $q^{-4}$.

## Integer equations

Put $M=(q-1)/2$ and use integer representatives in $[-M,M]$. The four pair sums have the form $p+m_i$ where p is their minimum and $m_i\in\{0,q\}$. Put $k=\#\{i:m_i=q\}$ and $W=\sum_i(x_i-y_i)/q$. There are at most three upper sums, and
$$
 W\equiv k\bmod2,\qquad |W|<4-\min(k,4-k).
$$
Indeed the sum of all eight coordinates is $4p+kq$. Also $|x_i-y_i|\le q-1-|x_i+y_i|$, and the four absolute pair sums total at least $\min(k,4-k)q$. Permuting pairs and globally interchanging the two parities leaves the five initial cases
$$
 (k,|W|)=(0,0),(0,2),(1,1),(2,0),(3,1)
$$
with multiplicities $1,2,8,6,8$ respectively. Expose this wrap information, including the actual signed W and the four $m_i$ values. We leave p unknown.

After any previous digit observations use x and y for the residual upper integers. Their allowable intervals are determined by the observed prefixes. The equations are again
$$
 x_i+y_i=p+m_i,\qquad \sum_i(x_i-y_i)=w
$$
where $m_i$ and w are known integers, initially $m_i\in\{0,q\}$ and $w=qW$. Here p can be any integer making these equations true. Each completion of the residual integers lifts uniquely to an original tuple consistent with the prefixes.

## Counting one digit

Let $d(x)$ be the representative modulo eight in $[-4,3]$. For each $g\in\{0,\ldots,7\}$ representing p modulo eight, choose three digits $a_0,a_1,a_2$ freely. Determine
$$
 a_3=d((w+\sum_i m_i)/2+2g-a_0-a_1-a_2),\qquad b_i=d(g+m_i-a_i).
$$
This uses $2\sum_i x_i=w+4p+\sum_i m_i$, see [OppositePairs.residual](../pool/modules/OppositePairs.lean). Thus 4,096 branches cover every possible choice once. Empty branches contribute zero. With $z=\sum_i(a_i-b_i)$ the child has
$$
 w'=(w-z)/8,\qquad m'_i=(m_i+g-a_i-b_i)/8.
$$
The child interval for digit a from endpoints $[l,h]$ is $[\lceil(l-a)/8\rceil,\lfloor(h-a)/8\rfloor]$. These endpoints are computed exactly in [corners.cpp](corners.cpp). The check that $l\le a\le h$ justifies integer division toward zero.

After ten digit choices the upper integers lie in $[-2,2]$. Loop over the at most nine possibilities for p from the first pair. For each pair intersect its even interval with the reflection of its odd interval at sum $p+m_i$. Use the required sum of all four even values to count the solutions in these intervals. The recurrence adds child counts to get each state's mass and histogram over z. The total uses unsigned 128-bit integers with overflow assertions. To reuse counts we subtract the least offset from all offsets, sort pairs with their interval types and interchange the two parities on negative w. The last operation negates the digit histogram. All these operations preserve total mass. The first absorbs an integer shift in the unknown p.

[The exact check](cube_law.py) reproduces total mass $q^4$ across the roots. The same cube description was compared with all 83,521 draws modulo 17 and 130,321 draws modulo 19, including the first digit histograms by wrap type. Those two small checks serve only to test the parameterization.

## Powers

At each step the conditional law of z is the state's histogram divided by its mass. Its support is on a progression with step eight. After translation and reflection there are 5,097 positive normalized laws. For one copy the maximum atom is less than .619990304. For p even through 44 use
$$
 \max_P\sum_x \big(P^{*(p/2)}(x)\big)^2
$$
where P ranges over all those laws. This bounds the atom of a sum from p **possibly different** laws. Fourier inversion, the triangle inequality and Hölder bound it by the geometric mean of the p absolute Fourier moments, each equal to the displayed collision sum for its own law. The progression has no wrap collision in those convolutions. For each reported gain L in thousandths the [script](cube_law.py) compares the thousandth power of the maximum with $2^{-L}$ by integers. The results are in [cube_law.log](cube_law.log).

Take p independent cubes in the row moment of [the response comparison](rows.md). Orthogonality of the common uniform $\gamma$ gives a probability of linear equations on the signed digit sums. After eliminating pivots, use only the free words. The first ten signed digits are coordinates on each formal space because the eleventh is uniquely determined by recomposition. Reveal free words in fixed order and their successive layers from low to high, including all wrap data for that word before its first layer. For each layer expose the full tuple of actual digits in each copy. Conditional on the earlier answers these copies have the product of their respective conditional laws. A selected sum belonging to the column basis obtained by backwards elimination must take a prescribed value from earlier answers for the equations to hold. Indeed each unselected column is a combination of later selected columns. This gives one conditional maximum-atom bound per independent equation. The resulting estimate for intermediate exponents follows by log convexity of the nonnegative row moment, interpolating its gains. No independence among successive layers is used.
