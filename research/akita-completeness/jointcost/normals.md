# A short equation for a failed four-coordinate opening test

Use the [four-shift example](../middlecost/openings.md#exact-input) with the zero query, after the $2^{-100}$ early and rank exception there. Consider the [opening moment test](../shortspan/openings.md#why-four-columns-work) before L2 selection. Instead of requiring full affine rank in blocks 12 through 14, test four physical coordinates at a time. The selected exception for all 240 openings now contributes at most **6 ppb** to the original response expectation. The proof fixes the input before drawing the shared ideal setup.

## A short integer normal

For four physical coordinates, take any list of rows of four integers, each coordinate ranging in a fixed interval of width $d$. Suppose their differences have rank below four modulo $q=2^{32}-99$. Take $1\le d\le45$. Append a column of ones to the original rows. The result has rank at most four over the field. It also has rank at most four over the rationals. Indeed a five-row minor, after centering each of the four varying columns, has absolute value at most
$$
 5^{5/2}(d/2)^4 < q
$$
by Hadamard's inequality.

Let the rational rank equal $r+1$, $0\le r\le3$. Use the ones column and r independent columns modulo constants, and take one additional coordinate column. The cofactor relation on these columns from $r+1$ independent rows holds on all rows. Its coefficient on the additional column is nonzero. Omit the constant coefficient to obtain an integer normal v annihilating the differences. Each retained cofactor is a determinant with a column of ones and r varying columns. After shifting to $[0,d]$ it is bounded by $d^r$ times the largest such determinant on the unit cube, by multilinearity. These four maxima are $1,1,1,2$ as [enumerated](normals.py). Hence each coordinate of v is bounded by $H=2d^3$ and at least one is nonzero modulo q.

The packing P and multiplication by $e_1=Y+Y^{-1}$, $Y=X^{16}$, act by integer matrices. Consider a fixed one of these maps, $L=P$ or $L=e_1 P$. Let $W_b$ denote the vector of 128 extension elements from the E1 partial for S1 row b. These are the values in [nextPartials](../moving/points.hpp) before separation into four basis arrays. In the twelve outgoing coordinates over $K=\mathbb F_{q^4}$ each entry is a polynomial of total degree at most twelve. Both choices of L extend linearly over K.

Suppose a given v as above makes $v\cdot L$ constant over all chosen rows of **digits**. This includes every basis array and radix-16 plane within the chosen rows. Taking differences at the same plane and basis index, then recombining over F and K, gives
$$
               v\cdot L(W_b-W_{b'})=0
$$
for all chosen b and $b'$. If any such scalar polynomial is nonzero, the probability of these simultaneous equalities is at most $12/q^4$ on the one fresh E1 point. Choose a witness for the polynomial before taking that point. No digit is treated as a polynomial. All earlier prefix tests unnecessary for this evaluation are dropped by the [first-pass comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2).

If each coordinate of L uses w signed logical entries, or fewer, the digit width d is at most $15w$. With n physical coordinates the total number of tests, identifying v and $-v$, is at most
$$
              N(n,w)=\binom n4\frac{(4(15w)^3+1)^4-1}{2}.
$$
Zero coefficients are allowed. A smaller dependent set extends to four columns.

## Blocks 12 and 13

Use just the 17 S1 rows starting at 0 and 32 respectively. Each row has zeros at odd logical positions in the E1 partial, since every nonzero exponent before selecting lanes is $32j+\ell$ for $0\le\ell<4$. This property survives splitting into basis coordinates and digits. On these even logical vectors P is an isomorphism to the 64 physical positions with even $\lfloor i/16\rfloor$. Multiplication by $e_1$ sends these isomorphically to the other 64 positions. [The direct matrix check](normals.py) gives these two ranks over F, and shows the first map uses at most two logical digits per position and the second at most three. Therefore, checking the first 64 positions in the first map and the complementary 64 in the second suffices. Any physical dependence in the full four-direction matrix would restrict to a dependence in at least one of these two tests, since the other coordinates in each test vanish.

For the polynomial witness choose a single lane $\ell$ by Boolean coordinates and use the [position odds](../middlecost/openings.md#blocks-12-and-13) $8^{2^j}$. At these points the 17 rows are the negacyclic shifts of the common nonzero Z by $4b+\ell$ on the even positions, scaled by a common nonzero factor and $8^{6+2b}$. The repeat after sixteen rows has relative scale $8^{32}\ne1$. Thus differences within that lane span the sixteen shifts it supplies. Across the four possible choices of lane all 64 shifts occur. They span the even space since Z is a unit on the good early branch. For any admissible v there is consequently a lane and a pair of rows giving a nonzero scalar polynomial. This costs $N(64,2)+N(64,3)$ tests per block.

## Block 14

Use P alone, on all 128 positions. It uses at most two logical digits at each position. Fix four physical coordinates. They read at most eight logical coordinates. It suffices to exhibit full difference span over F on that logical set, since the four physical rows of P are independent on the union of their supports.

Use the [eleven negative rows](../middlecost/openings.md#block-14) in order of T0 slot, taking position zero. For each of four Boolean lane choices we now have eleven vectors. Subtract the first row within each lane, giving forty rows on the selected logical columns. If this matrix has full column rank, every v has a polynomial witness, possibly at a different Boolean choice.

To count failure, choose a target logical column j in the span of the others. Its 44 entries before differencing use digit addresses $2048u+16j+\ell$ with $0\le u<11$ and $0\le\ell<4$, in the common image with negative sign. They are distinct digits of 32 native words. No other column uses a target digit. [The address check](normals.py) verifies this for all 128 choices of j. On only those 32 words enlarge the centered representations to the independent grid of ten digits in $[-4,3]$ and a top digit in $[-2,2]$. This costs density at most $(5\cdot8^{10}/q)^{32}$. Fix the other digits, including unused digits in the same words, on this comparison grid.

The linear map from 44 entries to the forty differences has rank forty. The other columns span dimension at most seven. The preimage has codimension at least 33. Pivoting forces 33 independent digits of maximum atom $1/5$. This counts a marginal event on the shared image before early selection. The cost for the setup and for testing the fresh point is at most
$$
 8\binom{128}{4}(5\cdot8^{10}/q)^{32}5^{-33}
             + N(128,2)\frac{12}{q^4}.
$$

## Combined fee

Keep the original [other block estimates](../middlecost/openings.md#charging-all-240-openings). With $N_*=2(N(64,2)+N(64,3))+N(128,2)$ the total selected exception is at most
$$
 1.72\cdot10^{-15}+\frac{251}{250}
 \left(8\binom{128}4(5\cdot8^{10}/q)^{32}5^{-33}
       +12N_*/q^4+218\cdot 2^{-289}\right)
 <426788\cdot10^{-15}.
$$
Multiplication by $5\gamma S/g$ gives [the fee](normals.log). This replaces the older projection fee on this example. Pay the separate early and T1 rank exception once. On the remaining prefixes the four opening moments are available as before.
