# A comparison without a fresh output row

We use one raw proposal at each of L0 and L1. Fix the setup-independent data, including a passing L0 candidate and all the L1 masks. The mask tuple remains arbitrary throughout. The setup tape U is shared. Each argument concerns one of the ten images in one of blocks 0–11. See [the rank calculation](shifts.md) for the notation.

## Keeping a total function of the tape

For each coefficient of the response take its usual balanced low and middle digits, then the remaining integer quotient as the high digit. This always gives
$$
 l+16m+256h=z,\qquad z_j=\sum_s m_s(X^{16}) S_1[s,j]
$$
with negacyclic multiplication and no field wrap since $110\cdot31\cdot4<q/2$. Keep the same packing and output calculation even if h is outside the permitted range. This defines a comparison random variable on the entire tape. It agrees with the real output on a pass. We will integrate nonnegative tests against the extended law, without conditioning on a pass, and use only the original prices on the reached prefixes.

For blocks 6–9 apply [the marginal B0 replacement](../strips/repair.md#counting-actual-digit-solutions) first. Assume its stated rank condition $\Lambda\le2090$ and $\Delta\le47$ when using these four blocks. Preserve all $T_0$, the 64 target addresses and A0 in block 6. For blocks 7–9 preserve all $T_0$, the target, the initial 32 big addresses and D0. These are sufficient for the entire source in each case. The failure charges are below $2^{-175}$ for each of the ten comparisons of block 6 and $2^{-2700}$ each for blocks 7–9. Pay these on the clipped event. In the comparison fix the now independent ordinary B0 vector. Discard the replacement's success indicator on the nonnegative test. The other eight blocks require no replacement or $\Lambda$ condition.

## Linear measurements from the suffix

Use the [order of the binary chains](../../moving/history.hpp#L74) and [the corrected early placement](../../reference/profiles.cpp#L57). The suffix in S1 row 109 starts at position 128. It consists of the fixed consistency quotient, the high quotients of A0, B0 and D0, then two steps each consisting of both bit strings and both high quotients. Label the products of the B0 and D0 chains F and H at width 128, G and I at width 64. Each high part at width n has at most $n-1$ coefficients and each reduced part has n. A reduced value fixes the 32 bits per coefficient of the next input. Their order and the order of high digits preserve residues modulo eight. The [calculation](ledger.py) enumerates the 136,832 suffix scalars, with the rest of the last big slot zero.

Use the following two lists of observations, beyond the local native words and B0. The first is taken before the translated correlation. All remaining measurements in the second list have fixed linear parts once the first is known.

| Block | First list | Second list | a | d |
|---|---|---|---:|---:|
|6|empty|A0 high|256|2047|
|7|empty|D0 high|32|255|
|8|reduced D0|F high, H high, reduced F|304|638|
|9|reduced D0, then reduced F and H|G high, I high|528|638|
|others|empty|empty|0|0|

Here d counts all scalar observations in both lists. The number a counts the first list plus only the entries of the second list in one chosen residue class. In block 8 only the initial 3,840 bits of the reduced F string occur and none of the reduced H string. Keeping the whole reduced F is sufficient. In block 9 both first-stage reductions determine the last two multipliers. For adaptive lists every consistent answer selects an affine fiber with uniform law, by fixing the linear part at each step.

## Translating one source class

Fix a nonconstant output character. Let $K(U)$ be its coefficient vector on the **logical** source. It is linear in U. The character applied to the extended image is
$$
 f(U)=\exp(2\pi\mathrm{i}\langle K(U),s(U)\rangle/q).
$$
Here s comprises the 64 planes and the dot product is over F. Take a residue r from (2) or (3) of [the rank calculation](shifts.md), and write D for that class, C for its complement. Use the native groups that meet any of the 22 positions, with words $T_D,T_C$ in those classes. These are just 744 groups. Write J for the number of complete positions, those with all three planes in the block.

On a fixed first-list fiber take the space of translations v which preserve the first list, the entries of the second list on D and $T_D$. Require $K(v)$ on D to vanish on incomplete positions. On each complete position require its three logical plane vectors on D to have the form
$$
 (\gamma_j,16\gamma_j,256\gamma_j).
$$
Write g for the rank of the map to all these $\gamma_j$.

Before imposing any conditions, the image of $K(v)$ on D is all of the class in the two-component case. In the one-component case it consists of arbitrary half-vectors completed by the fixed ratio $\sigma$ of [the small projection](shifts.md). These assertions follow by transposing the source-to-functional map defining $W_r$. All small entries, planes and target addresses can be set independently. Thus the space of the displayed triples with zeros elsewhere has dimension $256J$ or $128J$, respectively. Preserving $T_D$ costs at most $e_r$ dimensions, since even the larger span for all 128 products meets $W_r$ in dimension $e_r$. This is the dual rank formula for a restriction to a kernel. Intersecting with the triple space loses at most that same codimension. The two lists subsequently cost at most a. Consequently
$$
 g\ \ge\ \begin{cases}
 256J-2112-16\delta_b-a &\text{both components},\\
 128J-1024-8\delta_b-a &\text{one component}.
 \end{cases}                                                     \tag{1}
$$

Take v uniformly on this subspace. Cauchy on its cosets gives
$$
 |\mathbb E_U f(U)|^2\le
 \mathbb E_v\mathbb E_U \Re(f(U+v)\overline{f(U)}).
$$
See [DigitShear.difference](../pool/modules/DigitShear.lean). U here is conditional only on the first list. Inside the inner average now fix the whole second list and $T_C$. On C both the original and translated sources are known, because the changes to all these linear observations are known for v. The phase difference there is affine in U. On D the source stays fixed under translation and the phase difference is exactly $\sum_j\langle\gamma_j,z_j\rangle$ on complete positions. It is important that the original and translated tapes on C may differ.

The remaining list $T_D$ is uniform on an affine set of codimension
$$
 c\le1024\delta_b+d .
$$
Indeed projection to the touched native groups costs no more than the full deficiency. Given $T_C$ the remaining deficiency can only decrease, and fixing the two lists costs at most d. On each $T_D$ fiber the affine part of the phase averages to zero or to an affine phase in $T_D$, by lifting linearly. The non-affine part is now a sum of eleven-digit terms on individual words, with coefficients supplied by the transposed L1 masks on $\gamma$. All coefficients outside complete positions are zero. The suffix and other fixed inputs add only constants here.

## Eliminating the affine conditions

In an affine distribution of codimension c solve for c pivot words as affine functions of the free words. Choose $t\le c$ more free words on which the variations of those pivot values have full image rank t. Write x for these t words and y for the remaining ones. The pivot values can be written as $p_0+L(x+By)$ for fixed linear maps L and B. Include the affine phase by adding its linear coefficients to individual words. Then the factors involving x and the pivot values give
$$
 \mathbb E_x G(x)H(x+By)
$$
with both G and H of modulus one. Their normalized Fourier coefficients have squared masses one. The coefficient products in this last average therefore have absolute sum at most one. It suffices to bound the remaining independent y-word average for any linear tilt on y, by [TiltPivots.absorb](../pool/modules/TiltPivots.lean). This drops at most $2c$ words. The omitted indices can be fixed using just the linear parts, independently of v and of the second-list answers.

For a centered field word u with its eleven balanced radix-eight digits $d_l(u)$ and arbitrary real frequencies,
$$
 \left|\mathbb E_u \exp\left(2\pi\mathrm{i}
       \big(ku+\textstyle\sum_{l=0}^{10}\theta_l d_l(u)\big)\right)\right|
 \le \prod_{l=0}^9 W(\theta_{l+1}-8\theta_l),\qquad
 W(x)=1-\frac{19}{200}\sin^2(\pi x).                       \tag{2}
$$
Here are the details at the upper digit. The [adjacent pair inequality](../../columnlaw/eqweights/eqweights.md#2-the-word-multiplier) gives factors $1-(7/54)\sin^2$ for the differences within any rectangle of free lower digits. The linear frequency k cancels. The three complete rectangles with top digit $-1,0,1$ together have mass $p=3\cdot8^{10}/q$. On their union all ten factors apply. Indeed the last digit supplies $|1+2\cos(2\pi x)|/3$ in place of the second factor of the last pair. At distance at least $1/8$ from an integer it is at most $(1+\sqrt2)/3<1-7/54$. Closer to an integer, taking the centered representative, the sine product in the cited proof with width three gives $\exp(-4\pi^2x^2/3)$ as an upper bound. This is at most the Gaussian bound $\exp(-7\pi^2x^2/6)$ needed for the second factor. Seven further disjoint rectangles of nine free lower digits have combined mass $p'=7\cdot8^9/q$. Use their first eight factors and bound all other words by one.

Compare the resulting mixture to the product on the right of (2). Both sides are affine separately in the ten squared sines. If i of the first eight and j of the last two are one at a vertex, the check is
$$
 (1-19/200)^{i+j}\ge
 p(1-7/54)^{i+j}+p'(1-7/54)^i+1-p-p'.
$$
All 27 cases and the following exact mean are checked in [ledger.py](ledger.py). Since $q>44$, taking the constant term gives
$$
 \mathbb E_{t\in F} W(t/q)^{44}
 =\sum_{i=0}^{44}\binom{44}{i}(-19/200)^i\binom{2i}{i}/4^i < 2^{-7/4}.
$$

## Counting independent adjacent differences

There are 44 S1 rows carrying the local native groups. The groups of different rows are disjoint. In each row the coefficients of the native digit phases are the mask transpose applied to the vector of $\gamma_j$ on complete positions, zero elsewhere. The vector space G of these coefficients has dimension g in each row. Multiplication by a short nonzero mask is invertible in the big ring, and it preserves the chosen class. Its transpose commutes with the big negacyclic shift, since it is a linear combination of inverse shifts.

First use all native words. In the kernel of the ten adjacent differences on one word the coefficients form a string $t_l=8^l t_0$ in F. If any layer is missing, one of them is zero, forcing all to vanish. Thus only groups having all eleven layers in complete positions contribute to the kernel. In a given row let H be this space of geometric strings. Each such group contributes 32 dimensions in D.

For a character on one component we can charge only **20** per complete group. Let S shift each complete position by 64 with negacyclic wrap. The space G is disjoint from SG. Before the mask transpose this follows from the ratio $\sigma$ between the consecutive halves of each small entry. A vector in the intersection has that ratio between every pair of consecutive 64-word chunks, including a final negative wrap. This gives zero because $\sigma^{32}=1$ and the characteristic is odd. Commutation and invertibility give the claim also after the transpose. The additional dimension in $H+SH$ is at most eight per complete group. For each native word offset below 192 the shift keeps all eleven entries in their original 256-word chunks and sends the geometric string to another such string in H. Only eight offsets of the chosen class lie in the last 64 positions of a chunk. Hence
$$
 2\dim(G\cap H)\le\dim(H+SH)\le40\cdot\#\{\text{complete groups in this row}\}
$$
by [ResidueRank.paired](../pool/modules/ResidueRank.lean).

Let h count complete groups across the 44 rows. Removing at most $2c$ words drops at most $20c$ scalar differences across all rows together. Let $g_s$ be the remaining rank in row s. We have
$$
 \sum_s g_s \ge 44g-\kappa h-20c,\qquad
 \kappa=32\ \text{for both components},\quad 20\ \text{for one}.         \tag{3}
$$
Choose a basis of the retained differences in each row, omitting other factors at most one. These linear functions of uniform v are jointly uniform **within that row**. Hölder with 44 equal exponents across the rows, then (2), bounds the squared bias by $2^{-7\sum_s g_s/176}$. This uses no independence between the rows. Taking the square root and averaging over all earlier fixed values gives
$$
 |\mathbb E f|\le2^{-e},\qquad
 e=\left\lfloor \frac7{352}(44g-\kappa h-20c)_+\right\rfloor .          \tag{4}
$$
The bias is for the whole extended comparison law before selecting proposals. The values in [ledger.log](ledger.log) substitute (1) and the displayed bound on c.

At $\delta_b=0$ each of the eight blocks without a B0 replacement even has total variation at most $2^{-81}$ from the uniform field grid, for one extended image. Indeed there are fewer than $2^{4096}$ characters on both components and fewer than $2^{2049}$ on just one. Parseval and Cauchy bound total variation by half the square root of $2^{4096-2e_{\rm both}}+2^{2049-2e_{\rm one}}$. For the later pricing step we need only the separate character bounds, also in blocks 6–9.
