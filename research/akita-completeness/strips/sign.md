# Opposite images in block 15

## Conditions

Use the [fixed root and ordinary query, ideal setup and one proposed draw](../planes/projection.md#experiment-and-notation). Choices of columns, bands, supports and weights are fixed before drawing the setup or masks. Let $F=\mathbb F_q$ with $q=2^{32}-99$, write $P_d=F[X]_{\le d}$, and set $P=P_{255}$. Products of subspaces mean the span of ordinary products. No polynomial reduction occurs inside a product test.

Choose an active column $k$ with $6k+5<256$. For each output row $a$ require two addresses in $H_a=64a+\{28,\ldots,35\}$ that are at least 32 and avoid the root support and all five possible early supports. The [sign checker](layout.py) uses constant root polynomials. The argument also permits polynomial rows satisfying the same tests over the two large CRT fields.

Use the [whole-image removal step](../defect/elimination.md#one-step) seven times, with one new direction and eight chunks each time. Thus for a failed output rank test, the eight B0 functionals $y_b$ define a map $y:F^8\to P_{510}^*$ vanishing on a fixed seven-dimensional space $W$, except with probability at most $7B(1,8)$. The steps can reuse the same uniform image. They are necessary implications tested before conditioning on a successful step.

Require a usable band $s$ between 59 and 127 whose eight root rows have the form $(v-w)R$. Here $v,w$ are disjoint nonempty indicator vectors, $v-w\in W$, $w\notin W$ and the row $R$ gives one uniform big image $Z=RU$ on the original tape. A nonzero short entry is sufficient. The band may be one of the seven used above. If $y$ kills $W$ then $f=y(v)=y(w)$ and each $y_b$ is a scalar multiple of $f$. It is enough to bound what survives in $f$.

For each of the eight chunks of $Z$ use its first ten digit planes in increasing order. Write $R_i$ for the polynomial of digit sums $D_\ell(Z_c)+D_\ell(-Z_c)$ and $E_i$ for the corresponding digit plane of the fixed opening, with $i=10c+\ell$. The original projected equations imply
$$
       f(R_i z)+d(E_i z)=0\qquad (0\le i<80,\ z\in P).             \tag{1}
$$
Here $d$ is the shared ordinary D0 functional. The digit sum is usually zero. For example, a centered word whose eleven digits lie in $[-3,3]$ has zero residual. Reconstructing the word from these sums would lose too much probability.

## The joint law of the carries

For each word let $x_\ell,y_\ell$ be the balanced radix-eight digits of the centered word and its negative. The centered representatives add to zero since $q$ is odd. Starting from $c_0=0$, the relation is
$$
        x_\ell+y_\ell = c_\ell - 8c_{\ell+1},
        \qquad c_{\ell+1}=\mathbf 1\{x_\ell<c_\ell-3\}.
$$
Indeed $x_\ell+y_\ell\equiv c_\ell\bmod8$ by removing the previous digits. Only the given value is consistent with $-4\le y_\ell\le3$. This also proves inductively that each carry is zero or one. The top carry vanishes.

Compare the low ten digits of all 2,048 words with the grid of independent uniform digits in $[-4,3]$. Each low-digit string specifies one residue modulo $8^{10}=2^{30}$. At most four centered representatives have that residue. The entire comparison thus costs $(2^{32}/q)^{2048}$ **once**. On the grid, expose one chunk at a time and its planes in order. Conditional on all previous digits the next plane has independent coordinates. The new carry has probability $1/8$ or $2/8$ according to its predecessor. Every value of a residual coordinate has conditional probability at most $7/8$.

Consequently membership in an affine subspace of $F^{256}$ of dimension at most $d$ costs at most $(7/8)^{256-d}$. Fix at most $d$ distinguishing coordinates. Once fixed, all other residuals must take prescribed values. [signDigit, signCounts, determinedWithTag and biasedGrid](Strips.lean) check the recurrence, counts and the finite encoding behind this estimate. The encoding stores the full digit in the selected positions and its index modulo seven elsewhere. The carry separates the two colliding indices 0 and 7.

## Removing the fixed openings

Process the 80 polynomials $E_i$ in order. At step $i$ insert
$E_i,XE_i,\ldots,X^7 E_i$ into the span of the previously retained polynomials. Stop at the first dependence for this index. If all eight insertions increase rank, pass on to the next index. At most $\lfloor263/8\rfloor=32$ indices can do this because the space is $P_{262}$. For each of at least 48 other indices we have a relation
$$
      \sum_{j\le i} A_{ij}E_j=0,\qquad A_{ij}\in P_7,\quad A_{ii}\ne0 .
$$
The leading coefficient at the stopped shift is one. These choices depend only on the fixed opening polynomials. Use the first 48 resulting polynomials $H_i=\sum_{j\le i}A_{ij}R_j$, keeping their chronological order. Substituting $A_{ij}z$ into (1) and summing yields $f(H_i z)=0$ for every $z\in P_{248}$. See [killOpening and room](Strips.lean).

At the moment this residual plane is drawn, $H_i$ is a known translate of the injective map $R_i\mapsto A_{ii}R_i$. Therefore a test $H_i\in V$ with a previously determined subspace $V$ of dimension $d\le256$ has conditional probability at most $(7/8)^{256-d}$. [conditionalSpace](Strips.lean) checks the dimension inequality. Having fixed all the $E_j$ ahead of time is essential. We make no independence claim about different $H_i$.

## Why only 55 dimensions can survive

Let $L$ be the span of the 48 polynomials. Suppose $\dim L\ge15$. The [Lean theorem alternatives](Strips.lean) proves that at least one of the following holds.

1. $\dim(LP_{248})\ge511$. In that case it is all of $P_{510}$.
2. Some nonzero polynomial $g$ satisfies $gP_{455}\subseteq LP_{248}$. In that case $\deg g\le55$.
3. For some nonzero polynomial $g$, every $H_i$ belongs to $gP_{206}$.

Here is the argument. Grow a nonzero finite-dimensional space $V$ by replacing it with $V+XV$. Its dimension increases because the product by $X$ of a maximal-degree polynomial has higher degree. If growth is exactly one, $V$ consists of a single polynomial times all polynomials up to some degree. Indeed $V'=V\cap\{z:Xz\in V\}$ has dimension $\dim V-1$. When $\dim V>1$, $V'+XV'=V$ by strict growth and inclusion. Induct on dimension starting from a line. Once such a space occurs all subsequent spaces retain the same form.

After 248 steps, growth by at least two every time gives dimension at least $15+2\cdot248=511$. Otherwise the space has the form $gP_n$. For $n\ge455$ this implies the second alternative. For $n\le454$, both $H_i$ and $X^{248}H_i$ belong to $gP_n$, forcing $H_i\in gP_{206}$. [strictGrowth, minimalGrowth, iterated, multiple, containsMultiple and shifted](Strips.lean) establish these steps.

Write $p=7/8$. Bound the exceptions on the grid.

* If $\dim L<15$, at least three of the first 17 insertions occurred in the span of their predecessors while that span had dimension at most 14. The conditional bound at each such insertion gives probability at most $\binom{17}{3}p^{3\cdot242}$.
* All first three $H_i$ vanish with probability at most $p^{3\cdot256}$.
* Otherwise fix those three and select their first nonzero member. A monic $g$ in the third alternative must divide this fixed polynomial. There are at most $2^{262}$ monic divisors, since a factor of multiplicity $m$ gives $m+1\le2^m$ choices. Each of the remaining 45 polynomials must belong to the fixed 207-dimensional space $gP_{206}$. Charge $2^{262}p^{45\cdot49}$.

Multiplying the sum by the grid comparison gives less than $2^{-130}$ in the [exact calculation](bounds.py). This covers the event that neither of the first two alternatives holds. It does not include the earlier removal, anchor or selection costs.

## Two usable addresses per row

In the first alternative take $g=1$. In the second normalize $g$ to be monic. The functional $f$ annihilates $gP_{455}$. For every digit multiplier $D\in P$, the functional $z\mapsto f(Dz)$ annihilates $gP_{200}$ by ordinary multiplication. This subspace of $P$ has dimension 201. The remaining list dimension is at most $256-201=55$, regardless of the unknown head multipliers. See [degreeBound, restriction and leakage](Strips.lean). All eight B0 contributions on one piece sum to a functional in that same space.

Fixing two usable addresses gives 16 pieces. The D0 list contributes at most 511 parameters. The combined dimension is at most $511+16\cdot55=1391$. The monic polynomial has fewer than $q^{56}$ possibilities. Union bound over these even when the image providing the carries is dependent on the early readout $Y=T_1[0]$. On a passing L0 proposal the anchor exception costs at most $2^{-128}$ and otherwise $Y$ is uniform before any other observations, as in [the anchor proof](../fifteen/argument.md#root-conditions-that-suffice).

For each row the [packed list count](../planes/projection.md#projecting-before-conditioning) therefore costs at most
$$
   q^{56}q^{-512}\left(q^{128}16^{1391}+2q^{64}256^{1391}\right)<2^{-1400}.
$$
With one address this bound exceeds one. With two, the total exception before transferring to the first-passing law is bounded by $2^{-128}+7B(1,8)$ plus the sign event and the ten row costs. Inserting these terms in the [block transfer](../defect/head.md#probability-transfer) gives $\Pr[J\land E_{136}>5{,}958{,}000]<2^{-89}$. This is a joint estimate for reaching L3 and exceeding the designated energy threshold.
