# Sums of signed prefixes modulo a small module

All probabilities below refer to the [honest proposal](../box/masks.md). For the first t positions of an L1 mask, expose its suffix from t onwards, with all signs there. In colex order each fixed suffix is a consecutive interval of supports. If the remaining weight is k, a complete interval gives a uniform k-subset of the t positions, with fresh independent signs. At most one interval is incomplete. In [the count](mask_atoms.py) subtract complete colex blocks from $2^{98}$ in descending position order. At position i and remaining weight r the block with i unused has $\binom ir$ supports, including $\binom tk\binom{i-t}{r-k}$ of prefix weight k. If the remaining count covers this block, subtract it, set the position to occupied on the remaining branch and decrement r. Otherwise continue with the position unused. The final remainder is discarded even if complete. Write $C_{t,k}$ for the complete counts and $I_t$ for the discarded count. This procedure gives the [logged counts](mask_atoms.log).

## An affine subspace over the base field

Let $\mu_{n,t,k}$ be the distribution in $F^t$ of the sum of n independent signed k-subsets. Here $F=\mathbb F_q$, $q=2^{32}-99$, $n=42$ or 84. Each affine subspace of codimension at least $\ell$ has probability at most $A(n,t,k,\ell)$ below. Choose $\ell$ pivot coordinates determined by the other coordinates. For $0\le h\le20$ use two parts of the sample.

* On the first $n-h$ draws expose the supports and the nonpivot signs. Conditional on the last h draws, each pivot sum from these first draws must take one specified value. At a pivot used N times this costs at most $b_N=2^{-N}\binom N{\lfloor N/2\rfloor}$. Signs at distinct pivots are independent given the supports.
* On the last h draws first expose the nonpivot entries only. Each full target value modulo q has at most one representative in $[-n,n]$. Thus the counts in the last h draws at the pivots must have prescribed parities, since signs are odd. The prescribed parities use only these exposed data, including the first supports. A missing representative gives probability zero.

For the second requirement, if a draw uses j pivot positions its pivot set is a uniform j-subset. For a character on the parity group supported on w pivots, its conditional mean has numerator $\sum_i(-1)^i\binom wi\binom{\ell-w}{j-i}$ and denominator $\binom\ell j$. Take absolute values before averaging over j. With out-of-range binomials zero put
$$
 a_w=\binom tk^{-1}\sum_j\binom{t-\ell}{k-j}
       \left|\sum_i(-1)^i\binom wi\binom{\ell-w}{j-i}\right|.
$$
By Fourier inversion on the parity group and independence of the h draws the averaged cost is at most $2^{-\ell}\sum_w\binom\ell w a_w^h$, uniformly in the first supports. The bound for $h=0$ is one.

The expectation of the product of the first costs is at most the product of the marginal expectations. Indeed $b_N$ is nonincreasing. Condition on the sequence of independent membership bits of one pivot in the first draws. Its own cost decreases in those bits. The conditional expectation of the product of the other costs increases, by taking a random ordering of the remaining positions independently per draw and using one fewer when the pivot is included. Oppositely monotone functions on independent bits have nonpositive covariance. This follows for one bit by multiplying opposite increments, and in higher dimension by conditioning on one bit and applying induction to the remaining ones. Remove the chosen pivot's cost and repeat with the other marginal costs in the original law. Thus for $N\sim\operatorname{Bin}(n-h,k/t)$ use
$$
 A(n,t,k,\ell)=\min_{0\le h\le20}
 \left(2^{-\ell}\sum_{w=0}^{\ell}\binom\ell w a_w^h\right)
             (\mathbb E b_N)^\ell .
$$

## A uniform estimate for the observed digit maps

Use $R=F[X]/X^{16}$. In each of rows 66 through 107 use the map $B_r:F^t\to R^{246}$ of [the reversed product](rank.md#the-reversed-product). The ten discarded slots can be any of the four specified sets. On the eleven chosen slots the map is identical for all four choices. For integers $0\le g\le10$ and $g<b\le t\le31$ let
$$
 E(g,b)=2\binom{11}g\,2^{-16(3(11-g)-1)(b-g)} .
$$
For **fixed independent vectors** $x_1,\ldots,x_b$ over F, [the column count](slots.md) bounds by $E(g,b)$ the raw probability that the rows of the matrix of the eleven-slot images generate a module needing at most g generators. This concerns just the product of the chosen label.

Draw b samples independently from $\mu_{n,t,k}$ independently of that product. The expected conditional probability of simultaneous linear independence and the matrix event above is at most $E(g,b)$. Exclude product values for which this conditional probability exceeds $2^{50}E(g,b)$. This costs at most $2^{-50}$ for each test. Use all rows, all requested $(t,g,n)$ in [CONFIG](mask_atoms.py), all k and all such b. No independence between tests is needed.

On the surviving products, for these same parameters, choose **any** submodule $\Gamma$ of $R^{246}$ generated by at most g elements. For $\theta=\Pr_{\mu}[B_r(x)\in\Gamma]$, the probability of b independent successes with linearly independent samples is at least
$$
 (\theta-A(n,t,k,t-b+1))_+^b .
$$
Indeed at each step the span of all earlier samples has codimension at least $t-b+1$. These successes force the matrix event since projection and taking a submodule cannot increase the generator bound [over R](slots.md#generators-and-pivots). Consequently
$$
 \theta\le P(n,t,k,g)=\min\left(1,\min_{g<b\le t}
        A(n,t,k,t-b+1)+(2^{50}E(g,b))^{1/b}\right).
$$
The choice of the submodule is unrestricted after the common exclusion. There is no union over the possible submodules.

## Forty-two rows

Fix a surviving transcript before the fresh masks. On complete suffix intervals with weights $k_r$ consider the sum of $B_r$ applied to the prefixes. For one draw per row set $a=1$. For differences of two independent prefixes per row with the same suffix set $a=2$. For a fixed coset of $\Gamma$, invert characters on the additive quotient by $\Gamma$. Write $\phi_r$ for the characteristic function of the image of one prefix on this quotient. The mass in the coset is at most the average of $\prod_r|\phi_r|^a$. Hölder with exponent 42 bounds this by the product of the 42nd roots of the averages of $|\phi_r|^{42a}$. Symmetry and evenness make each such average exactly the mass in $\Gamma$ after summing $42a$ independent copies from that row. By the preceding paragraph the product is bounded uniformly by $\prod_r P(42a,t,k_r,g)^{1/42}$.

Averaging over independent suffixes bounds the raw mass on complete intervals by
$$
 \mathcal R(t,g,a)=\left(\sum_k
        \frac{C_{t,k}}{2^{98}}P(42a,t,k,g)^{1/42}\right)^{42}.
$$
The coset and module can depend on the suffixes and all earlier data. For the one-draw estimate used on a second prefix they may also depend on the entire first mask, which is fixed before drawing that prefix. The difference estimate uses a module fixed **before both prefixes**. The [implementation](mask_atoms.py) rounds each root up to units of $2^{-100}$ and the final risk up to units of $2^{-80}$.
