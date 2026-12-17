# How often a response uses more than one digit

## One proposed L0 draw

Fix the root before setup. For any digit column $k$ write the integer response
$$
 Z=\sum_i m_i M_{ik}\quad\text{in }\mathbb Z[X]/(X^{2048}+1).
$$
The [scheduled masks](../mixed/argument.md#reading-a-mask-from-low-bits) embed by $X\mapsto X^{32}$. Condition on all their positions. The 31 coefficients of magnitude one and ten of magnitude two in each mask have independent fair signs by the [unfiltered stream rule](../refs/stream.rs#L10). Even the worst integer sum is bounded by $1024\cdot51\cdot64<q/2$. The six digits on a passing L0 draw represent this actual integer response.

Let $\ell\in\{0,\ldots,5\}$, $s=8^\ell$. A passing response that vanishes outside plane $\ell$ belongs coefficientwise to
$$
                       s\{-4,-3,-2,-1,0,1,2,3\}.             \tag{1}
$$
The bounds below apply to this event jointly with a pass and need **no setup support assumption**. In particular, for $\ell=0$ the first line applies to any column containing 715 or more arbitrary nonzero root polynomials. The counts concern contributors to this specific column. Select the indicated number before sampling and freeze all signs outside them.

| Sufficient input on the selected rows | Row count for $2^{-21}$ | Stronger count and bound |
|---|---:|---|
| Nonzero polynomials divisible coefficientwise by $s$ | 715 | 870 gives $2^{-32}$ |
| On one fixed stride, nonzero subsequences divisible coefficientwise by $s$ | 98 | 722 gives $2^{-80}$ and 1,024 gives $2^{-90}$ |
| On one fixed stride, exactly one nonzero coefficient of magnitude at least $s$ per selected row | 17 | 152 gives $2^{-80}$ |

A stride means all indices $h+32j$ with $h$ fixed and $0\le j<64$. Every other stride can be arbitrary in the last two lines. Divisibility in the first two lines is automatic for plane zero. The bounds hold for each fixed realization of the positions, so they continue to hold upon averaging. The [checks](activation.py) use exact integers. A threshold here describes a sufficient test.

## A sum of signs supported on independent sets of vectors

Each selected sign multiplies a fixed integer vector. Consider $t$ disjoint groups of $d$ vectors, with each group linearly independent over the rationals. The groups need not have the same span. Take $t$ even and at most 1,024. Fix all other signs. The probability of any particular integer sum is at most
$$
                         p_t^d,\qquad p_t=2^{-t}\binom{t}{t/2}.       \tag{2}
$$

Here the entries of each vector have magnitude at most 128, and the ambient dimension is at most 2,048. To see (2), use the finite additive group of coefficient vectors modulo $q$. For group $j$ let $\phi_j$ be the normalized characteristic function of its signed sum, evaluated on the characters of that group of coefficient vectors. For an individual character, independence gives a product across the $t$ groups. Averaging the character of a vector over frequencies gives one for the zero vector and zero otherwise, by the finite geometric sum in each coordinate. Thus the point mass modulo $q$ is bounded by
$$
 \mathbb E_\xi\prod_j|\phi_j(\xi)|
 \le \frac{1}{t}\sum_j \mathbb E_\xi|\phi_j(\xi)|^t.
$$
The inequality is AM–GM. [geometricStep, productMoment and characterBound](Concentration.lean) check the analytic aggregation. The characteristic functions are real by symmetry. For even $t$, the moment on the right is the probability that $t$ independent copies of group $j$ sum to zero modulo $q$. The integer sum has magnitude at most $td\cdot128\le 1024\cdot2048\cdot128<q$ per coordinate, so no nonzero multiple can occur. By rational independence every one of the $d$ sign sums must balance. This gives (2). An exact integer atom is contained in its modular atom.

If the vectors are divisible by $s$, all possible values at each coordinate have the same residue modulo $2s$. At most four values in (1) survive. If the chosen vectors span dimension $d$, choose $d$ pivot coordinates that identify the sum on its affine span. At most $4^d$ targets remain, hence a bound $(4p_t)^d$. If we use groups of dimension 41 in a larger ambient space of dimension 64, we may instead use the coarser $4^{64}p_t^{41}$.

## Why there are 41 independent directions per row

The response at a nonzero column entry $x$ has 41 sign directions, the 41 distinct shifts of $x$ by the supported mask monomials, each with its prescribed nonzero weight. Multiplication by $x$ is injective over $\mathbb Q[X]/(X^{2048}+1)$, since translation by 1 gives an Eisenstein polynomial at 2. Hence these 41 directions are independent. On a single stride the same argument applies to the nonzero subsequence in $\mathbb Q[X]/(X^{64}+1)$. Negacyclic wrapping stays in that stride. This proves the second line by using one group per row in (2), with $d=41$. The power of four there is 64.

## Arbitrary polynomial entries

For $n$ selected rows use the linear matroid on the $41n$ **labeled** vectors over $\mathbb Q$. Equal vectors at different sites still label different independent signs. For every subset $E$ of rank $d$, $|E|\le nd$ by independence within each row.

We use the [matroid packing theorem of Edmonds, Theorem 1.2](https://dwest.web.illinois.edu/pubs/matrunc.pdf#page=2). A rank-$d$ restriction $E$ has $t$ pairwise disjoint bases if every subset $F$ of smaller rank satisfies
$$
                    |E|-|F|\ \ge\ t(d-\operatorname{rank} F).
$$
The ground set is finite and its independent sets are ordinary linearly independent subfamilies. If the theorem supplies these bases, freeze all other signs. They meet the hypotheses of (2) with common span of dimension $d$.

For target $2^{-b}$, let $c_j$ be the least even $t<n$ with $(4p_t)^j\le2^{-b}$, taking $n$ if there is no such $t$. Put $c_0=n$. The costs decrease weakly with $j$. Suppose no restriction yields the required estimate by this test. Then every restriction of rank $d$ satisfies
$$
                        |E|\le\sum_{j=1}^{d}c_j.                     \tag{3}
$$
Use induction on $d$. When $c_d=n$ this is the row bound. Otherwise the packing theorem gives a subset $F$ of rank $r<d$ with $|E|-|F|<c_d(d-r)$. Apply the induction hypothesis to $F$ and use $c_j\ge c_d$ between $r+1$ and $d$. [prefixStep and capacity](Concentration.lean) check this implication with an even weaker non-strict deficit inequality. The application of the packing theorem itself is in this written argument.

For $n=715$, $b=21$, rank is at most 2,048. The [31 groups of equal costs](ranks.tsv) sum to 29,314, whereas there are $41\cdot715=29315$ signs. This contradicts (3). The [Lean sum](Concentration.lean) checks the numerical margin, and the [second checker](independent.py) reconstructs all 2,048 costs from $p_t=p_{t-2}(t-1)/t$. At 714 the contradiction does not follow. For $n=870$ and $b=32$ the corresponding counts are 35,648 versus 35,670. The set of bases may depend on the mask positions but is chosen before revealing the signs.

## A single monomial on a common stride

On this stride each selected row contributes 41 signed terms at distinct coordinates. Different output coordinates use disjoint signs. Reverse signs when needed so each term has positive magnitude at least $s$. At a coordinate with $m$ signs, identify an assignment with the subset of positive signs. A strict inclusion increases the sum by at least $2s$. Along a maximal chain at most four subsets can therefore land in the interval $[-4s,3s]$. This adapts the chain argument in [Tight Constants in Talagrand's Boolean Convolution Inequality, Lemma 5.3](https://eprint.iacr.org/2026/2032).

A uniformly permuted chain visits each subset of size $j$ with probability $1/\binom mj$. The sum of the admissible fractions over the $m+1$ levels is at most four. The number of admissible subsets is thus bounded by the sum $C_m$ of the four largest binomial coefficients, taking all levels when fewer exist. This argument allows different magnitudes and a fixed additive offset from other rows.

Set $u=41n-3\cdot64$. For $(n,b)=(17,21)$ and $(152,80)$ the [slope check](activation.py) verifies
$$
         (C_m/2^m)^u\le 2^{-b(m-3)_+},\qquad 0\le m\le n .
$$
Across 64 coordinates $\sum_j m_j=41n$, so $\sum_j(m_j-3)_+\ge u$. Multiply the conditional coordinate bounds using the disjoint signs. This gives $2^{-b}$ as claimed. See [fourPerChain and signCount](Concentration.lean).

## Applying the result to block 15

Use the [full strip condition](readouts.md#arbitrarily-many-active-rows). Suppose $C_k\cap A=\{6k+\ell-256r\}$. The only way those six slots can fail to give a nonzero entry outside $A$ is (1). Thus on the complement of the activation exception the whole earlier image is uniform given $T_0$, with the projected count of [the arbitrary-row calculation](readouts.md#arbitrarily-many-active-rows). A basic example has $k=0$, $A=\{0\}$, and 715 arbitrary nonzero entries. It is rank deficient, has no spanning tail, and all earlier products can read the same setup.

If $b$ is the applicable exponent, the comparison after the L0–L2 searches adds at most
$$
 1.009\left(2^{-b}+10\cdot 2^{-16462}\right).
$$
Even $b=21$ adds less than 482 parts per billion. The previous [block 15 loss allowances](../fifteen/argument.md#cost-at-the-original-parameters) already have this rounding room. The largest totals in parts per million are below $61+2.417060+0.482<64$ and $110+3.294148+0.482<114$. For these certified roots, block 15 therefore leaves 20 general losses or five losses under the special partitions. All other terms, including the residual score, remain.

At $b=21,32,80$ the joint probability of reaching L3 and exceeding 5,958,000 on the 136 designated images is below $2^{-20},2^{-31},2^{-79}$ respectively. These include the earlier 126-image bound and the uniform block moment. See [the exact transfer](activation.log). The sign calculation alone does not control the later response law after a successful L3 search.
