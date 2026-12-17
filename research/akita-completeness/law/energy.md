# A second-moment bound for the selected score

[Construction and rank](rank.md) · [Gram calculation](moments.cpp) · [Rational bounds](bounds.py) · [Values](results.json)

Let $W$ be the sum of squared L3 response coefficients before decomposition, weighted $1,2,2,2$ repeatedly within each of 512 positions. For one proposal the same twelve signed negacyclic shifts of weight 31 act on all positions. This calculation never factors the response across positions. The first-pass conditions are $-528\le z_i\le495$ at every coordinate, with up to 4,096 independent ideal tuples at a fixed S3.

## Reference law

Compare the upper five A2 rows in [the two families](rank.md) to independent logical digits on $[-8,7]$, retaining identical copies wherever required. The density bound is
$$
 \delta=(2^{32}/q)^s\le q/(q-99s),\qquad s=128\cdot5\cdot(24\text{ or }25).
$$
This follows by injectivity and Bernoulli's inequality. Extend the first compression bits arbitrarily on the unused strings, before the L3 challenge is sampled. Their dependence on the live strings is unrestricted here. All other sources are fixed. There are 1,000 high digit vectors counting multiplicities. In the repeated case 40 pairs are identical, each used in two different S3 rows and positions.

For shift index $s=(b,k)$ let $X_s$ be row $b$ shifted by $k$ at each position, including the negacyclic signs and multiplying the coordinates by square roots of the output weights. Temporarily zero only the first F bits, row 11 at columns $J=[80,144)$. Stack columns as $X$. Write $X_s=v_s+A_s x$ with independent centered logical digits $x_i$ of variance $\sigma^2=85/4$. In $v_s$ use the logical mean $-1/2$. For $J_b$ the set of random positions of row $b$, $A_sA_s^\top$ is diagonal on those positions. A packing singleton contributes 1, a pair contributes 2, then apply the output weight. Hence its largest entry is at most 4, its trace per random position is 392 and its squared Frobenius norm per random position is 1,352. Repetitions occur only across rows 6 and 7. The other compression bits, including the D2-dependent first H bits, stay in the fixed part.

## Trace and sign fluctuation

Fix any legal support tuple $I$. In the actual matrix including the F bits, $W$ is a sign quadratic form. Its trace is the conditional mean over signs. Before restoring F, its mean over digits lies between
$$
 31\sum_b\big(2\sum_l e_{bl}-\max_l e_{bl}+392\sigma^2|J_b|\big)
 \quad\hbox{and}\quad
 31\sum_b\big(2\sum_l e_{bl}-\min_l e_{bl}+392\sigma^2|J_b|\big),
$$
where $e_{bl}$ is unweighted squared energy of the mean row on physical residue $l\bmod 4$. F adds at most $31\cdot64\cdot392$ to the trace and has disjoint support within its own row. Include this maximum in the upper value $h$. The code saves four times the mean energies to keep integer arithmetic.

For a fixed support, packed pair cross terms cancel exactly because their shifted weights agree. The centered trace fluctuation without F is a sum of independent squared-digit fluctuations of variance $1513/4$. The sum of squared coefficients per occurrence is bounded by $31^2\cdot1352$ by Cauchy–Schwarz across shifts. Each repeated pair costs at most twice its two individual squared coefficients. Thus the trace variance bound uses 1,080 occurrences in the repeated case, 1,000 otherwise.

Write $G=X^\top X$ before F. Distinct shifts in the same row have zero expected random inner product by the packing diagonal and the absence of fixed coordinates of a nonzero shift. Distinct rows with shared digits use them at different positions. Consequently $\mathbb E G_{st}=v_s^\top v_t$ off the diagonal. The centered linear and quadratic parts have zero covariance by symmetry. For $s=(b,k),t=(a,l)$ one has
$$
 \operatorname{Var} G_{st}\le
 4\sigma^2 f_{ab}\big(\|v_s[J_a]\|^2+\|v_t[J_b]\|^2\big)
 +2\sigma^4\cdot1352\,|J_a\cap J_b|.
$$
Here $f_{ab}=2$ for identical rows or the possible shared pair of rows 6 and 7, and 1 otherwise. For the linear part bound the two transposed maps by their squared operator bound 4. When their inputs are disjoint there is no mixed expectation. For the quadratic part expand the fourth moment using $\mathbb E x_i^4\le3\sigma^4$. This gives $2\sigma^4\|A_s^\top A_t\|_F^2$ as an upper bound, using symmetrization. The two diagonal packing matrices and Cauchy–Schwarz give the stated overlap factor. The variance bound also applies on the diagonal.

The [integer program](moments.cpp) sums the squared mean inner products over all ordered distinct shifts by relative shift and four weight phases. Its result uses twice the mean vectors and is divided by 16. The variance sum uses all pairs including the diagonal, with the exact average shift weight $7/4$. This gives $F$ bounding $\mathbb E\|\operatorname{offdiag}G\|_F^2$. On $J$ alone repeat the calculation to get $F_J$. Subtract only the deterministic expected diagonal in this second calculation. Then
$$
 \mathbb E\|X[J]\|_{\rm op}^2
 \le \max_s\mathbb E\|X_s[J]\|^2+\sqrt{F_J}=:L.
$$
In the code the mean-vector contribution in the first term uses maximum weight two.

Restoring F adds columns $B_t$ only to the 128 shifts of row 11, with squared norm at most $C=64\cdot392$. The old row 11 vanishes on $J$. The two rectangular cross terms and the square term occupy disjoint matrix regions. Even for F depending on the other rows, the expected squared off-diagonal perturbation is at most
$$
 B=2\cdot128 C L+128\cdot127 C^2.
$$
The total expected squared off-diagonal norm is at most $(\sqrt F+\sqrt B)^2$ by the triangle inequality in mean square.

The [colex calculation](bounds.py) enumerates optional and forced positions of each cylinder of the first $2^{98}$ supports. The maximum pair inclusion probability, including cross-row pairs, is below 0.060453. The off-diagonal sign variance is twice the sum of squared ordered off-diagonal entries on the support. It therefore costs at most $2p_{\max}(\sqrt F+\sqrt B)^2$ after averaging supports. This fluctuation is centered for every tape and support, even with F restored. It is uncorrelated with the centered trace fluctuation without F.

In sum $W\le h+X_0$ where $X_0$ has mean zero and second moment at most $v$, the sum of the two bounds. For the repeated and distinct cases respectively, $h$ is at most 936,637,193 and 938,109,321. The square roots of $v$ are at most 10,967,146 and 10,954,824. These are bounds on the comparison variable. The [one-sided second moment inequality](Transfer.lean) gives $\Pr(W>w)\le v/(v+(w-h)^2)$ in the reference law for $w>h$.

## Nonce selection on the same tape

For each physical position $j$ sum squared input energy across the twelve rows. At a given position the fresh vectors are independent, including in the repeated case. For $n_j$ fresh vectors the energy has a fixed part, an F contribution at most 224 if applicable, and a random part of mean $224\cdot21.5 n_j$, variance $416(1513/4)n_j$ and centered summands bounded above by 85. Bernstein's inequality with $u=16$ gives an upper allowance above the mean of $\sqrt{2u\operatorname{Var}}+2\cdot85u/3$. No allowance is needed for $n_j=0$. Round up to the next tabulated ceiling and union bound over 504 positions. There is no assumption of independence across positions.

Use the earlier [cubic hinge and cylinder argument](../joint/admission.md) at each ceiling. The [rational table](rejection.txt) is $10^9$ times the upward single-position price scaled by 512, with no truncation to one before summing. The histogram bounds one-proposal rejection by $r=0.232505$ or $0.236547$, respectively. For any per-proposal event the chance of selecting it at this witness is at most its one-proposal probability divided by $1-r$, by summing the first-hit probabilities. Exhaustion costs at most $r^{4096}$. Integrate before discarding the histogram indicator. A bound on the joint complement is
$$
 2^{-505}+\delta\left(504e^{-16}+2^{-4096}+
 \frac{v}{(1-r)(v+(w-h)^2)}\right).
$$
The code uses a positive Taylor lower bound for $e^{16}$. These charges include rank failure, exhausting L3 and selecting above the cutoff. No distributional assumption about a selected mask is used.
