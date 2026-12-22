# Sixth moments at every fixed honest L2 prefix

Use the [locked statement](../Statement.lean) and the [original probability space](../law.md). Paths to prior results are relative to the research directory.

## Scope and quantitative conclusions

Fix any admitted request and ordinary query before the shared ideal setup. Fix any reached L2 prefix, including that setup. Take one raw prospective L2 mask draw as in [historymass/README.md](../../historymass/README.md), [powers/argument.md](../../powers/argument.md) and [refs/stream.rs](../../refs/stream.rs). The 30 masks use disjoint fresh candidate bits. In each mask the 31 signs are independent fair bits given the first-$2^{98}$ colex support of size 31 in 128 positions. Retain the same masks across every channel and column. All moment calculations include failures. There is no selection or conditioning on acceptance.

Use [mixedcost/README.md](../../mixedcost/README.md) at $c=5/258048$. The full high quadratic $c(Q-\mathbb E Q)=Z+J$ splits into the off-diagonal and centered diagonal. Write $Z=\sum_{i<j} e_{ij}m_i m_j$, $L=\sum_{i<j}e_{ij}^2$ and $a=\sqrt L/4$. All bounds on $Z$ hold for **every real symmetric zero-diagonal edge array preserved by simultaneous four-site signed rotation**. This includes either edge restriction in [carriedcost/README.md](../../carriedcost/README.md). The diagonal estimates use the physical packing bounds. If $L=0$ the edge form vanishes.

| $n$ | $\lvert\mathbb E Z^n\rvert/a^n$ at most | $\lVert Z\rVert_n/a$ at most for even $n$ | $\lVert J\rVert_n$ at most for even $n$ |
|---:|---:|---:|---:|
| 2 | 0.960686 | 0.98015 | 1.84961 |
| 3 | 1.88333 | | |
| 4 | 8.3071 | 1.69771 | 2.43396 |
| 5 | 39.946 | | |
| 6 | 235.232 | **2.48456** | **2.9040266** |

The odd entries bound signed expectations only. Since $Z$ has conditional mean zero given the supports, $\mathbb E ZJ^k=0$ for all $k\ge0$. The sixth norm of the combined high form is at most $2.48456a+2.9040266$. For the old and remaining edge forms of [carriedcost/README.md](../../carriedcost/README.md) take $a\le kR_o$ and $a\le k\sqrt{(2U_o+U_n)Z_n}$ respectively, with its $k=601/4300800$. The full $J$ here is its $I$, distinct from its low parity correction. No claim uses an enlarged support law.

For example [mixedcost/README.md](../../mixedcost/README.md) gives $H\le h+Z+J$ on a pass with $h=565+0.001055U$. At each prefix and every $t>0$,
$$
 \Pr_m[\mathrm{pass},H>h+t]\le
 \min\{1,((2.48456a+2.9040266)/t)^6\}.
$$
The original $D$ of [residualrank/response.md](../../residualrank/response.md) also satisfies the following stronger sufficient test, with the **same** hypotheses and event $E$ as [fourword/residual/envelope.md](../../fourword/residual/envelope.md),
$$
 10^9\mathbb E[1_{R_2}D]\le
 3+12415777081\,\Pr_{\rm raw}[E,\max_j(L_j+M_j)>17029].
$$
With deterministic input caps and the four-word opening comparison alone use 16616. These improve 16971 and 16496. The new thresholds do not change the prover. The probability of this raw event, the full response target, and the other two terms of the 100309 ppb diagnostic remain open.

## Pairings with the actual colex probabilities

Write $E$ in this section for the edge matrix. Normalize $A=E/\sqrt{2L}$, so $\|A\|_F=1$ and $Z/a=2\sqrt2\,m^\top A m$. The support vector $m$ has entries $0,\pm1$. Expand a power $n\in\{2,\dots,6\}$. Only assignments in which every actual site occurs an even number of times survive the sign expectation. Pair the $2n$ labelled endpoints in all possible ways. For a site occurring $2h$ times, divide by $(2h-1)!!$ to compensate for its number of pairings. A pair within one edge vanishes by the zero diagonal. Each remaining pairing forms a union of cycles on the $n$ paired slots, allowing length two. If the lengths are $C$ with $b_k$ cycles of length $k$, the pairing count is
$$
 P(C)=\frac{n!}{\prod_k b_k!}\prod_{k\in C}\frac{2^{k-1}}{k}.
$$
Indeed, group the labelled edges by components, cyclically order and orient their endpoints, and divide by reversal. For length two there are exactly two endpoint matchings.

The contribution of cycle type $C$ to the normalized moment is $P(C)2^{-n/2}$ times the sum over assignments of the $n$ slots to actual sites of
$$
 \left(\prod_{ij\in C} A_{v_i v_j}\right)
 \frac{4^n\prod_b p(D_b)}{\prod_u (2h_u-1)!!}.
$$
Here $D_b$ is the set of distinct required positions in block $b$, $p(D)$ is their exact inclusion probability, and $h_u$ counts slots at the same actual site $u$. This is an exact Rademacher expansion. The Gaussian pairing idea in `sources.md` motivates the organization.

### The finite comparison for distinct positions

Let $u_d=p(\{0,\ldots,d-1\})$. The exchange argument of [powers/argument.md](../../powers/argument.md) replaces any required position by a smaller unused one without decreasing $p$. Thus $0\le p(D)/u_d\le1$. Use the exact colex decomposition into uniform free $k$-sets on $[0,N)$ with forced positions outside. Starting with remainder $2^{98}$ and $k=31$, take the largest $N$ with $\binom Nk$ no larger than the remainder. Subtract that size, force $N$ in subsequent layers and decrement $k$. A layer contributes $\binom{N-j}{k-j}$ favorable cases if all required positions outside $[0,N)$ are forced and $j$ required positions are inside. A negative lower binomial index contributes zero.

For $d=1,\ldots,6$, put $x_d(i)=1$ for $i<114$ and $x_d(i)=p(\{0,\ldots,d-2,i\})/u_d$ otherwise. The initial segment for $d=1$ is empty. Every weight is in $[0,1]$. The exact enumeration in [colex.py](colex.py) verifies
$$
 \frac1{32}\sum_{i\equiv r\bmod 4}x_d(i)^2\le\mu=0.99317
$$
and supplies nonnegative $\epsilon_d,b_d(i,j)$ with
$$
 \left|p(D)/u_d-\prod_{i\in D}x_d(i)\right|
 \le\epsilon_d+\sum_{\{i,j\}\subset D} b_d(i,j).
 \tag{1}
$$
The prices $b_d$ vanish unless both sites are at least 114. For each subset of the last 14 sites, the exchange comparison puts the remaining sites first or last among the lower 114 to get both endpoints. First choose $\epsilon_d$ to cover zero or one high site. Visit all larger subsets in increasing size and spread any uncovered error equally across their pairs. This never reduces an earlier fee. Let $B_d(=)$ and $B_d(\ne)$ denote the maximum sum of these prices over **ordered** pairs at prescribed equal or distinct residues, respectively. Each unordered price is available in both orientations. The code computes these maxima in `pair_price`.

### Using the rotation and keeping the signs

A label is the pair consisting of the block and the residue modulo four. Each label has 32 sites. Split $A$ into $32\times32$ submatrices at label pairs. Let $F_{\ell k}$ be their Frobenius norms, so $F$ is symmetric, nonnegative and has squared Frobenius norm one. For fixed slot labels take out $\prod_{ij\in C}F_{\ell_i\ell_j}$, skipping zero products. Every remaining matrix $T$ has Frobenius norm one, all row and column norms $1/\sqrt{32}$, and operator norm at most $1/\sqrt2$. In fact it commutes with the one-step negacyclic shift on the 32 sites. The 16-step shift is orthogonal and squares to $-I$. It commutes with $T^\top T$, so each of its eigenspaces has even dimension by pairing orthogonal unit vectors under this shift. This proves the singular value bound. The entrywise absolute matrices have operator norm at most one. These properties follow for the high Gram array because rotating all input columns by four rotates the outputs by four with the same wrap signs and preserves the weights. Removing the diagonal and any whole block-pair edge sets preserves the action. No invariance of the support law is used.

For fixed labels encode the equality partitions of blocks and labels as $r,l$ with $l$ refining $r$. Write $q_b$ for the number of slots in block $b$. Let $t$ range over equality partitions of actual sites refining $l$, with no adjacent identifications. Put $d_b$ equal to the number of distinct classes in block $b$, and $h_u$ equal to the size of class $u$. Define
$$
 w_t=4^n\frac{\prod_b u_{d_b}}{\prod_u(2h_u-1)!!},\qquad
 \delta_t=w_t-\sum_{s\text{ strictly refining }t}\delta_s .
$$
With $X(v)=\prod_i x_{q_{r_i}}(v_i)$, compare the support coefficient to $w_t X(v)$. The latter is a sum of $\delta_sX(v)$ over partitions $s$ that impose **only** the within-class equalities they specify. Other collisions are allowed. This follows by summing the recurrence for the exact partition $t$. The signed contraction for each such unrestricted term can therefore be bounded separately.

For the remaining error, at exact partition $t$, telescope products of numbers in $[0,1]$. Apply (1) to each block and replace each factor $x_{d_b}(i)$ by $x_{q_b}(i)^{h_u}$. All errors multiply $w_t$ and the **absolute** edge products. The first scalar cost is $\sum_b\epsilon_{d_b}$. For a class in block $b$ of size $h$ the replacement costs
$$
 D(q_b,d_b,h)=\max_r\frac1{32}\sum_{i\equiv r\bmod4}
 |x_{d_b}(i)-x_{q_b}(i)^h|.
$$
Indeed the absolute product and exact equality pattern are invariant under simultaneous rotation by four. Averaging just the single error over that action gives this estimate. Having bounded these costs, remove the inequalities between different classes while retaining their within-class equalities. The remaining pair costs in (1) are handled by fixing the two classes to specified sites and multiplying the uniform contraction bound for this fixation by $B_{d_b}(=)$ or $B_{d_b}(\ne)$ as appropriate. Summing over unordered pairs of classes of the same block covers all these terms.

### Contraction bounds used by the finite check

Mark every slot in a repeated class and every slot in a fixed class. The signed estimate is for the term weighted by $X$ and the unsigned estimate uses no site weights.

* For a cycle with no marked slot the unsigned cost is at most one by Frobenius Cauchy and submultiplicativity. In the signed case each matrix $Y=\operatorname{diag}(x_{q_b})T$ has squared operator norm at most $h=1/2$ and squared Frobenius norm at most $\mu=h+t$ with $t=\mu-h$. Write $f_j=h^j+t^j$. A product of $j\ge1$ such matrices has squared Frobenius norm at most $f_j$. For the step, let $V$ be the product of the remaining $j$ factors. In an eigenbasis of $VV^\top$, the diagonal entries $x_i$ of $Y^\top Y$ are between zero and $h$, with sum at most $h+t$. The eigenvalues $y_i$ of $VV^\top$ are between zero and $h^j$, with sum at most $f_j$. Thus $\|YV\|_F^2=\sum x_i y_i\le f_{j+1}$. The key inequality is $\sum(x_i-t)_+\le h-t$, using the cap for one positive term and the mass bound for two or more. This is `PooledCost.SixthEdge.product_step`. Split a cycle of length $k$ into two paths and apply Frobenius Cauchy to bound its trace by $\sqrt{f_{\lfloor k/2\rfloor}f_{\lceil k/2\rceil}}$.
* In cycles with marked slots, first sum over all unmarked internal vertices. For a segment of length $k\ge2$ between consecutive marks, each assigned pair of endpoints costs at most $2^{1-k/2}/32$ in the signed contraction and $1/32$ in the unsigned contraction. Use the first row and last column norms and bound the middle matrices by their operator norms. Internal diagonal factors are contractions. Drop weights at the marked slots after taking absolute values. A segment that returns to the same mark uses the same estimate.
* Retain direct edges of length one between marks. There are no loops. For each free marked class sum its site after holding every other unsummed site fixed. With $d$ remaining incident direct edges the cost is $32$, $1$ or $32^{-d/2}$ for $d=0$, $d=1$ or $d\ge2$. Use the absolute row sum, or Cauchy on two rows or columns and the entry cap on all other factors. Each direct edge between two fixed sites costs $32^{-1/2}$. Use the best of all possible elimination orders. In `direct_exponent` the exponent is recorded in units of $1/2$.

In `[cycles.py](cycles.py):score` the total $W_C(r,l)$ is the sum of $|\delta_t|$ times these signed costs, plus the error fees times $w_t$ and their unsigned costs, using the specified two fixed classes for each pair error. Exact fractions and rational upper square roots suffice.

### Combining cycle types

For any type $C$ one may use $\max W_C$, since summing all extracted products $\prod F_{\ell_i\ell_j}$ over labels gives $\prod_{k\in C}\operatorname{tr}(F^k)\le1$. This gives the entire bound for cycles with at least one odd component. For the sixth power the type $(3,3)$ costs at most $80\cdot0.443404$.

For the remaining types, all cycles have even length. List the slots consecutively around each cycle, and put
$$
 M(\ell)=F_{\ell_0\ell_1} F_{\ell_2\ell_3}\cdots F_{\ell_{n-2}\ell_{n-1}}.
$$
The extracted product is $M(\ell)M(\operatorname{rot}_C\ell)$ for the permutation that rotates each cycle one step. The coefficient $w_C(\ell)=P(C)2^{-n/2}W_C(r,l)$ is nonnegative and invariant under this permutation. This last property is checked on every pattern, including rounding. Applying $2xy\le x^2+y^2$ and reindexing, then using the same $M$ for all even types, gives the bound
$$
 \sum_{\ell}M(\ell)^2 \sum_{C\ {\rm even}} w_C(\ell).
$$
Permuting the pairs arbitrarily and reversing any of them preserves $M$. Thus the maximum over label tuples of the **averaged sum** of coefficients over these operations is an upper bound, since $\sum_\ell M(\ell)^2=1$. The checked general lemma is `PooledCost.SixthEdge.matching_bound`. Its index set is the full set of ordered label tuples. The symmetry checks only require their equality patterns. The averaging keeps all 48 operations even with repeated labels.

For $n=6$ there are 2449 possible nested equality patterns of blocks and labels before imposing actual site coincidences. Each block has at most four different labels. The even types $(6),(4,2),(2,2,2)$ have factors $480,180,15$. Their joint bound is below 199.759234. The odd-component contribution is below 35.472305. The sum is below $235.232 < 2.48456^6$. The same check with the appropriate types gives orders two through five. The bounds in [cycles.log](cycles.log) and [cycles.py](cycles.py) use the full rational quantities before printing.

### Calibration of the symmetry assumption

The value 2.48456 is within 0.25 percent of the best possible constant **for the abstract rotation-invariant array class**. Here is an array in that class, with no assertion that it is an honest prefix. Use all sites $4j$, $0\le j<32$, in all thirty blocks. On distinct active sites put $e_{ij}=\cos(\pi(j_i-j_j)/32)$ and use zero on every other entry. With $\omega=\exp(\pi i/32)$, $A=\sum_{b,j}m_{b,4j}\omega^j$ and $N=\sum_{b,j}m_{b,4j}^2$, one has $Z=(|A|^2-N)/2$. Each active row has squared sum $30\cdot16-1$, giving $L=229920$.

[calibration.py](calibration.py) computes the actual colex moments of this example. For each free segment it sums $A^p\bar A^q$ over the subsets of its active sites of each size, averaging over signs by deleting odd increments in the binomial expansion. Inactive selections supply binomial factors. Forced active sites use the same signed update. Multiply by the appropriate power of the count $N$ and combine independent blocks by the three binomial expansions, keeping $p+r,q+r\le6$ for the count exponent $r$. All coefficients use integer arithmetic modulo $\omega^{32}=-1$. Four half-angle steps and the cosine recurrence give rational outward intervals for the real evaluation. The sixth norm ratio lies strictly between 2.47847907 and 2.47847908. This example does not estimate the frequency of any honest input.

## The diagonal term

For the two packed input cells of one block, let $u_{b,r}$ be their combined squared magnitude at indices congruent to $r$ modulo four. The map in `[law/prefix.hpp](../../law/prefix.hpp):pack` has the two singletons and all three sum/difference pairs for a given $k$ in the same output residue $k\bmod4$. For each cell and residue four values of $k$ contribute at most $4(2+3\cdot4)64=3584$. Thus $0\le u_{b,r}\le7168$. This also covers binary and padded positions. The weight of shift $s$ in the Gram diagonal is $2U_b-u_{b,-s}$. Each support has exactly 31 selected shifts, so for class counts $N_{b,r}$,
$$
 J=-c\sum_{b,r}u_{b,-r}(N_{b,r}-\mathbb E N_{b,r}).
$$
Each even moment is separately convex in these energies, so its maximum over the box occurs at a vertex. A block then contributes $-5/36$ times the centered count on a subset $S$ of the four residues. In each colex layer count the selected free sites in $S$ by the hypergeometric formula and add the forced count. This gives 16 exact single-block laws.

Write $v_j$ for the centered moments of the count on $S=\{1,3\}$. The code checks that it simultaneously maximizes $v_2,v_4,v_6$. Over all $16^2$ pairs of choices with moments $x,y$, it also attains the maximum of $15(x_2y_4+x_4y_2)+20x_3y_3$ when used on both blocks. The independent sum of $B$ such signed centered counts thus has sixth moment at most
$$
 Bv_6+\binom B2(30v_2v_4+20v_3^2)+90\binom B3 v_2^3 .
$$
This is the exact maximum over the box before multiplying by $(5/36)^6$. Second and fourth moments use $Bv_2$ and $Bv_4+6\binom B2v_2^2$. See [colex.log](colex.log) for 17, 18, 19 and 30 blocks. The box need not be attained by actual inputs.

## A consequence for the original response

Retain the four-word opening comparison, density, exceptions, cap and early-selection transfer of [fourword/residual/envelope.md](../../fourword/residual/envelope.md). In this section $U,R$ are as in [pairenergy/spectrum.md](../../pairenergy/spectrum.md) for the full pair. The following trace refinement is useful at the larger values of $R$.

Let $G$ be the full weighted Gram matrix. In the lag expansion of [residue/argument.md](../../residue/argument.md) the weight is 384 plus 32 on the multiples of four. The unweighted sum of the squared correlations over both output channel indices and all lags is at most $R^2$ by [pairenergy/spectrum.md](../../pairenergy/spectrum.md). For the lags $4j$ split each input into its four length-32 residue subsequences, each with negacyclic wrap. The same two-channel argument applies at length 32, treating the residues as extra input blocks. In detail, the $2\times2$ channel Gram at each odd 64th root has squared Frobenius norm at most the square of its trace $B_z\ge0$. The traces sum to $32U$ and occur in conjugate pairs. Parseval bounds the summed squared correlations at these lags by $\sum_z B_z^2/32\le16U^2$. Consequently
$$
 \operatorname{tr}(G^2)\le384R^2+512U^2,\qquad
 \sum_iG_{ii}^2\ge392\sum_b U_b^2\ge392U^2/30 .
$$
The diagonal estimate uses the per-block average $7U_b/4$ over 128 shifts. Thus $L/16=c^2(\operatorname{tr}(G^2)-\sum_iG_{ii}^2)/8$. Either this trace comparison or the prior $416R^2$ may be used.

For $U\le u$ put
$$
 \bar Q=\min\{54.408u,\;54.25\cdot860160-54.161(860160-u)\}.
$$
This bounds $\mathbb E Q$ because the coefficients of $u_{b,r}$ lie between $62-7.839$ and $62-7.592$ by the exact count histograms, and their full-box average is $62-31/4$. For $R\le r$ set
$$
 \lambda=3/126976000,\quad X=\lambda(Q-\mathbb E Q),\quad
 a'=\lambda\sqrt{(384r^2+(512-392/30)u^2)/8}.
$$
Here $X$ is the $X_j/1000$ of the earlier envelope. Let $d_k$ be the signed-moment caps in the table times $(a')^k$, $z_4=1.69771a'$, $z_6=2.48456a'$ and $(j_2,j_4,j_6)=(\lambda/c)(1.84961,2.43396,2.90403)$. Then $\mathbb E X=0$, and upper bounds on $\mathbb E X^k$ are
$$
 \begin{aligned}
 m_2&=d_2+j_2^2,\\
 m_3&=d_3+3j_2 z_4^2+j_4^3,\\
 m_4&=d_4+4j_2 z_6^3+6j_4^2 z_4^2+j_4^4,\\
 m_5&=d_5+5j_4 z_6^4+10j_4^2 z_6^3+10j_6^3 z_4^2+j_6^5 .
 \end{aligned}
$$
Expand the powers, remove the terms with one off-diagonal factor by conditional centering, and use Hölder. For example the fourth times first product in the fifth moment uses sixth and third norms of the two forms, respectively.

In parts per million let $p_v$ be the largest four-word price among bands at the full cap and subset size one, as in [fourword/residual/envelope.py](../../fourword/residual/envelope.py). Use $g(x)=10^{-6}\sum_{k=0}^5 c_k x^k$ with the following fixed integers.

| $u$ | $r$ | $y$ | $c_0,c_1,c_2,c_3,c_4,c_5$ | Mean upper ppm |
|---:|---:|---:|---|---:|
| 694488 | 4425000 | 17029 | 1169500000, 1157889790, 406103823, 98889088, 7960556, 415727 | 1479.458 |
| 860160 | 6180000 | 16616 | 893400000, 885743421, 330507445, 75471420, 9473157, 217350 | 1478.723 |

On $[-\lambda\bar Q,0]$ the derivative is positive by lower interval evaluation over 16 equal intervals. On the positive ray the coefficients suffice. At the left endpoint $g$ is nonnegative, hence it is nonnegative for all possible $X$. The displayed means follow by inserting $1,0,m_2,\ldots,m_5$ in $g$.

On the event that all low and carried-middle totals $Y_j$ are at most $y$, put $h_v=(50v-49-y)_+$. At the actual bin $v=\lceil(Y_j+H_j)/50\rceil$ one has $h_v\le H_j$. The neighboring-digit identity and scalar inequality in [fourword/residual/envelope.md](../../fourword/residual/envelope.md) give
$$
 X\ge x_v=\lambda\left(\max\left\{\frac{126976h_v-448\cdot83776}{3},
      (256\sqrt{h_v}-17\sqrt y)_+^2\right\}-\bar Q\right).
$$
This is valid on each pass. The nonnegative comparison permits dropping the stops. The integer check verifies $g(x_v)\ge p_v$ for every $0\le v\le\lceil(y+28672)/50\rceil$. The least checked surplus exceeds 0.049 ppm. This step uses monotonicity on the entire physical range and rounds $\sqrt y$ up and $\sqrt{65536h_v}$ down.

At the fixed enabled prefix the cap is $C_V=10^6(S/V-3/5)$. The four-word bound on $10^6\mathbb E_{\rm point}P/V$ is at most $\sum_j(W_j/V)g(X_j)+C_V1_{\{\max_j Y_j>y\}}$. Take the raw mean first. The polynomial contribution is covered by the original 1480 ppm credit. Hence
$$
 D\le\frac{\gamma m(x_D)}{g_{\rm gap}}(S-3V/5)\Pr_m[\max_jY_j>y].
$$
All weights refer to this same prefix and all columns share one prospective mask draw. Apply the existing transfer with factor 1.003291 and the floor $V\ge7726610880$. The refined row uses the same 13888 T1 marginal comparisons, without conditioning the raw proposal on those comparisons. The original opening exception costs below 2.524454 ppb and the T1 exception below 0.137542 ppb. The deterministic row needs only the former. This proves the stated response reduction.

A weighted alternative follows by using each actual $Y_j$ and the actual two neighboring remainders in $x_v$. Set $f_j$ to the maximum of zero and the excess $p_j(v)-g(x_v)$ over the resulting feasible bins of the earlier envelope, $A=\min(C_V,\sum_j(W_j/V)f_j)$ and $B$ to the corresponding upper polynomial mean. Equations (3) and (4) of that envelope then apply with $T'=A+B$. In particular the event $T'>1480$ can replace the maximum event. The mean comparison and the choice of polynomial precede the prospective L2 draw.

## Reproduction and limits

Run `bash check.sh --kernel` from [pooledcost](../README.md). The [driver](../../leanpool/experiment.py) regenerates the tariff and all 1,722 prices and checks the six logs. The standalone moment work uses only Python 3 with integers and fractions. All rounding in the moment and pricing certificates is outward. Floating representations in logs are for display.

* [colex.py](colex.py) and [cycles.py](cycles.py) build the inclusion, diagonal and contraction certificates. [controls.py](controls.py) independently checks 24022 inclusion endpoints via binary recursion, every residue histogram, the loopless pairing counts, the power expansion on a small signed support law and the signed rotation action on sample packed cells.
* [calibration.py](calibration.py) checks only the abstract array example. [prices.py](prices.py) and [threshold.py](threshold.py) verify the two response rows. [check_prices.py](check_prices.py) matches all 1722 bins with the archived envelope and reruns its exception constants.
* [SixthEdge.lean](../pool/modules/SixthEdge.lean) was accepted as `Pool.SixthEdge` under Lean 4.36.0. The used declarations are `PooledCost.SixthEdge.product_step` and `PooledCost.SixthEdge.matching_bound` and their supporting lemmas in that file. The combinatorial expansion, physical identification, trace argument and application to the honest experiment are written mathematics supported by executable checks. They are outside the scope of the Lean declarations.
The higher cutoff is a sufficient test. Its event probability and end-to-end completeness remain open.
