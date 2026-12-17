# Bounding the high response digits before the signs are drawn

## What is random

Use the [same ideal experiment](../shifts/argument.md#experiment), [stream law](../refs/stream.rs#L10), [physical layout](../reference/argument.md#2-bounding-the-cost-for-every-compression-pair) and [73,231-byte schedule](../refs/schedule-catalog.tsv#L94). The admitted root and ordinary query are fixed independently of setup and prover coins. The route is direct, one group, one chunk, no offloading. Setup is shared at every repeated address. We assume the earlier ideal law at distinct addresses and fresh labels. This is a bound on honest coefficient exhaustion at L3. It leaves later folds open.

Freeze the entire prefix before the L2 nonce search, including the physical source $S_2$. No density, rank or independence assumption on its entries is needed here. For a fresh L2 proposal, freeze the 30 supports, each of weight 31. The unfiltered stream draws a uniform 129-bit integer per mask, with the low 31 bits used for signs. The support distribution is the first $2^{98}$ colex ranks. Conditional on all these supports the 930 signs are independent and fair. Passing the response check changes this distribution. We account for that change below.

For $r=0,\ldots,511$ take source positions $r,r+512$. Stack their two integer responses to form a vector $z_r\in\mathbb Z^{256}$. For each selected shift $k$ of block $b$, take the column $a_{bk}$ obtained by rotating both length-128 physical inputs at those positions by $X^k$ modulo $X^{128}+1$. Thus
$$
 z_r=A_r\varepsilon,\qquad A_r=(a_{bk})_{b,k}.
$$
The same sign vector is used for every pair. Magnitudes are at most $930\cdot16<q/2$ for $q=2^{32}-99$, so these are the integer representatives before digit decomposition. Let $W$ be diagonal with entries $w_i=1$ at multiples of four and 2 elsewhere. Each pair has mass 448. Write $Q_r=z_r^T W z_r$. This weight is applied to the raw outputs whose digits will be packed. The inputs in $A_r$ are already packed.

## A finite sign bound

Suppress $r$. Pick any $c>0$ and $k$ using the prefix and supports alone. Define
$$
 C=cW^{-1},\qquad D=C-AA^T.
$$
If $D$ is positive definite and $\log\det C-\log\det D\le k$, then for $u\ge0$
$$
 \Pr_\varepsilon[Q>c(k+2u)]\le e^{-u}.
$$
[signTail and pairTail](SignEnergy.lean) prove the finite sign bound, with the weighted specialization at $u=26$. The formal expectation averages the two signs of one column at a time. It includes both rotations in every column.

For a positive definite matrix $P$, put $g_P(x)=x^T P^{-1}x$. Subtract one outer product at a time from $C$. At a step $P'=P-aa^T$, positivity of the final $D$ implies positivity at every intermediate step by adding back the remaining outer products. The determinant identity gives
$$
 \det P'=\det P\, (1-g_P(a)),\qquad
 g_P(a)\le\log\det P-\log\det P'.
$$
The second inequality uses $\log y\le y-1$. Completing the square in the positive form $P'$ at $v=P^{-1}x$ gives
$$
 g_{P'}(x)\ \ge\ 2x^Tv-v^TP'v
 =g_P(x)+(a^TP^{-1}x)^2.
$$
In particular this needs no inverse update formula. Averaging over the sign of $a$ gives
$$
 \tfrac12\sum_{\eta=\pm1}e^{g_P(x+\eta a)/2}
 = e^{(g_P(x)+g_P(a))/2}\cosh(a^TP^{-1}x)
 \le e^{(g_{P'}(x)+\log\det P-\log\det P')/2}.
$$
Here $\cosh t\le e^{t^2/2}$ holds for all real $t$. Iterating telescopes the log determinants and leaves $g_D(0)=0$. Apply this to the exponential upper bound on the event indicator. Averaging over signs is the only probabilistic step in this calculation.

## An alternative for every source and every support

One can avoid a positive-definiteness test by trading sharpness for a bound from the input alone. Write $v_i$ for row $i$ of $A$ and $\sigma_i^2=\|v_i\|^2$. Set $T=\sum_i w_i\sigma_i^2$. For every real matrix with these positive weights,
$
 \Pr[Q>53T]\le e^{-26}.
$
If $T=0$, every row vanishes. Otherwise, for the nonzero rows put $p_i=w_i\sigma_i^2/T$. Then $Q/T$ is a convex combination with weights $p_i$ of $(v_i\cdot\varepsilon)^2/\sigma_i^2$. Jensen's inequality at power 26 bounds its moment by $51!!$, even if all rows are identical. Markov gives $51!!/53^{26}<e^{-26}$.

Here is the scalar step in [Moment.lean](Moment.lean). Write $X=\sum_j a_j\varepsilon_j$ and flip sign $j$ to obtain $Y$, so $X-Y=2t$ with $t=a_j\varepsilon_j$. For even $n$,
$
 t(X^{n+1}-Y^{n+1})\le t^2(n+1)(X^n+Y^n).
$
Expand the divided difference as a sum of $X^iY^{n-i}$ and pair each term with its reverse. The sum of each such pair is at most $X^n+Y^n$ by taking absolute values and using the common sign of $|X|^i-|Y|^i$ and $|X|^{n-i}-|Y|^{n-i}$. Under the flip, $t$ changes sign and the law stays fixed. Averaging and summing over $j$ therefore gives $\mathbb E X^{n+2}\le(n+1)\|a\|^2\mathbb E X^n$. Iterating proves the 52nd moment used above. [vectorTail](Moment.lean) uses an explicit sum over all Boolean sign assignments with the uniform cardinality on the right.

For a bound that can be calculated before drawing **even the supports**, let $u_{bg}$ be the sum of squares at indices congruent to $g\bmod4$ in the two physical inputs of block $b$ at positions $r,r+512$. A shift by $k$ has weighted squared norm $2\sum_g u_{bg}-u_{b,(-k\bmod4)}$. Negacyclic wrap preserves the residue class because $4\mid128$. Hence
$
 T\le T_* =31\sum_{b=0}^{29}\left(2\sum_{g=0}^3 u_{bg}-\min_g u_{bg}\right).
$
Use $R_r=53T_*$ without any matrix check, or use $53T$ after seeing the supports. This argument permits arbitrary input rank. The estimate can be loose for high-energy inputs. One may also take the smaller of the moment and determinant thresholds when both are available. Conditional on the source and supports the smaller threshold is a fixed choice, so its tail costs only $e^{-26}$.

## Replacing two high cells

Write $z=x+16y+256h$ on each scalar of a passing draw, with balanced digits in $[-8,7]$. Let $M_r$ and $H_r$ be the sums of $w_i y_i^2$ and $w_i h_i^2$ respectively. They are the actual sums of the two packed middle energies and the two packed high energies. The packing keeps one coordinate out of four and transforms the other three in pairs, preserving their squared energy with weight two.

The [integer bounds](UpperDigits.lean) are
$$
 126976h^2\le 3z^2+83776,\qquad
 2621440h^2\le55z^2+49152y^2.
$$
For $|h|\ge1$, $|z|\ge256|h|-136$. The slack after using that lower bound in the first inequality is $69632(|h|-1)(|h|-2)\ge0$ by integrality. Equality occurs at $z=120,376$. For the second inequality, $|z-16y|\ge248|h|$ when $h\ne0$. Also
$$
 37\left(3(55z^2+49152y^2)-128(z-16y)^2\right)
 =(37z+2048y)^2+49152y^2.
$$
Both bounds hold trivially at $h=0$. Summing with the packing weights gives an upper charge in place of $H_r$ when $Q_r\le R_r$,
$$
 U_r=\min\left\{28672,\
 \left\lfloor\frac{3R_r+37531648}{126976}\right\rfloor,\
 \left\lfloor\frac{55R_r+49152M_r}{2621440}\right\rfloor\right\}.
$$
Use $R_r=\lfloor c_r(k_r+52)\rfloor$ from a valid determinant bound or one of the moment thresholds above. The first entry in the minimum is the trivial $448\cdot64$. The second needs no observed digit. The last uses the very same middle digits as the raw response. It does not condition the tail estimate on $M_r$. Both deterministic inequalities hold together on the same raw event.

With $c=240000$ and $k=72$, $R=29760000$ and $H_r\le998$ as well as $160H_r\le100000+3M_r$. In the [replay](results.tsv) the flat column uses 998. The shape column uses the second bound with each certified $k_r$. The coupled column uses all three. All three comparisons hold simultaneously under the same raw event when $k_r\le72$.

A source with a failed matrix test may use the moment threshold, a different valid $c_r$ chosen before the signs, or the cap of 28,672 there. This makes the reduction valid for every source, with the cost of poor matrices explicit in the residual score. Any finite search over valid upper bounds may pick the smallest $R_r$ before the signs. Choosing after observing signs would need a separate argument.

## From proposals to the selected response

For every fixed prefix and every fresh support vector, the probability that any certified pair exceeds its $R_r$ is at most $512 e^{-26}$ by the union bound. Uncertified pairs using the trivial high charge need no raw test. Integrate over the supports. The [previous L2 overflow bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) is at most $0.0047198061<5/1000$ for every fixed source. For $n$ remaining attempts let $p_n$ denote the joint probability that a passing response is selected with a failed raw bound. Fresh proposals at each retry give
$$
 p_0=0,\quad p_{n+1}\le512e^{-26}+\tfrac5{1000}p_n,\quad
 p_n\le\tfrac{1000}{995}512e^{-26}<2.629\cdot10^{-9}.
$$
The [selection lemmas](UpperDigits.lean) verify the recurrence bound and the addition to the old allowance. This transfer is done before conditioning on success or subsequent progress. It uses no independent sign assumption on the selected proposal. The result is already uniform in the frozen setup and all earlier history. The setup change of measure from the previous proof is charged only there.

## What remains of the L3 test

Use the [two previous plans](../retained/argument.md#two-tests-for-the-same-history) with the [extended low and opening rules](../shifts/argument.md#probability-accounting). A pair contributes both high cells to column $(3r+2)\bmod512$. The middle pair sits at $(3r+1)\bmod512$, one column earlier with wraparound. The high-column map is a permutation because 3 is odd. Replace the **sum** of the two high cells at that column by $U_r$. All other charges stay as before. For either plan minimize over the same whole offered image blocks, and call the resulting score $\widehat V$.

For every block choice the positive squared excess is monotone in that high sum. This remains true when taking the minimum. Thus, outside the one shared raw exception, both old scores are bounded by their new versions. For $J$ reaching L3 and $F$ exhausting all 4,096 coefficient proposals there,
$$
 \Pr[J\land F]\ \le\
 \Pr[J\land \widehat V_{\rm mixed}>1080000000
             \land \widehat V_{\rm full}>150000000]
 +\frac{898953}{10^{12}}.
$$
The old additive term was $896324/10^{12}$. Only the additive term here is below $2^{-20}$. This is a sufficient test, and replacing actual energies by upper charges can make the score larger. The original tests remain available.

For a further reduction freeze the prefix $\mathcal P$ at the L2 search and let $I$ denote reaching it. Fix the low and image offers by the earlier rules. The fixed charges for the partials depend on $S_2$, binary charges use their cap and $T_2$ comes from $S_2$ and setup as in the [layout](../moving/source.hpp#L8). On a fresh proposal with supports $S$, the dependence of the new scores on the proposal signs is now entirely through
$$
  (A_r\varepsilon\bmod256)_{r<512}.
$$
Indeed $x=((z+8)\bmod16)-8$ and $y=(((z-x)/16+8)\bmod16)-8$ are determined by that residue, even on a failed proposal. There is no high digit or pass flag in this extended score. Keep the same support vector and the same sign vector in both tests. Define $b(\mathcal P,S)$ as the fraction of the $2^{930}$ sign strings on which both extended scores exceed their thresholds. Dropping the requirement of passing and reaching L3 on this proposal and summing the geometric series bounds the remaining joint probability by
$$
 \frac{1000}{995}\ \mathbb E\!\left[{\bf1}_I
       \mathbb E_{S\text{ fresh}}\ b(\mathcal P,S)\right].
$$
This step is a reduction to a fresh finite law. The outer expectation still uses the actual shared setup and earlier selected folds. Nothing here shows that $b$ is small on average. The next target is the joint tail of those residues, uncovered image energies and source-dependent charges. L4 after L3 selection is a separate open problem.

See the [matrix verification and paper comparisons](checks.md).
