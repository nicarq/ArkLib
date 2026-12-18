# A two-column test before the L2 search

Use [the experiment and the last exterior test](README.md#which-probability). The following reduction holds for every fixed admitted input. All thresholds concern the distribution of an unchanged prover.

## The one-proposal calculation

Fix a prefix $h$ at $R_2$, including $S_2$ and all 300 T2 images. Keep a single prospective L2 vector of masks and the common opening point fresh. For each physical column $j$ retain [the earlier certificate](../score/digits.md#what-the-column-certificate-means)
$$
 N_j\le u_j+g_j\quad\text{on a pass},\qquad
 g_j=R_{+,j}+|Y_j|,\quad 0\le R_{+,j}\le7520,\quad
 \mathbb E R_{+,j}^2\le v_j,\quad \mathbb E Y_j^4\le w_j^4.
$$
Here $N_j$ includes the response, partial opening and compression, excluding every T2 cell. The nonnegative remainder and signed proxy retain the actual low and carried middle dependence. The two moment bounds are on the full proposal space. No conditional moment given passage is used.

The cells in column $j$ have indices $i$ with $0\le i<2400$ and $3312+i\equiv j\bmod512$. The image index is $\lfloor i/8\rfloor$. For the [mandatory and optional sets](exterior.py), and each feasible designated count $m$, define $e_{jm}$ as $u_j+4816m$ plus the greatest possible sum of retained cell energies. Remove the mandatory cells and the cheapest necessary optional cells within this column. Rounding $e_{jm}$ upward to a multiple of 100 and ignoring quotas linking different columns can only increase the bound. Put
$$
 P_m(x)=\left\lceil(6-m)F((6x-mR)/(6-m))\right\rceil,\qquad
 f_j(g)=\max_m P_m(e_{jm}+g).
$$
Then $A_j\le f_j(g_j)$ on a pass, simultaneously for every legal choice. The maximum can be taken without any conditional independence assumption.

### Evaluating a monotone cost from two moments

For a positive integer $k$, put $L=10^9 R_+^2+k|Y|^4$. At excess at least $g$ the minimum possible $L$ is
$$
 \min_{0\le z\le\min(g,7520)} 10^9 z^2+k(g-z)^4.
$$
If the two terms sum to more than $g$ in their underlying magnitudes, reduce them to equality first. The half derivative $10^9z-2k(g-z)^3$ is increasing. Bracket the minimizer by $a,b$ at most one apart, or take both equal to the right endpoint. Use $10^9a^2+k(g-b)^4$ as a lower bound $\ell_k(g)$.

For $g=0,100,200,\ldots$, pair this lower bound with the cost at $g+100$. Clip the original cost at $K+1$, since all $A_j$ are nonnegative integers. Stop a curve when that ceiling is attained. This covers the full continuous excess range by monotonicity, including all larger values. Use the upper concave hull, extended horizontally, so the resulting function $H_{jk}$ dominates $\min(K+1,f_j(g_j))$ at the actual $L$. Merging the separate hulls for each $m$ is valid. Each omitted point lies below a chord between retained points, hence below any common concave majorant.

Let $p$ be a proposed upper bound for the conditional probability of reaching L3 with all six tests failing, given $h$. For any nonnegative proposal variable, the [first-success comparison at L2](../residue/argument.md#first-passing-proposal-and-l3-attempts) bounds its selected, reached integral by $200/199$ times its raw expectation. Earlier failed attempts do not reveal the fresh point. If the event had probability at least $p>0$, each conditional expected cost on this same event would be bounded by
$$
 \min_k H_{jk}\left(\frac{200(10^9 v_j+k w_j^4)}{199 p}\right).
$$
The argument applies Jensen after the conditional budget is proved. We can minimize separately for each column. If the sum of these ceilings is at most $K$, the event cannot have probability at least $p$. Indeed its clipped integer sum is at least $K+1$. [The calculation](prefix.py) uses $k=1,2,4,\ldots,128$ and rounds the interpolated values upward. The [Lean lemmas](ExteriorLaw.lean) include `clippedSum` and `conditionalEnvelope`.

## The variance of two columns

There is another way to charge the same event. Define the deterministic baseline $b_j=f_j(0)$, $b=\sum b_j$, and use this route only if $b<K+1$. Let $D=K+1-b$. Choose
$$
 Z_j=\min(D,f_j(g_j)-b_j).
$$
Alternatively, on passing proposals take the smaller $\min(D,(A_j-b_j)_+)$ and set it to zero on rejected proposals, provided the choice of images and the cost are functions of this prefix, proposal and point. Use the same choice in the two copies below. The first version bounds simultaneous failure for any permitted design and does not inspect which design is used. In both cases failure on a passing proposal implies $\sum_j Z_j\ge D$ by [`budgetClip`](ExteriorLaw.lean).

Compute two deterministic upper estimates at the prefix.
* $M$ bounds $b+\sum_j\mathbb E Z_j$. Use the first hull at the unconditional budgets $10^9 v_j+k w_j^4$, with no selection multiplier. Indeed $b_j+Z_j\le\min(K+1,f_j(g_j))$.
* $V$ bounds $\sum_j\mathbb E Z_j^2$. Repeat the hull calculation with cost $\min(D,(P_m(e_{jm}+g)-b_j)_+)^2$ and ceiling $D^2$. The baseline is common to all choices of $m$.

Write $C(h)=\sum_{j\ne l}\operatorname{Cov}(Z_j,Z_l\mid h)$, summing ordered pairs. The diagonal variance is at most $V$, so on $M<K+1$
$$
 \Pr[R_3,p_*=0\mid h]\le \min\left(1,\frac{200}{199}
                 \frac{V+C(h)}{(K+1-M)^2}\right).
$$
This applies the raw variance inequality first and the one-proposal transfer once. If necessary take the smaller of this inequality, the preceding conditional bound and 1. The variance calculation uses [`columnPairTail`](ExteriorLaw.lean). A negative covariance can help. It is unsafe to import the numerical mean bound as a lower estimate in a covariance subtraction.

## An integrated target

Sample an ordered pair $J,L$ uniformly from the $512\cdot511$ distinct pairs. At the **same prefix** draw two independent copies of the fresh masks and common point. Within a copy both columns use the same masks and point. Then
$$
 C(h)=\frac{512\cdot511}{2}\,
 \mathbb E[(Z_J-Z'_J)(Z_L-Z'_L)\mid h].
$$
Expand both differences. The two same-copy terms give the joint moment and the two mixed terms give products of expectations. [`replicas` and `pairBudget`](ExteriorLaw.lean) prove these finite identities and inequalities. This comparison does not resample the earlier setup or require pairwise independence.

Let $G$ require $b<K+1$, $M\le0.37 K$ and $V\le0.00051 K^2$. Two sufficient inputs to a proof for arbitrary roots are
$$
 \Pr[R_2,\neg G]\le0.0004,\qquad
 \mathbb E[{\bf1}_{R_2,G}\ C(h)]\le0.0009 K^2.
$$
The second expectation includes the reached-prefix submeasure. Equivalently the normalized ordered-pair difference product integrated on it must be at most $0.0018/(512\cdot511)$. The same-column and cross terms enter separately. On $G$, $V+C(h)$ is nonnegative and the squared gap is at least $0.63^2 K^2$. Integration gives
$$
 B\le 0.0004+\frac{200}{199}\frac{0.00051+0.0009}{0.63^2}<0.004 .
$$
[`averagedGoal`](ExteriorLaw.lean) checks the last step. **Both displayed input bounds remain open.** The first can also be replaced by integrating the preceding unconditional-on-the-fresh-draw prefix bound over the excluded histories.

## Reconstructions

[Rebuild](cases.sh) the six inputs from earlier setup tapes and verify them against the [existing hashes and geometry](../slices/examples.py). Recompute [the raw certificates](../score/cubic.py) before using any L2 proposal or point. The last column is the largest sufficient cross allowance rounded down from $0.004(199/200)(K+1-M)^2/K^2-V/K^2$. All entries are in parts per million. The [first bound](prefix.log) uses no assumption on covariance. [The remaining values](dependence.log) show the room for a covariance estimate, without estimating covariance from data.

| Prefix | Conditional upper ppm | $M/K$ upper | $V/K^2$ upper | Sufficient $C(h)/K^2$ |
|---|---:|---:|---:|---:|
| separate | 13,496 | 360,593 | 496 | 1,132 |
| two | 13,550 | 362,816 | 494 | 1,121 |
| repeat | 13,299 | 356,866 | 493 | 1,153 |
| constant | 13,329 | 355,927 | 497 | 1,154 |
| alternating | 13,639 | 363,726 | 499 | 1,112 |
| field | 13,734 | 363,322 | 502 | 1,111 |

All six satisfy $G$. They share a tape and supply no probability estimate over tapes. A prefix that fails $G$ need not fail any actual L3 test.
