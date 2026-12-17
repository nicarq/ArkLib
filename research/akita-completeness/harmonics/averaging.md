# Reducing the earlier average to products of six column costs

The [conditional bound](argument.md#charging-a-pass) evaluates a ratio after summing 512 column costs. Averaging a nonlinear ratio over earlier folds is hard. This reduction replaces it by a degree-six polynomial that is valid even at and beyond the pole. Its expectation requires mixed moments of at most six column costs at a time. The total number of available columns stays 512. Each cost can read several physical cells, one opening basis and all relevant setup addresses.

## One rule before all draws

Fix the root, query and which types of certificate to allow before drawing setup. In each column $j$ choose any valid fixed price $a_j$ and expected penalty bound $b_j$, both nonnegative. To ensure that the choice uses only that column's data, minimize $a_j+125b_j$ over its menu. Break ties by $a_j$, then $b_j$, then order of enumeration. The [calculation](six.py) always has a choice on these inputs. When a certificate is unavailable on another prefix one may return the trivial bound for that prefix, as described below.

Use the same menu of mathematical bounds across the earlier random draws for a given root. The six designated cases use all options, the other seven only cap and raw. Each option depends on the three response pairs entering the column, its image and binary charges and, where present, its opening basis. The setup can be reused both within and across these inputs. The rule for [the tighter bound](results.tsv) uses a common price ratio optimized on the entire prefix, so its choices do not have this locality property.

Write
$$
 K=.995\cdot512\cdot10^9,\quad x_j=a_j/K,\quad y_j=200b_j/(199K),\quad
 x=\sum_j x_j,\quad y=\sum_j y_j,\quad \tau=(199/200)^{4096}.
$$
If the conditional probability of reaching and exhausting L3 is $p_0$, set $p=(p_0-\tau)_+$. Then
$$
 0\le p\le1,\qquad (1-x)p\le y. \tag{1}
$$
For $x<1$ this is [the price bound](argument.md#charging-a-pass). For $x\ge1$ the second inequality holds automatically. In particular, a missing certificate can be represented by $x_j=1,y_j=0$. This makes the resulting estimate valid but potentially large.

## A polynomial with no singularity

Set $u=1000x$, $N=192360060$ and use
$$
 d(x)=(u-79)(u-410)(u-646)/N,\quad
 g(x)=(1+d(x))\,1000(u^2-135u+213284)/N .
$$
Then $(1-x)g(x)=1-d(x)^2$. Moreover $g(x)\ge0$ on the entire nonnegative half-line. The quadratic is positive and
$$
 N(1+d(x))=171436120+u(u^2-1135u+348284)
$$
has the same property. Both quadratics have negative discriminant. Multiplying (1) by $g(x)$ gives
$$
 p=p\,d(x)^2+p(1-x)g(x)\le d(x)^2+y\,g(x)=C(x,y).
$$
In [SixColumns.lean](SixColumns.lean), `multiplierNonneg`, `polynomialIdentity` and `priceEnvelope` prove these facts over the reals. The proof never divides by $1-x$. The three roots were fitted on the same 13 cases used for the comparison. Their values affect sharpness. The displayed algebra proves validity for every $x\ge0$.

The [local results](six.tsv) list the fixed-price sum and penalty sum, the original ratio under this local rule, then the polynomial bound. The latter includes $\tau$ and rounds upward. Its largest value is 0.9747%. The number is a diagnostic on these inputs. No distributional assumption on earlier honest folds follows from it.

## Which moments would suffice

Let $I$ indicate reaching the L2 search. Extend all costs by zero off that event. For each fixed admitted root and ordinary query the unconditional probability of the L3 event is at most
$$
 \tau\Pr(I)+\mathbb E[1_I C(x,y)].
$$
The same estimate can be capped at 1 after taking the expectation. [averagePrice](SixColumns.lean) allows arbitrary nonnegative weights on a finite set of reached prefixes.

[expansionIdentity and sixColumnLaw](SixColumns.lean) express the polynomial exactly as a signed linear combination of
$$
 A_k=\sum_{j_1,\ldots,j_k}\prod_{i=1}^k x_{j_i}\quad(0\le k\le6),
\qquad
 B_k=\sum_{j,j_1,\ldots,j_k}y_j\prod_{i=1}^k x_{j_i}\quad(0\le k\le5).
$$
Indices are ordered, with replacement. Repeated indices and shared setup observations remain in every product. Thus the required inputs are the seven $\mathbb E[1_I A_k]$ and six $\mathbb E[1_I B_k]$. The first is the reach probability. Equivalently, for each product average the indicated joint costs at independent uniform **indices**, applying the same earlier history to all indices and multiplying by $512^k$ or $512^{k+1}$. This is a summation identity. It never makes the column values independent.

Several coefficients are negative. To certify an upper bound with interval estimates, use lower endpoints on negative terms and upper endpoints on positive terms. Loose separate intervals can destroy cancellation. A direct bound on the combined signed sum is another option. The common opening basis may itself depend on an entire input block. Six costs do not correspond to six independent setup queries.

## Treatment of rare expensive columns

One may set both costs to zero on a specified local bad event $D_j$ such as an excessive price. Call the resulting sums $x',y'$. Then
$$
 \Pr[\text{reach and exhaust L3}]
 \le \tau\Pr(I)+\mathbb E[1_I C(x',y')]+\sum_j\Pr[I\land D_j].
$$
On a prefix with no such event the preceding argument applies unchanged. Otherwise at least one indicator pays for the full probability and the clipped polynomial is nonnegative. This permits a bounded moment problem even when a single exceptional prefix would give a huge sixth power. No clipping is used in the reported numbers.

The remaining work is to estimate these moments or the combined polynomial over the honest earlier folds. A first test is to control the costs at repeated indices and at distinct indices hitting a common setup address. Later folds and other stopping events need their own analyses.
