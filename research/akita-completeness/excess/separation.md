# Two sufficient budgets for L3

The [shared-point bound](argument.md#return-to-the-l3-test) leaves a probability involving a weighted column score $V$. The following sufficient test separates the two groups of quantities whose dependence is unknown. It holds pointwise for every reached history. There are no new protocol checks.

## Split the excess before taking its positive part

Use the [general plan](../columns/argument.md#what-remains-in-a-column), with its 90 covered T2 polynomials, eligible low response cells, fixed binary charges and [partial-opening replacements](argument.md#charges-before-the-point). For each column $j$ let $X_j$ be the sum over **uncovered** T2 digit cells in that column of their packed energy minus 4,816 per cell. Each of the 210 remaining polynomials supplies eight digit cells.

Let $Y_j$ be the earlier charged column total with all image energies set to 4,816, minus the same baseline $b_j$. This is computed from the six response cells, one partial-opening charge if $j<240$, 4,816 times the number of image cells, and a binary charge of 224 if $80\le j<272$. The response group therefore still includes the structural charges calculated from $S_2$. It requires no evaluation of the image energies.

The old signed excess is exactly $X_j+Y_j$. With $w_j=5$ for $j<240$ and $w_j=2$ otherwise, define
$$
 A=\sum_j w_j(X_j-250)_+^2,\qquad
 B=\sum_j w_j(Y_j+250)_+^2,\qquad
 V=\sum_j w_j(X_j+Y_j)_+^2.
$$
The offset reassigns 250 units of allowance per column. We chose this offset and the two budgets after looking at the eleven recorded histories. Their adequacy on those histories cannot be used as an independent probability estimate.

## Deterministic implication

For any real $x,y,t$ put $a=(x-t)_+$ and $b=(y+t)_+$. Then $(x+y)_+\le a+b$ and
$$
 403a^2+558b^2-234(a+b)^2=(13a-18b)^2\ge0 .
$$
Multiply by each nonnegative weight and sum. Thus
$$
 A\le18000^2,\quad B\le13000^2
 \quad\Longrightarrow\quad
 V\le(403A+558B)/234\le31000^2=961000000<980000000 .
$$
[positivePair](Openings.lean#L189) and [separateBudgets](Openings.lean#L202) verify the inequality and weighted sum for any finite index set and any offsets. There is no independence hypothesis. The original test can use cancellation that this sufficient condition loses.

For $J$ denoting reaching L3 and $H$ denoting coefficient exhaustion, the earlier hypotheses give
$$
 \Pr[J\land H]\le\Pr[J\land A>324000000]
 +\Pr[J\land B>169000000]+2^{-20}.
$$
One may bound the two right-hand probabilities separately on the original law. In particular there is no need to condition on the response budget when studying images, or to disclose the setup behind the images when studying response digits. The two probabilities are still unknown for arbitrary honest roots. Within each group, dependence across columns, prior setup use and nonce selection still matter.

## Checks and literature

The [replay](results.tsv) checks both budgets and recomputes $V$ two ways using the same eleven histories. The largest image score is 262,919,213 for the alternating root. The largest response score is 136,016,006 for the field example. The [verification script](verify.py) tests the arithmetic on synthetic layouts with different sets of eligible low cells and on scalar boundary cases.

The [Graphify search record](separation.json) preserves the frozen PDF hashes and pages. [From Dependent Ciphertexts to Sharp Bounds for Polynomial Evaluation in BGV, Proposition 3](http://192.168.1.112:8765/v1/papers/2026/2869/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=14) bounds the variance of a sum even when the terms are dependent. Here the same quadratic idea works directly on the positive parts in each column, before taking any expectation. [Compact Lattice-Coded (Multi-Recipient) Kyber without CLT Independence Assumption, p. 18](http://192.168.1.112:8765/v1/papers/2025/1583/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18) uses exponential moments and a union bound. A moment bound in this problem still needs to account for the shared randomness within a group. Neither paper supplies our missing tail estimates.
