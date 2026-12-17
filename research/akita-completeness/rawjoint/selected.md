# A tail interval after successful nonce selection

[Main note](argument.md) · [prefix reconstruction](../high/controls.md#a-prefix-in-the-support-of-honest-executions) · [integer count](selected.py) · [results](selected.json)

Fix the separate 14-entry honest prefix called flat. All 4,096 possible attempts individually have support inside the legal interval, by the deterministic envelope 279. The first proposal is always selected. The probabilities below condition on that earlier prefix, which uses an extremely rare setup prescription. This argument makes no claim about the frequency of this prefix in the 56-entry family or any lower bound on protocol failure.

Write $W$ for raw energy and $U,H$ for balanced base-32 low and high energies. In the table the probability interval is for the event $W>t$. The digit columns are strict lower consequences **on the very same event**.

| $t$ | Probability above | Probability below | $H$ above | $U+H$ above |
|---:|---:|---:|---:|---:|
| 752,500,000 | $2^{-50}$ | $2^{-17}$ | 638,201 | 2,658,203 |
| 860,311,425 | $2^{-59}$ | $2^{-25}$ | 736,593 | 2,758,276 |
| 964,638,599 | $2^{-69}$ | $2^{-33}$ | 832,143 | 2,855,354 |
| 996,000,000 | $2^{-72}$ | $2^{-35}$ | 860,952 | 2,884,606 |
| 1,100,000,000 | $2^{-83}$ | $2^{-43}$ | 956,667 | 2,981,744 |
| 1,350,000,000 | $2^{-119}$ | $2^{-67}$ | 1,187,759 | 3,216,000 |

## Reduction to two paths

For each of two independent length-128 signed masks $c$ of weight 31 define $y_i=2\sum_{k\le i}c_k-\sum_k c_k$. Let $J(c)=\sum w_i y_i^2$ with weights $w=(1,2,2,2)$ repeated. This is the squared energy of the mask multiplied negacyclically by the all-ones vector. At 79 positions one mask supplies 69 copies scaled by $-8$ and 10 by $-7$. The other supplies 70 and 10 copies at another 80 positions. The six remaining active positions have deterministic caps $31,31,31,62,62,279$ including the one overlap. Consequently
$$
 4906J(c_7)+4970J(c_9)\le W\le4906J(c_7)+4970J(c_9)+19804288 .
$$
For the clean $-8$ copies the low digit has magnitude 8 by odd parity. For the clean $-7$ copies the low digit is odd. Hence $1997184\le U\le3483648$. The norm triangle inequality gives $H\ge(\sqrt W-\sqrt U)^2/1024$ at these thresholds. To bound $U+H$ use that $u+(\sqrt t-\sqrt u)^2/1024$ is increasing for $u\ge t/1025^2$ and insert the lower endpoint. The calculation takes the integer floor of $\sqrt t$ and the ceiling of the subtracted square root. For the row at 996 million the simpler $W\le17U+1088H$ also proves the high implication. The [uniform cap on these same paths](../high/controls.md#the-sum-of-the-planes-behaves-better) is $U+H\le5558336$.

## Lower count

Choose a fixed vector $a$ whose first half consists of runs of values 0 to 8 of lengths $3,5,5,5,6,7,8,11,14$ and whose second half reverses the first. Put $b_k=\sum_i w_i a_i(2\mathbf1_{k\le i}-1)$. Divide $b$ by the gcd of its entries and $\sum w_i a_i^2$ by the square of that gcd to obtain $v$ and $d=3607/2$. Weighted Cauchy–Schwarz gives $J(c)\ge(v\cdot c)^2/d$. Restrict supports to the first 126 sites, a complete initial interval of $\binom{126}{31}<2^{98}$ colex ranks. Count absolute projections and combine two copies by the displayed lower bound. The denominator is still $2^{258}$.

## Upper count

Write $\zeta=e^{\pi i/128}$, $C_j=\sum_k c_k\zeta^{jk}$ and $\lambda_j=1/\sin^2(\pi j/256)$ for positive odd $j$. Negacyclic Parseval and the geometric sum for the all-ones vector give
$$
 128\sum_i y_i^2=\sum_{j=1,3,\ldots,255}\lambda_j |C_j|^2
 \le 3968\lambda_5+2(\lambda_1-\lambda_5)|C_1|^2
                     +2(\lambda_3-\lambda_5)961 .
$$
Indeed $\sum |C_j|^2=128\cdot31$, $|C_j|\le31$, and frequencies occur in conjugate pairs. Use upward bounds on the three $\lambda$ values in the expansion with separate nonnegative masses. For the weights, $w_i-7/4$ is the cyclic first difference of the repeating sequence $(-3,-1,1,3)/8$. Summation by parts gives $J\le(7/4)\sum y_i^2+1395$ since each of the 31 jumps changes a square by at most 120, including the wrap with sign reversed. Also $J\le224\cdot961$.

One of 16 equally spaced axes modulo $\pi$ has absolute projection at least $|C_1|\cos(\pi/32)$. Round the coefficients of that axis times 128 to the nearest integers and write $p$ for the absolute integer projection. Its rounding error is at most $31/2$. Therefore
$$
 |C_1|^2\le\min\left(961,\left(\frac{p+31/2}{128(1-(\pi/32)^2/2)}\right)^2\right).
$$
The program bounds sines outward and checks every rounded cosine. Include the complete shell of 128 sites, where changing axis just permutes and flips input signs. Union over $16^2$ axis pairs and retain the original denominator. Each orientation of each mask is counted only for an upper bound. The actual truncated support law has no required rotation invariance.

## Computing the coefficients

For integer vector $b$ count the coefficients of $[u^{31}]\prod_k(1+u(x^{b_k}+x^{-b_k}))$. Use a shift by $\max|b_k|$ per active term to avoid negative exponents. Pack the counts as integer digits in a power-of-two base greater than the entire count $\binom n{31}2^{31}$. This also exceeds the intermediate totals at smaller weights. The update adds two shifted integers and retains sign multiplicity even at zero. Check symmetry and total counts, then merge opposite signs. The price in each absolute projection is increasing, permitting a cumulative sum over the second row for each first-row value. [Small exhaustive tests](test_selected.py) compare this method against direct support and sign enumeration.
