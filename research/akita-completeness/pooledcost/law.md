# Direct inequalities for the original response

## What is averaged

Use the [fixed-request experiment](../historymass/README.md#experiment).
A prefix is a reached L2 history with its entire shared setup. It has
its original mass. A raw outcome contains one proposal, including its
single opening point. All 512 prices at that outcome use the same
masks and point. Stops remain in the probability space with zero
proposal charge. A zero-mass padding outcome can equalize the sizes
of the finite lists. The price tables are the
[original levels and cell tariffs](../lowcost/tariffs.py).

At one prefix let $V=\sum_j W_j$, $a=3V/5$, $b=37V/25000$ and
$r=\gamma m(x_D)/g$, where $m$ is the
[original multiplier](../residualrank/response.md#the-response-multiplier)
before division by $g$. On an enabled pass write
$Y=\min(S,\sum_j C_j)$. Put $Y=0$ on a stop or when $a>tS$.
Then the original $P=(Y-a)_+$, and $D=r(\mathbb E P-b)_+$.
The mean is conditional on the prefix, before proposal selection.
Use the original centered sum for $x_D$ even when the pooled
allowance is much lower.

## A comparison with a variance

On each prefix take a nonnegative raw variable $Z$ of mean $\mu<a$.
It may depend on the entire proposal. The primary choice is $Z=Y$
whenever its mean is below the allowance. Write
$$
 v=\mathbb E(Z-\mu)^2,\qquad
 e=\mathbb E(Y-Z)_+,\qquad
 B_k=r\left(e+\frac{k}{10^9}\frac{v}{a-\mu}\right).
$$
The goal is $\sum_h w_h D_h\le\sum_h w_h B_{k,h}$ for every such
choice, with reached masses $w_h\ge0$, $\sum_h w_h\le1$.
One may use $Z=0$ on any prefix. The
[physical allowance floor](../zerorow/README.md#a-wider-test-before-l2-selection)
guarantees $a>0$ even there. No test on the rank, number of active
rows, digit period or query enters this inequality.

## A separate absolute bound

Use $V\ge7726610880$ with the original proposal cap and all three
multiplier branches. An absolute ceiling in billionths bounds
$10^9\sum_h w_h D_h$. It has different units from $k$, which is a
coefficient multiplying a variance divided by a price gap.
