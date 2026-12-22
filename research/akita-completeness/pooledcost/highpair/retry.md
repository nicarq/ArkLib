# Paying for the same high draw across all tests

Use [the common point calculation](../balanced/opening.md) and keep its enlarged one-attempt price q, equal to zero on failure. For a fixed earlier history and the entire L2 mask tuple let $p=\mathbb E_{\rm point} q^{4096}$. This p is measured **before** drawing the common point. Remove the same earlier exceptions, so
$$
 \Pr[H_3]\le e+F\,\mathbb E_{\rm raw} p,\qquad
 e=205/10^{12},\quad F=1000421/995000 .
$$
The comparison also holds with a restriction to C known at the masks on both sides of the transfer. The remaining expectation retains its original mass.

## Moving the point threshold

Let $\delta=2^{-24}$. Use all intervals
$$
 [x,y]=[j, j+1]/(64\cdot2^k),\quad
 64\le j<128,\quad 1\le k\le24 .
$$
For each of the [24 opening schedules](../balanced/intervals.txt) let l denote its original lower endpoint. Retain the same two opening rates, $L=16384$ and all payments. The charges for nonopening columns are constant at fixed masks. Suppose $p\in[x,y]$.

On a block of eight with rate N, take its old integer c, guide $X_*$ and grid random variable $Z=\sum_j z_j$. The [original table calculation](../balanced/opening.md#obtaining-the-point-prices) gives
$$
 \rho\,\mathbb E b^{Z-c}\le l,\qquad b=(N+1)/N .
$$
Choose an integer h, possibly negative, satisfying $l b^h\le x$. Use threshold $c-h-N$ and payment $c-h+8$ in ticks. By the same convex hinge comparison,
$$
 \mathbb E_{\rm point}(X_* -c+h+N)_+
 \le \rho\,\mathbb E_{\rm grid}(N+Z-c+h)_+
       +\epsilon(8\cdot1100 L+N+h_+)
 \le p(N+8).
$$
Indeed the grid term is at most $N l b^h$ by the [integer hinge inequality](../pool/modules/GridRetry.lean). The error fits $8x$ by integer comparison for every h used here. The old nonnegative c and original guide cap suffice for the error term. This works whether p is above or below l. The search for h uses the original upward-rounded binary powering, and the final comparison checks the returned integer. The proof needs no claim about maximality. Each of the 10 first-band blocks has the same h, denoted by $h_0$, and each of the 20 second-band blocks uses $h_1$.

Choose $r\ge0$ with $r^{4096}\le x$. Summing the [survival inequality](../pool/modules/RetryGate.lean) with the new payments gives
$$
 512Lr +10h_0+20h_1\le \sum_j v_{i(j)}(x_j)
$$
in the old prices, for **each** of the 24 schedules. Here $x_j=50\lceil(d_j+H_j)_+/50\rceil$. There is a passing point since p is positive. Binary terms have already been enlarged, so the response values in this inequality are the fixed ones at passing points.

For each shift s in [the tests](README.md), reuse the positive slope $a=v/w$ of [the initial comparison](../balanced/events.md#per-interval-lower-bounds). With $g_s(z)=(z-49-s)_+^4$ let
$$
 t=\sum_i n_i\max_{0\le z\le120000,\ 50\mid z}
                   (w v_i(z)-v g_s(z)).
$$
The counts $n_i$ are 80, 160, 32 and 240. The slopes are selected with the older radii. After that selection the maximum uses **every** knot. Thus
$$
 \frac1{512}\sum_j(d_j+H_j-s)_+^4\ \ge\
   \frac{w(512Lr +10h_0+20h_1)-t}{512v}.
$$
Take the maximum over the 24 bounds and zero. Write $b_{x,s}$ for its fourth root rounded down to a multiple of 0.001. [retune.py](retune.py) checks the radius with integer powers, the shifts and errors with upward-rounded powers and the roots by bracketing. It records a [digest of all 1,536 rows](retune.log).

## Integrating the high price

Let $K_c$ be the [raw upper bound](proof.md) for the positive fourth norm above center c. For $A=\|H\|_{4,j}$ on one draw, take
$$
 f_c(A)=(A-c)_+^4/K_c^4\quad(c\ge0),\qquad f_{-1}(A)=1 .
$$
By the triangle inequality $(A-c)_+\le\|(H-c)_+\|_{4,j}$. The joint column calculation thus gives $\mathbb E_{\rm raw} f_c(A)\le1$ at every listed center. The constant uses only mass at most one. Let $P(A)=\sum_c \lambda_c f_c(A)$ with the nonnegative weights for one row in [picks.txt](picks.txt). That file contains an increment t followed by pairs of center and weight in units of $10^{-12}$. In particular $\mathbb E_{\rm raw}P(A)\le\sum_c\lambda_c$. This one charge covers the union of all five tests.

Write $v_s$ for the original five thresholds and $w_s=v_s+t$. On the interval $[x,y]$ the triangle inequality gives $b_{x,s}\le T_s+A$ for every s. Thus if **any** test holds,
$$
 A\ge g_x=\min_s(b_{x,s}-w_s).
$$
[gates.py](gates.py) checks $y\le\delta+P(g_x)$ for every interval by rational arithmetic. Since P is increasing, $1_C p\le\delta+P(A)$, also when $p<\delta$. In the bound on $\Pr[H_3\cap C]$ use the unselected mask version of C on the raw side of the transfer. The numerical candidates were found using linear optimization. Only the verified inequalities and nonnegative weights are used.

## What remains outside the tests

On each raw draw define
$$
 J=\max_{[x,y]}\left(y-\delta-P\left(\max_s(b_{x,s}-T_s)\right)\right)_+.
$$
Use zero on earlier stops. This quantity uses the same pre-point data as the tests and has no observed high energy. On any interval containing p the inner maximum is at most A. It follows that $p\le\delta+P(A)+J$ everywhere. On C that maximum is at least $g_x$ on **every** interval, so $J=0$. Hence
$$
 0\le J\le 1_{\{R_2,C^c\}},\qquad
 \Pr[H_3]\le e+F\left(\delta+\sum_c\lambda_c+\mathbb E_{\rm raw}J\right).
$$
For example t = 1,187 uses $\sum_c\lambda_c=1999511431/10^{12}$. A raw expectation at most 0.001978753 would suffice for the unrestricted target. A joint bound on C leaves this last expectation unresolved.
