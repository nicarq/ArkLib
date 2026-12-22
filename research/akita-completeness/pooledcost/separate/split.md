# Separating the two expectations

At a reached prefix use [inequality (3)](prices.md#comparison-for-a-single-price) for the same p, $\mu$ and A. Put $T=26/25$. Take $G(j/50)$ for $0\le j\le52$ from [curve.txt](curve.txt) in units of $10^{-5}$. Interpolate linearly, extending the last segment with the same slope. The schedule is nonnegative, increasing and convex.

On each interval of length $1/50$ up to T, [offers.py](offers.py) exhibits one of the nine triples $(\lambda,a,d)$ with
$$
 G(x)(d-ax)\ge\lambda>0
$$
at both endpoints. The product is concave on that interval, so both the inequality and positivity of $d-ax$ hold throughout. We have $p\le G(A)\mu$ if $A\le T$. For larger A use the last triple with $d$ rounded down to $99506727359/10^{11}$, $a=9047/10000$, $\lambda=3$. By $p\le1$,
$$
 p(d-aT)\le 3\mu+a(A-T).
$$
The endpoint check still holds with the smaller d. Thus throughout the range
$$
 p\le G(A)\mu + (A-T)_+/D,\qquad
 D=d/a-T=5417927359/90470000000.
 \tag{4}
$$
The rational implications are [SeparateRetry.chord and divide](../pool/modules/SeparateRetry.lean).

## An additive comparison

Set $n_0=0$ and use the 30 increasing entries in `LIMITS` in [separation.py](separation.py) divided by $10^6$ as $n_i$. Set $\beta_i=G((22+i)/50)$ for $1\le i\le30$. Define
$$
 \begin{aligned}
 u_i(x)&=(\min(x,n_i)-n_{i-1})_+,\\
 \Phi(x)&=\sum_i\beta_i u_i(x)+\beta_{30}(x-n_{30})_+,\\
 \Psi(A)&=\sum_i(n_i-n_{i-1})(G(A)-\beta_i)_++(A-T)_+/D.
 \end{aligned}
$$
Both functions are increasing and convex on the nonnegative reals. If $\mu\le n_{30}=.04$, then $\sum_i u_i(\mu)=\mu$. In each piece use
$$
 u_i(\mu)G(A)\le \beta_i u_i(\mu)+(n_i-n_{i-1})(G(A)-\beta_i)_+.
$$
If $\mu>.04$, then $\Phi(\mu)\ge\Phi(.04)>1$. In either case
$$
 p\le\min(1,\Phi(\mu))+\min(1,\Psi(A)).
$$
This uses only $p\le1$ and nonnegativity when one of the fees reaches one. [SeparateRetry.split, clip and combine](../pool/modules/SeparateRetry.lean) show these steps including the average in (1). The unclipped functions retain convexity and bound the clipped costs from above. When a prefix restriction $A\le a\le T$ is known, (4) gives the direct bound $G(a)\sum_h w_h\mu_h$ on the retained sum of p. For the rank results use the retained prefixes after removing the exceptions as specified below, including for this linear estimate.

## Exceptional prefixes

For [the rank estimates](response.md), set the proposal fees to zero on the removed prefixes when bounding the sum of p. To count **all** prefixes in the reported X itself, the loss has to enter its ceiling as well. [The integration](separation.py) includes the opening and local loss on those prefixes in X. A discarded prefix costs at most one in X. For the unconditional comparison (1) we can drop any such restrictions on its right by nonnegativity. Y is always valid with all reached prefixes.
