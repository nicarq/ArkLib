# Using the mean on the retained set

Use [the same support assumptions and table](README.md) with [$A^*=B+R+C^*$](../envelopes/history.md#common-bound). Here $A^*$ enlarges the designated structural zeros and the earlier A does not. The bound on m is on the retained integral of $\mu$ with the **original** weights, including in [the last eight columns](integration.md#direct-recovery-of-the-original-block-29). Intersect the two retained sets. Their lost mass costs at most $e=2308/10^9$, charging the full one billionth from the activity comparison even where the exceptions overlap.

## Two separate events

On the common retained histories use $T=200/199$, $\delta=1/65536$ and any single line $Q-a'x$ of [the history calculation](../envelopes/history.md#common-bound). For any $A^*\le u$ with $Q-a'u>0$ we have $p\le\mu/(Q-a'u)$. Integrating and adding the full losses gives
$$
 \Pr[H_3,\ A^*\le u]\le e+T(\delta+m/(Q-a'u)).
$$
For $R\le s$ use the [weighted squared cubic](../envelopes/history.md#one-line-and-two-means) with cutoff s. The clipped test K costs $K_0$ and the denominator is $D=Q-a'(B+s+t)>0$. We get the second estimate below. Each event stands alone.

| Support | u | Joint with $A^*\le u$ | s | Joint with $R\le s$ | Sufficient $\int(R-.150)_+$ |
|---|---:|---:|---:|---:|---:|
| All active | 1.053904 | .003999998 | .273 | .003971708 | .000495173 |
| At most 23 missing | 1.042482 | .003999997 | .262 | .003980982 | .000449687 |
| At most 47 missing | .964618 | .003999986 | .184 | .003983077 | .000139756 |
| $h=8$ placement tests | .987507 | .003999991 | .207 | .003982857 | .000230907 |
| $h=8$ and isolation | 1.069594 | .003999987 | .289 | .003977642 | .000557582 |
| $h=7$, isolation and two with nine | 1.047195 | .003999988 | .266 | .003967409 | .000468458 |

Specifically,
$$
 \Pr[H_3,\ R\le s]\le e+T\delta+K_0+Tm/D .
$$
The last column uses a **different** value $s=.150$ with K and D recomputed. Use the same formula for the whole event with $a'\int(R-s)_+/D$ added. The sufficient upper bound is rounded down in billionths. This integral uses the original reached measure. Its value is open.

[limits.py](limits.py) computes the two joint bounds and the last column for the full [list of profiles](limits.log). It picks a line using the largest admissible value of u, then checks the cut s by recomputing the full price at that cut. The trial formula for s only proposes a candidate. A negative tail entry means no test is listed there.

## The scaled response fee

For $0<\ell\le1$ the clipped fee $\min(1,\Phi(\ell\mu))$ can use the [event grid](integration.md#from-means-to-x) with $\ell a(p)$ in place of $a(p)$. Each term bounding a hinge on an interval has its factor $p_i a(p_i)$ multiplied by $\ell$. The other factor $(1-x/b_i)_+$ can only decrease since the new $b_i$ is no larger, including the final interval with $b_i=L$. This also holds for zero upper averages by taking the whole product to be zero. The coefficients in the hinge sum are nonnegative.

Consequently, when the original **computed upper bound** is X billionths, the scaled fee is at most $1+\lceil\ell(X-1)\rceil$ billionths, including the unscaled loss. This inference uses the saved bounds before clipping. It would not follow from an inequality for the actual unscaled clipped fee alone. The [new table](limits.log) uses $\ell=.655$, giving .001302538 with all rows active and .002554429 with at most 47 missing. The corresponding [image coefficient](../population/coefficients.log) is .795.
