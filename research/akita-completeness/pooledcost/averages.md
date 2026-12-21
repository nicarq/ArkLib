# Approximating the original cost from both sides

Fix the [original experiment](law.md#what-is-averaged). Keep the reached
mass and freeze the entire prefix, including its setup. Take $k\ge1$
independent copies of the **whole** conditional raw proposal $P$. Each
copy retains its own shared masks, point, stops and all 512 correlated
columns. These copies are a device for integration. They consume no
protocol retries and add no proof bytes.

Write $b=\beta V$, $\alpha=3/5$, $\beta=37/25000$,
$C=(S-\alpha V)_+$ and $r=\gamma m(x_D)/g$. Thus $0\le P\le C$.
With $\bar P_k$ the sample mean, let
$$
 D_k=r\,\mathbb E(\bar P_k-b)_+,\qquad
 D=r(\mathbb E P-b)_+.
$$
At each prefix $D\le D_{k+1}\le D_k$. The first inequality is Jensen.
For the second, average the $k+1$ means obtained by deleting one copy
at a time, apply Jensen and take expectations.

Two copies already recover some of the credit lost on single draws.
For $U_i=P_i-b$, the exact saving is
$$
 D_1-D_2=r\,\mathbb E\min\{(U_1)_+,(-U_2)_+\}.
$$
Indeed the difference of the two hinges before averaging is half
the canceled magnitude when the signs differ, and zero otherwise.
Exchangeability gives the displayed orientation. Drawing a fresh
prefix for the second copy would change this identity.

## The largest possible error given the cap and credit

If $b=0$ or $b\ge C$, the error is zero. Otherwise put $p=b/C$ and
$\ell=\lfloor kp\rfloor$. Then
$$
 0\le D_k-D\le r C p(1-p)\Pr[\operatorname{Bin}(k-1,p)=\ell]
       \le \frac r2\sqrt{\frac{b(C-b)}{k}}. \tag{1}
$$
The first upper bound is attained by a law on $\{0,C\}$ with mean
$b$ in the abstract class of bounded variables. Attainment for the
physical sampler is unknown.

To prove (1), let $\mu=\mathbb E P$. When $\mu<b$, increase each
copy to $P+(C-P)(b-\mu)/(C-\mu)$. This can only increase the positive
hinge and leaves the hinge of the mean zero. When $\mu>b$, the gap
before multiplication by $r$ equals $\mathbb E(b-\bar P_k)_+$.
Reduce each copy to $bP/\mu$, increasing that negative hinge.
Both reductions preserve independence and give mean $b$.
Now replace each copy in turn by an endpoint draw whose conditional
mean equals the old value. Use independent rounding coins. Convexity
can only increase the hinge, and the resulting sum divided by $C$
has law $B_k\sim\operatorname{Bin}(k,p)$.

Let $B_{k-1}$ count the first $k-1$ successes. Counting each
successful trial separately gives
$$
 \mathbb E(B_k/k-p)_+
 =p\Pr[B_{k-1}\ge\ell]-p\Pr[B_k>\ell]
 =p(1-p)\Pr[B_{k-1}=\ell].
$$
The positive part of a centered variable has mean half its mean
absolute value. Cauchy–Schwarz and the binomial variance give the
second upper bound in (1).

## A uniform scale for the remaining integral

Let $I_k$ and $I$ integrate $D_k$ and $D$ over the same reached
prefixes. Their total mass is at most one. Use $m(x_D)\le5$ and
maximize $\beta V(S-(\alpha+\beta)V)$ on $0\le V\le S/(\alpha+\beta)$.
Outside this interval the gap vanishes. Thus
$$
 0\le I_k-I\le
 \frac{5\gamma S}{4g}\sqrt{\frac{\beta}{(\alpha+\beta)k}}
 \le\frac{0.154866522}{\sqrt{k}} .
$$
At $k=2^{22}$ the gap is at most **75,619 billionths**. This bounds
only the error in replacing one expectation by another. It supplies
neither a value for $I_k$ nor a confidence interval for an empirical
estimate. A rigorous upper bound for $I_k$ applies to $I$ directly.
A lower bound for $I_k$ transfers after subtracting the error.

For the [raw mask test](../fourword/residual/envelope.md), equation
(4) also holds with the mean of $k$ copies of $T'$ at the same
prefix in place of $T'$. Conditional Jensen gives the same upper
comparison since that mean has the original conditional expectation.
The exceptional mass and earlier selection factor are paid once.
The resulting upper bounds decrease with $k$ by the same deletion
argument. The numerical error above applies to the actual $P$ only.

[The arithmetic replay](averages.py) checks the exact rounding and
compares the formula against direct integer convolutions for 395
law and credit combinations at batch sizes 1 through 12. It includes
endpoint equality and the two-copy saving. [Output](averages.log)
is checked by `bash check.sh --kernel`. The proof here is written.
