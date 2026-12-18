# From one unselected L3 draw to the two-level bound

This calculation holds for each admitted root and ordinary query fixed independently of the ideal setup. Use [equation (154)](../refs/akita.txt#L4526) with $N=4096$. The objective here is the joint contribution of L3 and L4 nonce exhaustion. Other failures remain separate.

## What to measure

Take the full history $h$ just before L3 attempts, retaining its reach indicator $R$. Fix any auxiliary coins needed to evaluate downstream input quantities if doing so preserves the independent identical proposal law. Otherwise integrate fresh downstream coins **conditional on the proposed success**. Let $q$ be one L3 failure probability at that history, $p=1-q$, and $A$ the event that one fresh L3 proposal passes.

Use $\eta=646/10^6$. A legal successor is covered when $E\le25033103$ or it satisfies the [sufficient correlated-input condition](cut.md#admission-above-the-mean). Write $x(h)$ for the probability that **one raw L3 proposal** passes, reaches L4 if used as the successful draw, and produces an uncovered successor. Thus $0\le x\le p$. A more economical choice charges each such success by $(f-\eta)_+/(1-\eta)$, where $f\in[0,1]$ is a valid upper bound on that successor's L4 exhaustion probability. This makes a partially covered input less expensive. Both definitions retain the correlations between response, setup, partials and images.

Define the two unconditional prices
$$
 U=\mathbb E[{\bf1}_R q^N],\qquad X=\mathbb E[{\bf1}_R x].
$$
For $G(q)=1+q+\cdots+q^{N-1}$ the joint failure at the fixed reached history is at most
$$
 q^N+G(q)(\eta p+(1-\eta)x)
 =\eta+(1-\eta)(q^N+G(q)x).
$$
Indeed the first $j$ previous failures contribute $q^j$ to use of the next draw. This assumes fresh independent nonce attempts at that history and a downstream law determined by the successful candidate, independent of earlier rejected draws. When the downstream rule also depends on the nonce index, take a common upper bound on $x$ for each candidate index. The relation $G(q)p=1-q^N$ includes $p=0$.

## A sharp linear charge

For any fixed pivot $0\le t<1$ put
$$
 a=\frac{1}{(1-t)^{N-1}(1+(N-1)t)},\qquad
 b=\frac{N}{1+(N-1)t}.
$$
Convexity or Bernoulli's inequality at $q=1-t$ gives $a q^N+b(1-q)\ge1$ and $a\ge1$. The inequality
$$
 q^N+G(q)x \le a q^N+b x
$$
is affine in $x$. It holds at zero by $a\ge1$ and at $p$ by the preceding inequality. It is tight at $p=t,x=p$. This proof has no division by the success probability. Integrating over reached histories gives
$$
 \boxed{\Pr(H)\le \eta\Pr(R)+(1-\eta)(aU+bX)}
$$
where $H$ is L3 exhaustion or subsequently reaching L4 and exhausting there. The coefficient multiplying $X$ need not be the full 4,096. [tangent](AdmissionLaw.lean#L185), [jointLoss](AdmissionLaw.lean#L207) and [averageLoss](AdmissionLaw.lean#L218) prove the algebra, using $\Pr(R)\le1$ in the last step.

## A diagnostic for the missing term

These are **sufficient targets**, not measurements of $X$. Take a 1% two-level diagnostic for comparison with prior work. It has no status as a protocol requirement. The [exact calculation](selection.py) chooses one pivot per line and rounds the allowed $X$ down to parts per billion. Every line uses $\Pr(R)\le1$.

| Source for $U$ | Upper bound used for $U$ | $4096t$ | Sufficient $X$, ppb |
|---|---:|---:|---:|
| [All roots](../slices/README.md) if the remaining L3 term vanishes | 0.005112 | 0.605 | 1,382 |
| Same, if the remaining term is at most 0.001 | 0.006112 | 0.427 | 973 |
| [First nonperiodic placement](../sidelaw/README.md) | 0.006058 | 0.435 | 994 |
| [Second nonperiodic placement](../sidelaw/README.md) | 0.006514 | 0.362 | 828 |

For general roots we currently have the [earlier bound](../slices/README.md#what-this-establishes) $U\le0.005112+\Delta$ with $\Delta=\Pr[I\land T+D>400000000000]$ in that calculation's notation. Both $\Delta$ and $X$ are unknown in general. For instance, proving $\Delta\le10^{-3}$ and $X\le973\cdot10^{-9}$ would suffice for this diagnostic. The L3 and L4 tests must use the same request and experiment. A count over possible root assignments does not control either probability for an individual fixed request.

For a much smaller overall target use the [sharper conditional prices](orbit.md#retrying-and-integrating) inside $x$ with a correspondingly smaller $\eta$, even zero. The above numerical allowances no longer apply. The [preselection](prefix.md) and [adaptive support](adaptive.md) estimates bypass the diagnostic entirely for the indicated classes.
