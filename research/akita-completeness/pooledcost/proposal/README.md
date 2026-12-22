# A test on one actual proposal

Fix an admitted input and ordinary query before the [shared ideal setup](../../historymass/README.md#experiment), with no rank or activity condition. Keep the direct [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), including the same addresses, first successes, masks, points, six radix-eight slots, caps and stops. Write $H_3$ for reaching the L3 search and exhausting all 4,096 attempts.

For a passing L2 proposal let R be the [signed sum of 102 image scores](../bridge/README.md#what-to-measure) and let
$$
 V=\frac{\sum_j c_{i(j)} R_j^6}{512\cdot10^{26}}.
$$
Here $R_j$ uses the [low, middle, high and opening energies](../separate/prices.md#two-measured-quantities) of **that one proposal**. Its opening term appears only in classes 0 and 1. The quantity V can greatly exceed its conditional mean $\mu$. Every column uses the same masks and the same point. R is already fixed at the L2 prefix.

For $c=.250$ let $G_c$ be the event that a passing proposal satisfies at least one of the following 135 inequalities:
$$
 \lambda\ell V+a\alpha(B+R+c)\le d,\qquad B=19190611/32000000.       \tag{1}
$$
Use each of the [nine triples](../separate/prices.md#comparison-for-a-single-price) $(\lambda,a,d)$ with each of the [fifteen pairs](../population/coefficients.log) $(\alpha,\ell)$. For example, any row here suffices. Compare both entries of the row on the same draw.

| R at most | V at most |
|---:|---:|
| −.100 | .893544 |
| .000 | .578223 |
| .100 | .380824 |
| .200 | .237397 |
| .300 | .140283 |
| .400 | .069646 |
| .500 | .028687 |
| .600 | .001900 |

Under the original selected law,
$$
 \Pr[H_3\cap G_{.250}]\le \mathbf{.000483687}.
$$
For the remaining term take a single raw proposal at each of L0, L1 and L2, retaining the stops. Write $D_c$ for reaching L2, passing that proposal and failing **all** inequalities (1). Then
$$
 \Pr[H_3]\le .000483687+\frac{1000421}{995000}\Pr_{\rm raw}[D_{.250}].
$$
**A raw mass at most .003497259 would suffice for .004. This mass remains unknown.** Counting only the eight displayed sufficient rows gives a larger failure event and is also valid.

## What has been charged

Write $A^*=B+C^*+R$ as in the [rotation comparison](../rotations/README.md#removing-the-198-covered-images). On the actual reached measure the [covered tail calculation](tail.md) bounds the mass with $C^*\ge.250$ by **.000466044**. The [population price](../population/prices.md) discards at most .000002307 more. Both payments are made before the L2 attempt multiplier.

Here are alternative choices of c. Each row applies separately. Use the same (1) with that c. The complete [table](cutoffs.log) also evaluates 106 values of $c+R$. The covered mass and joint probabilities are upper bounds. The last column gives a sufficient condition.

| c | Covered mass | $\Pr[H_3\cap G_c]$ | Sufficient $\Pr_{\rm raw}[D_c]$ |
|---:|---:|---:|---:|
| .180 | .003907692 | .003925335 | .000074260 |
| .200 | .001942198 | .001959841 | .002029103 |
| .220 | .001050639 | .001068282 | .002915831 |
| .250 | .000466044 | .000483687 | .003497259 |
| .300 | .000145503 | .000163146 | .003816063 |
| .350 | .000056545 | .000074188 | .003904539 |
| .400 | .000026850 | .000044493 | .003934073 |
| .500 | .000010346 | .000027989 | .003950487 |

## A common price before integrating the point

Fix a retained prefix with $C^*<c$, then fix all the raw L2 masks. Use q from [the population calculation](../population/prices.md) as the upper rejection probability for one L3 attempt, zero at failures. At the still random point set
$$
 W=1_{G_c}q^{4096},\qquad p=\mathbb E_{\rm point} W,\qquad
 \delta=1/65536,\quad r=.997296.
$$
Suppose $p>\delta$. Since $Wq\ge W^{1+1/4096}$, Jensen and $r^{4096}\le\delta$ give
$$
 \mathbb E_{\rm point}(Wq)> rp.
$$

On a passing point define S to be the column average of the [new charges $y_k$](../population/prices.md#the-shared-point). In classes 0–3 these are the point's actual upper prices. In class 4 use the two eight-column payments from the fixed masks, including the 513 payment on a large column. These two payments bound the **weighted** point average by the hinge comparison at the common p. Thus
$$
 \mathbb E_{\rm point}(Wq)\le\mathbb E_{\rm point}(WS).
$$
The value of S on failures is irrelevant. In particular this comparison does not make the actual opening in class 4 deterministic.

The [135 supporting inequalities](../population/prices.md#new-supporting-inequalities), before multiplying by W, bound that **same S** on each pass. With $b=.997$ they give
$$
 S\le r+b\left(\lambda\ell V + a\alpha A^*-d\right)
$$
for all 135 choices. Indeed the sum of the intercepts with the physical fractions is at most $r-bd$, the five response weights are unchanged, and the class-4 charge used here is exactly the one in those numerical inequalities. The choice that witnesses (1) may depend on the point. On $W>0$, it gives $S\le r$ since $A^*\le B+R+c$. This contradicts the strict inequality for the point average. Consequently $p\le\delta$. Minimizing separately integrated bounds on $\mathbb E(WV)$ would not justify a point-dependent choice.

Pay $\delta$ once over the whole remaining reached mass and apply [first-success transport](../balanced/opening.md#the-measure-before-the-point) at L2, costing $200/199$. For the complement use $q^{4096}\le1$, the same L2 transfer, and the [earlier multiplier](../guards.md) of 1.000421 on the nonnegative remaining indicator. The indicators use only the setup, selected values and fresh continuation. No counter or discarded tape enters. The product is $1000421/995000$.

## Verification

[SquareTangent.restrict](../pool/modules/SquareTangent.lean) proves the finite mean contradiction under the survival, comparison and pointwise hypotheses. The same file checks the squared cubic tangent, the weighted inequality and the two numerical implications. [cutoffs.py](cutoffs.py) reconstructs each exact d and searches the finite list for each displayed V threshold, rounding down with strict slack. Run `bash pooledcost/check.sh --kernel` from the [research root](../../README.md). The connections to the sampling law, the analytic estimates and executable checks are outside the conditional Lean results.
