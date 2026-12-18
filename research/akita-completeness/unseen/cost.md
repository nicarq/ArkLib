# A sixth-moment condition for earlier folds

## Event and estimates

Use the [earlier prefix experiment](../score/argument.md#the-event). $I$ is reaching the L2 search, $J$ reaching L3, $H$ exhausting all 4,096 L3 coefficient attempts. The target here is the **joint** probability $\Pr[J\land H]$ for a fixed admitted root and ordinary query chosen independently of the ideal setup and coins.

Use the earlier [column prices](../score/argument.md#a-price-that-respects-the-physical-column), [surcharge $D$](../score/exceptions.md#pay-for-the-excess) independent of T2, and [choice rules](../score/argument.md#a-test-using-fewer-actual-images). Let $T$ be the score using the rounded grid means for designated images and actual clipped costs elsewhere. Define $B_M$ to mean $T+D\le M$ with all retained cells at most 7,616. Let $A_0$ mean that a [previous conditional bound](../score/argument.md#retaining-a-previous-conditional-bound) for the same event already gives at most 0.9%. All tests precede the L2 search.

| Designated images | Applicability | Actual images read by $B_M$ | Remaining test |
|---:|---|---:|---|
| 126 | Every fixed admitted input | 174 | Retained cutoff and $T+D\le M$ |
| 296 | [Spanning class](../response/prices.md#the-spanning-class) | 4 | Retained cutoff and $T+D\le M$ |
| 300 | [New classes](argument.md#claim-and-scope) | 0 | $D\le M-464738597680$ |

For a fixed choice of plan, add the following quantities in parts per million to $\Pr[I\land\neg B_M]$. The last column instead adds to $\Pr[I\land\neg B_M\land\neg A_0]$ at the indicated budget. Using the fallback can again require actual image data.

| Images | 470 billion | 480 billion | 490 billion | 500 billion | 505 billion | With fallback |
|---:|---:|---:|---:|---:|---:|---:|
| 126 | 7,787 | 8,304 | 8,869 | 9,488 | 9,821 | 9,446 at 490 billion |
| 296 | 7,838 | 8,363 | 8,936 | 9,567 | 9,906 | 9,384 at 480 billion |
| 300 | 7,847 | 8,372 | 8,947 | 9,580 | 9,920 | 9,421 at 480 billion |

For example, in the last plan at 470 billion,
$$
 \Pr[J\land H]\le\Pr[I\land D>5261402320]+0.007847.
$$
The event on the right can be evaluated from $S_2$ alone. The [five fixed examples](rates.log) all satisfy $D<2$ billion. They do not bound its probability.

## A tighter scalar inequality

Use the earlier notation $a=18/25$, $b'=(200/199)(7/2500)$, $K=509440000000$, $g=K-aM$, $p_*=b'M/g$, $c=b'K/(ag)$ and $h=a/g$. Write $z$ for the conditional exhaustion probability less the small power $\tau=(199/200)^{4096}$, floored at zero. The [normalization](../score/Prefix.lean) gives
$$
 (1-d)(z-p_*)\le cd
$$
if the total cost including the surcharge is at most $M+d/h$. At all budgets here $p_*\ge c/5$ and $0<c\le7/500$. The following polynomial is convex, nonnegative and bounds $z$ everywhere:
$$
    f(d)=p_*+c(d+5d^2/4)+5d^6/4.
$$
For $d\ge0.97$ the last term alone exceeds one. Below this point it suffices to show $c(5d-1)\le5(1-d)d^4$. This is immediate through $d=1/5$. On each remaining interval $[u,v]$ compare $(7/500)(5v-1)$ with $5(1-v)u^4$. The endpoints in hundredths are 20, 28, 44, 75, 96 and 97. [reserve, reciprocal, support and prefixBound](Binary.lean) check the implications over the reals.

For the optional fallback use $\ell=0.009$ and budgets with $p_*<\ell$. Completing the square gives
$$
   \max(\ell,f(d))\le
   \ell+\left(5c/4+c^2/(4(\ell-p_*))\right)d^2+5d^6/4.
$$
Call the coefficients of the chosen upper polynomial $c_0,c_1,c_2,c_6$ in ascending order.

## Price each part separately

Each designated part has centered cost $Z_i$ as in [the shared-setup averaging argument](../score/argument.md#averaging-with-a-shared-setup), with zero used on a zero-source branch. The 300 plan adds the two pairs to the 296 plan. Each pair has type zero throughout. On a passing prefix the total cost is at most $M+\sum_i Z_i$. For the fallback test apply its polynomial also on $A_0$, where every argument works.

For each part let $m_{ik}$ be the maximum of the previous [integer moment bounds](../score/tariff.py) over all allowed placements, for $k=1,2,6$. Use fixed positive weights $w_i$ proportional to $1+\lfloor\sqrt{m_{i2}}\rfloor$ and summing to one. Apply convexity with arguments $hZ_i/w_i$. The cost for one part is nonnegative, so all other pass conditions can be dropped before using that part's own uniform comparison. No signed term is dropped in isolation. Put $A_k=\sum_i m_{ik}/w_i^{k-1}$. The constant for $n$ designated images is at most
$$
 \frac{251}{250}\rho
 \left(c_0+\sum_{k=1,2,6}c_k h^k A_k+8n p_{\rm cut}\right)
 +2^{-77}+\tau,\qquad \rho=\frac{q}{q-99\cdot1280}.
$$
Here $p_{\rm cut}$ is the single-cell grid cutoff probability. The rank charge includes the [new comparisons](argument.md#step-3-the-binary-list) within the [earlier reservation](../response/prices.py). The factor $251/250$ is for L0 and L1. The L2 transfer already appears in $b'$. [rates.py](rates.py) checks all entries as fractions, rounding up at the end.

## Charge exceptional prefixes directly

This gives a sufficient condition for the 1% diagnostic that avoids a separate Markov estimate for large scores. Set $M=M_0=464738597680$, the sum at all rounded means. Use $G=I$ without fallback or $G=I\land\neg A_0$ with it. Write $C$ for passing the retained cutoff, automatic in the 300 plan. Define
$$
        Y=1_{G\land C}\,(T+D-M_0)_+ .
$$
Use zero on missing prefixes. For 300 without fallback, $Y=1_I D$. All moments of $Y$ are under the **actual** law of the earlier shared setup and first passing draws.

On $G\land C$ and off the charged designated exceptions, use $M_0+Y+\sum Z_i$ as the upper cost. Give $Y$ weight $s$ and the other parts weights $(1-s)w_i$. This application of convexity takes place before averaging. If $\|Y\|_6\le L$, then $\mathbb E Y^k\le L^k$ for $k=1,2,6$. Use that inequality directly for this one part. It needs no uniform comparison. For a convenient upper bound, multiply its nonnegative expectation by the same factor $(251/250)\rho\ge1$. The previous formula therefore works with
$$
          A_k\ \longleftarrow\ \frac{A_k}{(1-s)^{k-1}}+\frac{L^k}{s^{k-1}}.
$$
Add $\Pr[G\land\neg C]$ separately. The estimates below use at most 100 per million for that event in the 126 and 296 plans. This input is still open. No cutoff probability is assumed for the 300 plan.

| Images | Fallback | Sufficient $L$ in billions | $s$ | Result in ppm if the inputs hold |
|---:|---|---:|---:|---:|
| 126 | Yes | 27 | 0.70 | 9,985 |
| 296 | Yes | 19 | 0.48 | 9,979 |
| 300 | Yes | 20 | 0.47 | 9,984 |
| 126 | No | 36.9 | 0.73 | 9,999 |
| 296 | No | 32.4 | 0.57 | 9,994 |
| 300 | No | 32.8 | 0.56 | 9,993 |

The [earlier sufficient condition](../score/exceptions.md#explicit-sufficient-estimates-on-earlier-folds) bounded a sum of local eighth norms by 9 billion or 5.5 billion with fallback. By the triangle inequality and monotonicity of norms that implies the new sixth-norm condition in the corresponding plan. The reverse is unnecessary. In particular, retained blocks with positive and negative deviations can now cancel before taking the positive part. Neither the new norm bounds nor the retained cutoff estimates have been proved for all honest inputs. The 1% diagnostic covers only L3 exhaustion.
