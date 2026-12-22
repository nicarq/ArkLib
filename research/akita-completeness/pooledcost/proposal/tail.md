# How often the covered sum is large

Use [the 198 covered images](../bridge/comparison.md#the-tests) with the [row 9 enlargement](../rotations/README.md#removing-the-198-covered-images). Their actual centered sum $C^*$ satisfies
$$
 C^*\le \sum_j(v_j+e_j),\qquad e_j\ge0,\qquad
 w_j>0,\qquad \sum_j w_j\le1.
$$
Use the exact group assignments, quadratic or whole and half terms $v_j$, corrections $e_j$ and positive weights $w_j$ from that calculation. On a structural zero the enlarged score is still nonpositive, so $v_j=e_j=0$ is valid. No other term has been enlarged.

## A supporting line from a square

For a row $(1000c,a,b,d)$ of `CUBICS` in [cutoffs.py](cutoffs.py) set
$$
 t=20c,\qquad H(x)=a+bx+dx^2+1000x^3,\qquad
 P(x)=H(x)^2/H(t)^2,\qquad m=40H'(t)/H(t).
$$
The checker verifies $H(t)>0$, $0<m\le44$ and $d+1000(3t-20/m)\ge0$. These imply, for every real x,
$$
 P(x)\ge \max\{0,1+m(x/20-c)\}.
$$
Indeed the line is nonpositive through $t-20/m$. Above that point,
$$
 H(x)-H(t)-H'(t)(x-t)=(x-t)^2(d+1000(x+2t))\ge0.
$$
Use $H(x)^2\ge 2H(t)H(x)-H(t)^2$. This is [SquareTangent.tangent](../pool/modules/SquareTangent.lean). Convexity of the square on the entire real line is unnecessary.

With $K=P(0)(1-\sum_j w_j)+\sum_j(w_jP(20v_j/w_j)+44e_j)$ this gives
$$
 K\ge 1+m\left(\sum_j(v_j+e_j)-c\right)\ge1+m(C^*-c).
$$
As $K\ge0$, the desired event satisfies $1_{\{C^*\ge c\}}\le\min(1,K)$. The implication at the threshold is [SquareTangent.covered](../pool/modules/SquareTangent.lean).

## Integration

Use the [same comparison on the reached law](../bridge/comparison.md#comparison-on-the-original-output-law) at $u=1$. The earlier test has the same degree bound six, the same $J^2$ correction, the same support constraints and constant term treatment. Groupwise nonnegativity holds by the square. Take signed polynomial coefficients when computing independent grid means. Take the **absolute value of every coefficient**, including the new fourth and fifth degrees, for both Fourier bounds in [allowance.partial](../bridge/allowance.py). The resulting ratios pay for the window tests at the new norms. Retain the full earlier excluded mass on the clipped integral. The estimates use no joint grid law across different groups.

For $c=.250$, $H(x)=826-1795x-900x^2+1000x^3$ and $m<27.220$. The five terms in the upper bound are the base, whole and split increment, window increment, response increment and combined loss. Rounded upwards individually these are 76,643, 190,724, 104,917, 92,184 and 1,578 billionths. The [exact sum](cutoffs.log) rounded upwards once is 466,044 billionths.
