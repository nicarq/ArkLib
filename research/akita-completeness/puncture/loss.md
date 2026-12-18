# Charging block 15 in the L3 rejection bound

## Result at the same parameters

The [earlier loss partition](../overlap/marginals.md#statement) needs an expectation for the remaining part of each block. In the general partition this includes all ten images in block 15. Under the [new root tests](argument.md#tests-on-the-root), for the same reach event $J$ and the actual block loss,
$$
               \mathbb E[1_J L_{15}]<43/10^6.
$$
Let $H$ be exhaustion of the 4,096 L3 coefficient proposals. In the earlier notation, with $U'=\{0,\ldots,11,14,23,\ldots,29\}$, this gives
$$
 \Pr[J\land H]\le
 \Pr[J\land V>3\cdot10^9\land R>5\cdot10^8]
    +\sum_{b\in U'}\mathbb E[1_J L_b]+104/10^6 .
$$
The allowance is $61+43$ per million. The probability on the right and twenty other terms are still required. Keep the earlier definitions of $V,R$ and their designated sets. There is no assumption about the dependence between blocks. On roots meeting the [stronger earlier full-uniformity tests](../fifteen/argument.md#result), the earlier smaller allowance remains available.

## The original nonlinear charge

Use the [same physical columns and charges](../fifteen/argument.md#cost-at-the-original-parameters). For a cell of energy $E$ define $d=E-4816$, $z=\max(0,d)$ and $b=z(44000+167z)$. These 80 cells are all type zero. Write $B$ for the sum of their charges, $F_0=3577541051$ for the fee and $w=165/8411$ for the general partition weight. If any energy exceeds 7,616 the loss is one. Otherwise
$$
 L_{15}=\min\left(1, w\max\left(0,1+16\frac{B-F_0}{2\cdot10^9}\right)\right).
$$
The [checker](loss.py) recomputes the fee, rate, columns and weights from the partition code.

For $x=(B-F_0)/(2\cdot10^9)$ the tangent inequality $1+u\le e^u$ gives
$$
             \max(0,1+16x)\le (8/5)e^{10x-3/8}.
$$
This changes the upper bound only. It leaves the rate 16 in the original test. See [reducedPrice and blockPrice](Puncture.lean).

## A degree-six polynomial for one cell

Let
$$
 C(d)=10^{-10}\sum_{j=0}^6c_j(d/800)^j,\qquad
 (c_0,\ldots,c_6)=
 (10073879531,1250001590,5857974997,4208399584,
 -3498357337,-260144564,2854036044).
$$
I chose the coefficients by fitting an upper bound on the integer energies with a linear program, rounding the coefficients and raising the constant. Verification uses only the integer coefficients. The choice of 2,350 below balances the polynomial cost against the probability of exceeding the range.

The squared energy is an integer in $[0,64(32+2\cdot96)]=[0,14336]$. At every such integer $C(d)\ge1$. For $d\le2350$ we also have $C(d)\ge\exp(b/(2\cdot10^8))$. [The exact checks](loss.log) cover the full range. When $0<d\le2350$, the exponent $t$ lies in $[0,6]$. The rational comparison uses
$$
             e^t\le\sum_{j=0}^{32}\frac{t^j}{j!}
                          +2\frac{t^{33}}{33!},
$$
since subsequent ratios are at most $6/34<1/2$. For $d\le0$ the exponential is one.

Consequently, for every array of cells,
$$
 L_{15}\le\sum_{\text{cells}}(d/2351)^{32}
  +\frac{8w}{5}\exp\big(-3/8-F_0/(2\cdot10^8)\big)
                \prod_{\text{cells}}C(d).
$$
If any $d$ exceeds 2,350 then the sum covers the unit loss. Otherwise the original cutoff holds and the product bound applies. The proof uses 7,166 as an internal split. The protocol keeps its original behavior.

## Why the 48-coordinate result applies

Each $d$ is a sum of single-word functions after the two-bank norm identity. There are eight cells per row. Expanding their product of degree-six polynomials gives monomials touching at most $8\cdot6=48$ word indices in that row, including cases where multiple cells depend on the same word. A term of the first sum uses at most 32. Thus the [same polynomial comparison](energy.md#uniform-projections-suffice) applies. Both tests are nonnegative. Pass to independent field words first and then to independent grid digits at density cost $\rho=(2^{32}/q)^{1280}$. **Only on the grid** do the 80 cell expectations factor over their digit planes.

Let $m=\mathbb E_{\rm grid} C(d)$ and $p=\mathbb E_{\rm grid}(d/2351)^{32}$. By exact moment convolution, $m<1.1544$ and $80p<6183/10^9$. A second summation against the [entire one-cell grid distribution](../reference/prices.py#L37) agrees exactly. With $a=3/8+F_0/(2\cdot10^8)$ the checker evaluates
$$
 \frac{1009}{1000}\left(2^{-126}+
 \rho\left[80p+\frac{8w}{5}\frac{m^{80}}{\sum_{j=0}^{69}a^j/j!}\right]\right).
$$
The denominator is a lower bound on $e^a$. The outer factor transfers from proposed draws to first-passing draws, while $2^{-126}$ covers all exceptional fibers. Separately, replacing $p$ by $\mathbb E_{\rm grid}(d/2801)^{44}$ and omitting the product bounds the joint probability of reaching L3 and any actual cell exceeding 7,616 by $9.2/10^9$.

| Applicable earlier partition | Block weight | Upper bound per million | Total additive allowance per million |
|---|---:|---:|---:|
| General | $165/8411$ | 43 | 104 |
| Spanning tail | $5/187$ | 56 | 166 |
| Two bands | $65/2931$ | 48 | 158 |
| One band | $5/187$ | 56 | 166 |

Each of the last three lines also requires its [earlier special-root hypotheses](../overlap/marginals.md#six-unresolved-blocks-for-restricted-roots). They retain their own score, five other blocks and earlier allowance of 110 per million. The block loss is a term in an upper bound. It is not the probability of overall rejection.
