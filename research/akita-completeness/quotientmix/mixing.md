# Mixing the quotient when the setup is reused

## The remaining affine space

Fix one output $a<4$ of block 29. First consider the prospective setup law at fixed independent coins as in [the rank proof](rank.md). After its earlier observations, expose the remaining L0 products and binary stages in their actual order, all remaining T1 values, the tape at $[0,16)$ and $64a+[0,53)$, A1, D1 and the first three ordinary B1 products. All observations are affine once earlier values are fixed. Every tape solving these equations produces those same observations. At fixed coins we can compute the needed suffix even on a failed L1 response by using the ring-valued response in A1 and skipping response digitization outside this block. No L1 response digit enters block 29.

Let $K\subset F^{511}$ be the space of possible changes in the last ordinary B1 product $B$ on that observation kernel. For each attained fiber the law of $B$ is uniform on a translate of $K$. On the good rank event all $c\in K^\perp$ have Hankel rank at most $R=61$. We impose no lower bound on the rank of a specified early band.

Now fix the reduction of $B$ in $R_{256}$. A high part $x\in F^{255}$ determines $B$ uniquely at that reduction. Its differences lift by
$$
  E(x)=(x_0,\ldots,x_{254},0,x_0,\ldots,x_{254})\in F^{511}.
$$
The remaining uniform high part lies on a coset $x_0'+V$ with $V=E^{-1}K$. Consequently $\Lambda=V^\perp=E^*K^\perp$. Indeed any functional vanishing on $V$ factors through the image of $x\mapsto E(x)+K$ and can be extended to all of $F^{511}/K$. The projected coefficient at $j<255$ is $c_j+c_{j+256}$, by [quotientDual](QuotientMix.lean).

The [Hankel count](https://arxiv.org/abs/2109.05415) shows that every possible $\Lambda$ lies inside the **same** set
$$
  \mathcal D=\{E^*c:\operatorname{rank}H(c)\le R\},
  \qquad |\mathcal D|\le q^{2R}.
$$
The actual $\Lambda$ may depend on the setup and other observations. A separate, smaller size bound on that subspace matters.

## A linear family of low-rank sequences

If a linear subspace $C\subset F^{511}$ consists of sequences of Hankel rank at most $R=61$, then $\dim C\le R$.

For a nonzero sequence with first nonzero coordinate $t$ (zero based), an anti-triangular minor gives rank at least $\min(t+1,511-t)$. For $t<256$ use the top left $t+1$ rows and columns, otherwise the bottom right $511-t$. Thus in a row echelon basis of $C$ the leading indices lie in $[0,R)$ or $[511-R,511)$. If all lie in just one interval, the claim follows.

Otherwise let $l-1$ be the last leading index in the first interval and $511-j$ the first in the second. The dimension is at most $l+j$. Let $u,v$ be the corresponding basis sequences. The top left $l$ minor of $H(u)$ is nonsingular. The entire $H(v)$ vanishes off its bottom right $j$ square and that square is nonsingular. Restrict $H(u+t v)$ to the first $l$ and last $j$ indices, which are disjoint since $2R<256$. Its determinant has degree $j$ in $t$, with leading coefficient the product of those two nonzero minors. Since $q>j$ some $t\in F$ gives rank at least $l+j$. This proves the dimension bound. In particular $|\Lambda|\le |K^\perp|\le q^R$.

## One setup entry and one half

After fixing the reductions, the L1 binary chain is determined by them and $U_{[0,16)}$. The only remaining variable in the [block 29 source](../unseen/argument.md#the-available-data) is big slot 25. Let $d(x)$ denote the eight balanced radix-16 planes of the 255 high words and the final zero, followed by the [packing](../law/prefix.hpp#L34) in groups of 128. The sixteen small slices are $d_i(x)\in R_{128}$.

Let $\pi$ take either half of a polynomial in $R_{128}$, in coefficient coordinates. Write $s_i$ for the sixteen slices of the setup entry $U_{64a+25}$. The corresponding half of the target polynomial has the form
$$
  z+h_s(x),\qquad h_s(x)=\pi\left(\sum_{i=0}^{15}s_i d_i(x)\right).
$$
Here $s,z$ are fixed on the fiber. The other tape entries that contribute to the translation $z$ were fixed there, including those paired with the binary chain. The actual prover uses the same tape to obtain all of them.

For two distinct high vectors the packed difference has a nonzero small slice, by digit recomposition and invertibility of packing. Its coefficients have absolute value at most 32. Both small field projections are nonzero since a vanishing projection would require each opposite pair to have squared sum zero modulo $q$, and $2\cdot32^2<q$. See [pairProjection](QuotientMix.lean) and [the factor calculation](../carry/argument.md#local-linear-observations). Thus that slice is a unit. Under the **original marginal** of $s$ the difference $h_s(x)-h_s(x')$ is uniform on $F^{64}$, even with the other fifteen slices held fixed. This statement is made for each pair of fixed inputs. We do not assume a uniform seed conditional on the actual affine fiber.

## Averaging after the leakage is chosen

For $y\ne0$ in $F^{64}$, $b\in F^{255}$ and $\chi(u)=\exp(2\pi i u/q)$ set
$$
  G_{s,y}(b)=q^{-255}\sum_{x\in F^{255}}
       \chi(y\cdot h_s(x)+b\cdot x).
$$
At fixed $b,y$ the preceding uniform difference cancels every off-diagonal pair in the squared magnitude. The $q^{255}$ diagonal pairs give
$$
 \mathbb E_{s}|G_{s,y}(b)|^2=q^{-255}.
$$
See [universalEnergy](QuotientMix.lean). The expectation uses the original marginal, which is uniform because the setup is ideal and we fixed independent coins only.

On a good fiber let $\nu$ be the law of $z+h_s(x)$ for $x$ uniform on $x_0'+V$. Its density in the input sum relative to all $x$ is the character sum $\sum_{b\in\Lambda}\chi(b\cdot(x-x_0'))$ by orthogonality. Thus
$$
 \begin{aligned}
 \widehat{\nu}(y)
  &=\chi(y\cdot z)\sum_{b\in\Lambda}\chi(-b\cdot x_0')G_{s,y}(b),\\
 |\widehat{\nu}(y)|^2
  &\le q^R\sum_{b\in\mathcal D}|G_{s,y}(b)|^2 .
 \end{aligned}
$$
The first equality uses [affineExpansion](QuotientMix.lean). The inequality applies Cauchy on the **actual subspace** of size at most $q^R$, then enlarges only the nonnegative sum to the fixed set of size at most $q^{2R}$. Using $q^{2R}$ in both places would fail numerically. The right hand side now depends only on $s$ and the fixed $y$.

Use the Fourier convention $\widehat{\nu}(y)=\sum_t \nu(t)\chi(y\cdot t)$. By Cauchy and Parseval,
$$
 4\,\operatorname{TV}(\nu,\mathcal U)^2
 \le q^{64}\sum_t(\nu(t)-q^{-64})^2
 =\sum_{y\ne0}|\widehat{\nu}(y)|^2 .
$$
Here $\mathcal U$ is uniform on $F^{64}$. Average over fibers with their original masses. Discard the good indicator only on the nonnegative seed bound. Cauchy for the outer mean now gives
$$
 \mathbb E[1_{\rm good}\operatorname{TV}(\nu,\mathcal U)]
 \le \tfrac12\sqrt{q^{64+R+2R-255}}
 = \frac1{2q^4}<2^{-128}.
$$
The [Lean file](QuotientMix.lean) proves the finite adaptive sum, restriction, squared variation inequality and exponent arithmetic separately. This bound is averaged over the prospective observations, with no division by the probability of being good. A full 128-coordinate target would lose the margin at $R=61$.

## Charging a distance without changing a price

Work only inside the probability argument. On each good fiber give a realized half $t$ weight
$$
  w(t)=\frac{\min(\nu(t),q^{-64})}{\nu(t)}
$$
at positive mass. Use zero at zero mass. The dropped good mass on that fiber is exactly $\operatorname{TV}(\nu,\mathcal U)$ by [overlap](QuotientMix.lean). Any nonnegative function of that half on the weighted measure is dominated by its uniform expectation pointwise in the fiber data. This remains true with additional restrictions by other factors in $[0,1]$.

For each half use its own observation map. On their common good event multiply all eight weights. The lost mass is at most the sum of the eight losses since $1-\prod_i w_i\le\sum_i(1-w_i)$. Drop unrelated indicators for each estimate. The extra cost before selection is below $2^{-125}$. On the retained submeasure each of the eight marginals is dominated separately by the uniform comparison. We need no independence between halves, outputs, the other 296 images or response moments.

The weights are functions of the earlier setup and prospective L0 and L1 coins only. Thus they can restrict the outer measure in [the L3 argument](../shiftprice/joint.md#charging-an-exhausted-search) without changing the inner law of a fresh L2 proposal. The [half price proof](../partialrank/README.md#pricing-two-halves) uses Jensen on whole nonnegative polynomials and fourth powers. The signed linear terms stay inside those polynomials when dropping restrictions. The same uniform and grid bounds apply with these weights. The other moment estimates can discard the weights on their nonnegative outer costs. Charge all discarded mass once via the [earlier selection bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). These analytical weights introduce no rejection step, extra randomness or transmitted data.
