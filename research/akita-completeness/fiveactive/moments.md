# Pricing the full response

Use [the original raw mask and energy comparison](../carriedcost/README.md). All equalities involving digits away from a pass use the residue extensions there. At each physical column the opening is independent of masks after capping the binary contribution, even when that binary cell uses the opening point. No modification is made to a proposal.

## Local projections

Write $v_d=171(j-d)\bmod512$ for column j and plane $d=0,1,2$. Each block b supplies two cells $v_d,v_d+512$. The entering cell $v$ has product row and offset
$$
 1024b+v-15808=128x+t,\quad 0\le t<128,
$$
and uses one digit on each word of native half $2\lfloor t/16\rfloor+(t\bmod2)$, as in [middlecost](../middlecost/middle.md#the-two-source-conditions). For a pair on plane d take blocks 24 through 28 as late. Take seven early blocks 16 through 22 when $v_d<448$, and 15 through 21 otherwise. Call the twelve selected blocks for the middle plane the **new masks**. All other masks are old. This split only classifies edges of the raw high quadratic.

For each of the middle and high planes use one of the following inputs.

* **Separate pairs.** For each of the seven early pairs its two cells are jointly uniform on their 256 native words with the ten late cells on their 1,280 words. The seven comparisons can be on different fibers.
* **Three templates.** The 14 early cells follow a cycle of three templates in steps of four rows. The three templates and ten late products are jointly uniform. Each cell uses 128 words from its product. The two cells in a block have different templates. Each individual side uses a given template at most three times, and both sides together use it at most five times.

The two planes take their own early ranges. They can have arbitrary mutual dependence. [The source proof](sources.md) gives these inputs. Separately, for the ordinary low comparison take two late blocks on which the four low and four middle cells use eight distinct rows modulo eleven. Such a choice exists in every column, as [the exhaustive placement check](audit.py) verifies. This gives the [two-block low comparison](../middlepartial/sources.md#all-physical-placements) with the other low and middle cells on those blocks frozen. On the high plane, two of its late blocks give the analogous four-cell comparison for the low digit of that high pair. No shared exposure of the high and ordinary projections is required.

## The two centered pairs

For a scalar integer response z put $d(z)=((z+8)\bmod16)-8$. Let X sum the weighted values $d(z)^2-43/2$ on the two ordinary low channels. Let Y sum $d((z-d(z))/16)^2-43/2$ on the two middle channels. The raw low and middle deviation on a pass is $X+Y$ with no parity correction. Each channel has 32 weights one and 96 weights two.

For Y use the [full carried Fourier expansion](../middlecost/middle.md#expanding-the-carried-digit-without-a-frequency-cutoff). Conditional on any old masks and all new supports, each signed character has an old phase of modulus one. After averaging new signs and supports its absolute value is bounded by the selected-site envelope in that proof. Split the product as $L\prod_{i=1}^7 E_i$ for the late blocks and the seven early blocks. For any positive integer s,
$$
          L^s \prod_i E_i^s\le\frac17\sum_i L^s E_i^{7s}.
$$
For separate pairs use each term's comparison before any other observations. The late and early digit grids within that term are independent. This yields a load multiplier seven for each early block and one for each late block. There is no factor seven in the final density.

For a monomial let $a\ge b$ count its distinct nonconstant sites on the two channels, $m=a+b$. Each logical digit enters at most twice per site over the shifts of a block. In the three-template case the early read count is at most $2(3a+2b)$. Indeed each side has at most three uses, with total at most five. The late read count is $2a$. At a given shift the two channels have disjoint digits even in a repeated block. Thus apply the same independent-coordinate Hölder inequality on that joint grid. With either comparison the transfer for the nonnegative powered envelope costs at most
$$
       \tau=201/200>(251/250)(2^{32}/q)^{24\cdot128}.
$$

In the notation of [the residue classes](../middlecost/middle.md#the-32-residue-classes), each location in a class of j active sites gets the product of the phase bounds for five blocks at load $as$ and seven blocks at load $\ell s$. Here $\ell=7a$ for separate pairs, or $3a+2b$ for three templates. Equivalently, use [book.phase](../middlecost/book.py) at arguments $(m,a,1,s,5,\mathrm{False},j)$ and $(m,\ell,1,s,7,\mathrm{False},j)$. The actual independent-coordinate exponent is twice the load. The site kernel remains the exponential with coefficient $49/400$ times the load. Its cosine Fourier coefficients are nonnegative. All singleton, unmatched, matched and four-shift deficit counts are unchanged.

Recombine the two channel polynomials through degree four as in [the middle moment calculation](../middlecost/middle.md#recombining-moments-and-prices). Call the positive coefficients $K_{m,r}(s)$, including the factorial. On any reached prefix event of mass z use
$$
   y_r=K_{0,r}+\sum_{m=1}^r \min_{s\in\mathcal S,\ ms\le64}
                 (\tau/z)^{1/s} K_{m,r}(s),
$$
where $\mathcal S$ is [the original exponent list](../jointcost/pair.py) from 2 to 64, and $y_0=1$. This bounds the event-conditional second norm of an envelope for $|\mathbb E_{\rm new}Y^r|$ uniform over old masks. The zero extension and separate minima are justified by [the conditional prefix argument](../jointcost/masks.md#averaging-over-the-new-masks-first).

## Signed terms on the entire draw

There is a smaller upper estimate $\widetilde y_r$ for the event mean of the signed moment $\mathbb E_mY^r$, with all masks averaged. It uses the same formula with the following deletions.

* For one nonconstant location delete its frequencies $\pm1,\pm3$.
* For three nonconstant locations delete the terms in which each frequency is $\pm1$.

On $z=2t+p$ the middle scalar function is independent of parity p. It is invariant under $t\mapsto-1-t$. Its powers through four have real coefficients in the basis $\exp(\pi\mathrm i k(2t+1)/128)$. [audit.py](audit.py) proves by the directed cosine intervals that the constant coefficients are nonnegative and both indicated odd coefficients are negative at every positive power. Fix all supports. For each deleted term the coefficient product is nonpositive. The phase from replacing $2t+1$ by $z+1-p$ has positive real part since the total absolute frequency is at most three. Every independent sign factor is a cosine at an argument of magnitude at most $\pi\cdot3\cdot16/128$, so their product is nonnegative. This proves the one-sided deletion. It is never applied under fixed old masks, or in a term containing the old quadratic.

The integer evaluation in [five_moments.py](five_moments.py) uses the same upward-rounded coefficient and phase grids in both polynomials. It rounds the sum of all grid monomials upward and the sum of the deleted **grid** monomials downward, then subtracts. This bounds the retained grid sum and hence the retained physical terms. No lower bound on an absolute physical coefficient is needed.

## Replacing low powers inside moments

Let $x=(1,0,314704,8241600,296808632440)$ be the reference moments of the centered low pair. Use [the common-phase projection](../middlepartial/moments.md#low-projection-with-an-arbitrary-middle-phase) at degree zero on two late blocks. Its pair coefficient is $P_j$ from [low_projection.py](../middlepartial/low_projection.py). The full middle scalar mass on the 128-grid, doubled to allow both parity lifts and multiplied by 448, is below 56,000. For $r\le4$ put
$$
  e_r=(\tau/z)^{1/2}\sum_{j=1}^r\binom rj P_j 56000^{r-j}.
$$

For clarity, expand $X^jY^{r-j}$ into full integer-grid characters. For a nonconstant low term choose a nonconstant side. Freeze all masks except the two selected late ones. The opposite low and middle observations on those blocks are fixed on the low fiber, so their character is a common phase of modulus one. Contributions from the other blocks are another single unit outside the selected-mask average. Thus the bound on the resulting modulus is uniform in every choice of the other masks, including the old masks. Squaring and averaging the chosen low grid forces one support collision per selected block. The degree-zero case has dimension one. Taking the triangle inequality over coefficients gives exactly the bound $e_r$ on the event-conditional second norm of the error in the moment of $(X+Y)^r$. The term with both low labels constant gives the reference low moments. This projection acts on the genuine low residue and needs no parity exception.

Define
$$
      F_r=\sum_{j=0}^r\binom rj x_j y_{r-j}+e_r,\qquad
      S_r=\sum_{j=0}^r\binom rj x_j\widetilde y_{r-j}+e_r.
$$
The first is a conditional second-norm bound on the envelope of the absolute conditional moment. The second is an upper bound on the averaged signed moment. All $x_j$ are nonnegative. In particular the signed estimate is usable at powers two and four without modifying the cross terms with the old quadratic.

## High energy and the boundary

Use the [actual carry identity](../carriedcost/README.md#a-high-digit-inequality-with-the-actual-carry) with $c=5/258048$, $\kappa=7.212c$, $\xi=54.408c$, $h_0=6405/32$ and $\eta=1.774$. On the high pair let $Y_H,X_H$ be its centered middle and low deviations in the same convention as above. The old baseline with the low mean 9856 is conservative since the present center is 9632. Thus the high energy is at most
$$
 h_0+\xi(U_o+U_n)+A+B+I+(5/4096)(16Y_H+X_H),
$$
where A retains only old-old off-diagonal edges, B the rest of the off-diagonal edges, and I the centered diagonal. Use the [edge moment bounds](../fullcost/estimates.md#the-centered-quadratic) at this scale. For $a_0=\kappa R_o$, $b_0=\kappa\sqrt{(2U_o+U_n)Z_n}$ they give $\|A\|_{2,m}\le a_0$, $\|A\|_{4,m}\le\eta a_0$, $\mathbb E_m|A|^3\le\eta^2 a_0^3$, $\|B\|_{4,m}\le\eta b_0$, $\|I\|_{4,m}\le11$. These depend only on the edge split and the original mask law.

The 36 old high cells are the [standard 34](../earlierenergy/old_cells.py) plus two T1 cells for block 23, except when $v_1\ge448$. In these 64 columns the new masks use block 15 in place of 22. On the high side this takes one dense E1 and one T1 into the new set, returning two T1 cells to the old set. Use the [old means](../fullcost/estimates.md#energy-on-the-earlier-part) with [one common image](../carriedcost/repeated.md). Charge the new dense E1 cell by its same marginal U estimate and eight times its R estimate for the spectral maximum since $Z\le8R$.

The other 64 boundary columns have $v_2\ge448$ and include one T1 row 60. It is either a zero row or has a uniform marginal by repair. Both boundary types have 13 early high inputs and ten late inputs. Away from those boundaries there are 14 early and ten late. For each disjoint group size below sum [the upper means](../jointcost/energy.md#the-new-set) computed separately for that size. The maximum of a sum is at most the sum of maxima. The lists require independence only within one listed group at a time.

| Comparison | Ordinary | New E1 | Row 60 |
|---|---|---|---|
| Separate pairs | 12, six groups of 2 | 12, five groups of 2, 1 | 12, five groups of 2, 1, 1 |
| Three templates | 13, 3, 3, 3, 2 | 13, 3, 3, 3, 1 | 13, 3, 3, 3, 1, 1 |

For separate pairs combine one intact pair with the late ten. In the template case take one copy of each template with the late ten, then group the remaining copies in layers. The occurrence counts are $5,5,4$ or $5,4,4$. The projection for $Y_H$ uses its own seven early blocks even if the high inputs used in the edge split have a different boundary.

## Event means and prices

Let $d_j\ge(\mathbb E[1_G a_0^{2j}\mid E])^{1/2}$ on an event E of mass z, using [the old descending grid](../jointcost/energy.md#powers-of-the-old-spectral-bound) starting at $36\cdot103000$. Let $\bar b$ be the bound on the mean of $b_0$ from Cauchy applied to the two mean estimates. Condition first on the old masks in $(X+Y+A)^r$. Use $S_r$ on its pure term and $F_i$ with Cauchy on mixed terms. The second and fourth upper bounds are
$$
 v=S_2+2F_1d_1+d_2,\qquad
 f=S_4+4F_3d_1+6F_2d_2+4\eta^2 F_1d_3+\eta^4d_2^2 .
$$
Here $\mathbb E a_0^2\le d_2$ and $\mathbb E a_0^4\le d_2^2$ on the event with zero extension. The opening adds $.004 f^{3/4}+6Nv+8N\cdot397F_1+3N^2$ with $N=157353$, and in the affected columns the [additional tuple error](opening.md#inserting-the-errors). Let $f'$ denote the result, with $f'=f$ when no opening is present.

The two required upper means for the fourth norm and the high center minus $h_0$ are
$$
 (f')^{1/4}+\eta\bar b+11+
       (5/4096)\big(16\widetilde y_4^{1/4}+(x_4+e_4)^{1/4}\big),
 \qquad \xi(\bar U_o+\bar U_n).
$$
The high-residue estimates are separate marginal uses of the high projection. The low-only error is bounded by the larger $e_4$. The sorting cap is 51,000 even where an opening fails, since
$$
 38080+\eta\kappa\,60\cdot103000+11+9520+(85/4096)\,19040<51000 .
$$
Here the full off-diagonal estimate precedes the edge split. The cap on the actual passing tariff shift remains 76,272.

Finally use [the original integrations](../carriedcost/README.md#combined-norm-and-original-prices), with the ascending price comparison at $\max(296,h_0+z')$ on a sorted height $z'$. All prefix profiles use mass $1/8$ above that mass and the 481-point descending grid below it. [costs.py](costs.py) includes the $432\cdot10^{-12}+2^{-39}$ exception at the two respective costs and the direct $2^{-490}$ retry term. [audit.py](audit.py) checks the initial-segment sums and repeats the integrals over the union of breakpoints in reverse with finer rounding. This proves the price comparison on the specified input laws.
