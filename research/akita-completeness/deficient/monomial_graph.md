# A missing pivot when two products differ by a scalar and a shift

Use `cube_forward.md` and the restricted Fourier charge from `factor.md`. Let i and j be distinct interiors. Write $L_{ij}$ for the input space of all T0 images meeting either row, including whole boundary images. For a set S containing i,j consider the following test before exposing target entries.

1. Conditional on z and the other products in S, $Y_i$ is uniform on the full big ring. On those fibers $Y_j=cX^kY_i+b$ with $c\in\mathbb F_q^\times$ and $0\le k<2048$. This is a condition on directions. The offset b can depend on the held values.
2. The row $B_j-cX^kB_i$ lies outside $L_{ij}$ on at least one big component. This too depends only on earlier observations.
3. In sign s some pivot of j is missing given $S\setminus\{j\}$ in the projected space of `cube_forward.md`.

Then there is a comparison for the whole position. The mean cost for these tests together, including all choices, is below $2^{-35}$. This concerns the honest shared-tape law. The new estimate uses a marginal averaging over offsets, with no fresh setup assumption.

## One scalar word

Write $Q=16^8$ and $q=Q-99$. Use ordinary hexadecimal digits D on $[99,Q)$ after the usual fixed translation. Under any nonzero scalar slope a the translation only changes the offset by a constant. Pad two independent inputs $x,x'$ to $[0,Q)$ and put $y=ax+b$ and $y'=ax'+b$ in the canonical q interval. The arithmetic in this map is modulo q. For fixed b define
$$
 M(a,b)=\mathbb E_t \max_z\Pr[D(y)-D(y')=z\mid D(x)-D(x')=t].
$$
The expectation uses the padded inputs. With the true inputs a probability estimate using two padded words costs $(Q/q)^2$.

Here are the exact carry counts. Let $r_i,s_i$ be signed digits with $|r_i|+|s_i|<16$, and let $N_i=16-|r_i|-|s_i|$. For $\delta,u\in\mathbb F_q$ sum over the eight pairs satisfying $\sum 16^i r_i=\delta$ and $\sum 16^i s_i=u$ modulo q. Define
$$
 A(\delta,u)=\sum\prod_i N_i,\qquad
 B(\delta,u)=\sum\prod_i \frac{N_i}{16-|r_i|}.
$$
The first counts full-grid rectangles with an origin word, displacement $\delta$, translation u, and equal digit differences on the two parallel sides. For given signed digits each scalar digit of the origin must admit shifts by $r_i,s_i,r_i+s_i$ without leaving its alphabet, giving exactly $N_i$ choices.

Given the difference vector t of the padded pair, draw a second pair $\tilde x,\tilde x'$ independently conditional on t. Then $(x-x',\tilde x'-x')$ modulo q has mass $B(\delta,u)/Q^2$. Indeed t supplies the signed digits $r_i$, each first pair costs $1/Q^2$, and the other pair has $\prod_i(16-|r_i|)$ choices. Under uniform b the two output digit differences agree with probability at most $A(a\delta,au)/q$. Their four canonical representatives are among the rectangles counted on the full grid, and the output origin is uniform among q possibilities.

The square of the largest atom is at most the collision probability. Jensen followed by Cauchy–Schwarz, using the permutation induced by a, gives
$$
 (\mathbb E_b M(a,b))^2
 \le \frac{\sum B(\delta,u)A(a\delta,au)}{qQ^2}
 \le \frac{\sqrt{\sum B^2\sum A^2}}{qQ^2}.
$$
There is no choice of an offset-dependent slope in this estimate.

## The digit relation

A missing pivot gives an equation with a nonzero coefficient on one big slot of j, as in `cube_forward.md`. Under the monomial map each of its 256 words comes from a distinct scalar word of i with slope $c$ or $-c$. For both small factors active use all 256 words. With one active small factor use the same 128 partner words as in `cube_forward.md`, one from each pair. Denote the chosen set by T.

At fixed z and held products, keep all other scalar inputs fixed. Square the probability of hitting the equation by drawing a second independent copy on T. Subtract the equations. Hold all the digit differences on the input side, so the contribution of i to the difference equation is fixed. All positions of j outside T are unchanged. Invert the selected slot coefficient. The packing and shortness calculation of `cube_forward.md` now determines every output digit difference on T, including in the paired case. This holds even for coefficients chosen from z. By independence across the selected inputs and the scalar bound, the original hit probability is at most
$$
             (Q/q)^{|T|}\prod_{\ell\in T} M(a_\ell,b_\ell)^{1/2}.
$$
This bound no longer depends on the choice of equation or the held products, except through the offset $Y_j-cX^kY_i$ itself. The input and output translations for canonical digits add known constants.

## Return to the original tape

Fix the pair, slope, shift and pivot position. Remove any choice indicator after using the bound, keeping condition 2. On the original tape, hold only the T0 images touching i or j. The row from condition 2 is now known. On that condition $Y_j-cX^kY_i$ is uniform in one big component even given the other. Its 256 scalar coefficients in the chosen slot are jointly uniform, since the slot lies within one half. Thus all the required offsets are independent uniform under this smaller conditioning. This step averages the bound on the original law and does not assert this independence after all z or after the test event.

Consequently the eighth power of the mean hit bound is at most
$$
 \left[(Q/q)^8\frac{(\sum A^2)(\sum B^2)}{q^2Q^4}\right]^{|T|}.
$$
Run `python3 monomial_graph.py`. It checks the sums of squares by digit autocorrelation. Equality modulo q between signed-digit sums means their difference is $lq$ for $|l|\le2$. Start the carry at $99l$, add a digit difference and divide by 16 when divisible, requiring final carry l. Do this in both coordinates. Four smaller grids are independently checked by enumerating pairs of rectangles.

The two resulting bounds are below $2^{-98}$ for one small factor and $2^{-196}$ for both. There are fewer than $9\cdot8\cdot8\cdot2048q<2^{53}$ choices of pair, pivot and monomial. The bound after dropping indicators covers all S with those choices at once. Sum using the restricted Fourier mass below 48, the full mass below $2^{94}$, ten physical rows and the $251/250$ transfer, as in the checker.

## When the local offset test fails

If $B_j-cX^k B_i\in L_{ij}$ on both signs, then $B_j$ lies on each sign in $L_{ij}+\operatorname{span}(B_i)$, since the monomial acts as a scalar on a component. After revealing the images meeting i this space is known and needs no union over the monomial. Write $p_i$ for the larger of the T0 ranks of i alone and $\beta$ for the larger additional T0 rank at j given i. Let m count missing slots from the images newly meeting j. The one-sign projection theorem of `one_sign.md` gives
$$
                11\beta-m\le p_i+\beta+1,
                \qquad 10\beta\le p_i+1+m .
$$
The same bound applies in the reverse direction. In particular with no missing slots and local ranks at most eight on both rows, the two local T0 spans coincide on each sign. This last implication is outside the same one-sign projection exceptions for the two held-row choices and these known spaces.
