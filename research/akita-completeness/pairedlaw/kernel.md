# Two response cells under the same mask

## What is averaged first

Fix an [input and query](README.md#what-an-input-has-to-satisfy). Keep the [L2 split](../shiftprice/joint.md#mixed-powers-with-the-whole-middle-digit) with the block assignment below. For column $j$ let $r=171(j-1)\bmod512$. The [layout](../rotloss/rows.md#layout-and-scope) takes seven early blocks and five late ones. Put exactly those twelve whole blocks in $B$, all others in $A$. Each block has two cells and **one** fresh mask. An early row is active here if it has been marked in advance and does not vanish. Count the two sides separately by $g_0,g_1\in[0,7]$.

Write $M$ for the carried middle energy minus 9,632. At a reached L2 prefix keep the masks in $A$ fixed arbitrarily. Bound $|\mathbb E_B M^n|$ by a nonnegative function of the prefix as in the [carried Fourier expansion](../shiftprice/modes.md#equal-output-indices-and-frequency-buckets). We need its outer $L^p$ norm for $n=1,2,3,4$ and $p=8/n$, and for $(n,p)=(1,2),(1,8/3),(2,2)$. All history measures are unnormalized restrictions. The bound for odd $n$ concerns a signed inner moment.

Partition the $n$ labelled positions according to their actual output indices. Each distinct index $i$ appearing $d$ times contributes $w_i^d$ times the Fourier coefficients of the $d$th power of the centered digit square. Keep the larger magnitude across parity grids for each conjugate pair. This makes the two formal signs equiprobable inside the coefficient bound. The zero frequency has its actual constant coefficient. Label the nonzero frequencies in order by $1,2,3,[4,60],[61,63]$ as in the [original site calculation](../shiftprice/modes.md#a-site-estimate-for-every-nonzero-frequency). Fix the actual magnitudes in those buckets for now. Write $m$ for the number of nonzero labels and $\rho_s$ for the original site weights $0.245,0.190,0$.

A term has a nonnegative bound $\Phi_E\Phi_L$ from the [without-replacement estimate](../powers/argument.md#two-facts-about-the-colex-law). Each part is the product over its own sites of
$$
 \exp[-\rho_s(1-|\cos\theta_s|)],\qquad
 \theta_s=\frac{\pi}{128}\sum_{a=1}^m \epsilon_a k_a x_{i_a,s}.
$$
Here $x_{i,s}$ is the signed rotation entry, $\epsilon_a$ the formal sign and $k_a$ the frequency. These signs differ from the actual proposal signs, which have already been averaged.

After [first-passing transfer](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2), fix $T_0$ and the L0 coins for this comparison. Drop later stop conditions and all unneeded observations in the nonnegative integrand. On the [late rank event](../partialrank/rows.md#rank-tests) the ten late products are jointly uniform given the fourteen early products, even if the latter coincide. Each nonzero early row separately has a unit entry by [shortness](../maskrank/counting.md#the-static-hypotheses). The setup coordinates below 256 are free by tail repair. Thus each active product is uniform individually before revealing the other early values.

Apply the norm triangle inequality **in the late variables only**, conditional on the early products. For every distinct tuple the late norm has a common bound depending only on the frequency buckets. Use the five-block site estimate below. The result is this bound times the sum of early factors over the original distinct tuples. Only at this point enlarge that remaining sum to allow repeated choices. Every term is nonnegative. Taking absolute values separately for all early tuples before exploiting the average over indices would give a much weaker estimate.

## A three-point distribution

Set $u=1-|\cos\theta|$. For $0\le\rho\le1$ put
$$
 K_\rho(\theta)=1-\rho/4+(\rho/4)\cos(2\theta).
$$
Then
$$
 e^{-\rho u}\le 1-\rho u+\rho^2u^2/2
 \le K_\rho(\theta)=1-\rho u(2-u)/2
 \le e^{-\rho u(2-u)/2}.
$$
The first inequality follows from $1+t+t^2/2\le e^t$ at $t=\rho u$ by multiplying by $1-t+t^2/2$. See [gateLower and gateUpper](PairedLaw.lean). The middle expression is nonnegative. It equals $\mathbb E\exp(2\mathrm i V\theta)$ for $V=0,1,-1$ with respective probabilities $1-\rho/4,\rho/8,\rho/8$.

Use separate $V_s$ for separate sites, with a **common $V_s$ across all labels at a site**. Each index with power $d$ now has its own draw with probabilities proportional to $w_i^d$. Each of the two sides has the same total weight. On one side there are 32 weights one and 96 weights two. For label $a$ and side $b$ define
$$
 F_{a,b}(V)=\sum_{i\text{ on side }b}
 \frac{w_i^{d_a}}{32+96\,2^{d_a}}
 \cos\left(\frac{2\pi k_a}{128}\sum_{s\text{ early}} V_s x_{i,s}\right).
$$
After dividing the unrestricted sum by the weight totals, its kernel upper bound is
$$
 \mathbb E_V\prod_a \frac{F_{a,0}(V)+F_{a,1}(V)}{2}
$$
by expansion of the finite sums and averaging each formal sign. [separateTerms and signAverage](PairedLaw.lean) prove the two algebraic steps. The auxiliary variables do not change the actual supports, signs, tape or transcript.

For $m=1$ the original exponential estimate works directly on the sampled side. For $2\le m\le4$, apply Hölder with $m$ equal exponents over the same $V$, then the triangle inequality between the two sides in each factor. Apply Hölder again to the product on the outer history, with exponents $mp$. Thus each factor pays the average of the two individual bounds on
$$
 \left\| \mathbb E_V |F_{a,b}|^m \right\|_p^{1/m}.
$$
For $m=3$ use the sixth root of the product of the second and fourth moment bounds at the **same** $p$. Cauchy–Schwarz first over $V$ and then on the history proves this interpolation. See [thirdMoment](PairedLaw.lean). At no point do we assume that the two sides are independent.

## Signed collisions on one side

For $n'=2,4$ expand $F_{a,b}^{n'}$ using $n'$ independent indices on that one side with the power-$d_a$ weights, and $n'$ independent formal signs. The average over $V$ gives a product of kernels of the signed sums. When indices coincide, combine signed coefficients **before** counting reads. An index occurring $v$ times with $u$ positive signs gets magnitude $k_a|2u-v|$. Delete zero coefficients. If the original magnitude is at most three, every survivor lies between 1 and 12. For the other buckets we charge one on any repeated index and keep the original bucket on tuples with distinct indices.

For a partition with block sizes $v_1,\ldots,v_c$, assign each block a weight $a_i\in\{1,2\}$. If $j$ of these weights are one, the probability for this labelled partition and weight assignment is
$$
 \frac{(32)_j(96)_{c-j}\prod_i a_i^{d_a v_i}}
      {(32+96\,2^{d_a})^{n'}},
$$
where the parentheses denote falling factorials. Multiply by $\prod_i\binom{v_i}{u_i}/2^{n'}$ for the signs. [signed_groups](positive.py) sums these cases. [The second calculation](controls.py) inserts the 128 possible indices one at a time, placing labelled draws by binomial coefficients. It matches all 40 histograms. For example two draws at power one choose the same index and opposite signs with probability $416/(2\cdot224^2)$. Ignoring that contribution would underprice perfect copies.

## Cost per site

For a nonempty list of $d$ surviving labels on one side, first drop all unmarked blocks by $K\le1$. Apply Hölder across the $g$ active blocks on this side. Within each one, [each raw word enters at most $2d$ sites](../rotloss/average.md#how-many-factors-use-a-digit). We can use the original product inequality on its 128 independent raw words. The resulting site exponent at the heavier shifts is $t=2dgp\cdot0.245$. For the late estimate take $g=1$ and multiply the loss by five, since those blocks are independent given the early products. Zero active blocks or an empty label list cost one.

Use the original cosine loss $\ell(z)=1-|\cos(\pi z/128)|$ for the late step and the single-label case. For the kernel use $\ell(2-\ell)/2$. This is increasing in $\ell$ on $[0,1]$, so the [directed lower estimates](../powers/fees.txt) remain valid after substitution. For the packed digit coefficients $c$ the rate $a(c,t)$ satisfies
$$
 \max_{v\bmod128}\mathbb E\exp[-t\,L(v+\sum_i c_iX_i)]
 \le\exp[-t\,a(c,t)]
$$
for independent uniform $X_i$ on 0 through 15 and the relevant loss $L$. The [convolution and directed exponential calculation](positive.py) uses the same rounding rules as [the earlier estimate](../shiftprice/modes.md#a-site-estimate-for-every-nonzero-frequency). Concavity transfers a heavy-site rate to the lighter weights. The large and edge label arguments there use only distances modulo 128, retained coefficients and maximization over offsets, so they also apply to the kernel loss.

For a list of all ones, a site with $j$ singleton occurrences has $\sum c_i^2=2d-j$, including shared pairs. Find a line $a-bj$ below every calculated rate with $b\ge0$. The [checker](positive.py) tests slopes from pairs of points and zero, then verifies every point against the chosen line. An occurrence has at most 32 singleton shifts. Hence the total loss per block is at least
$$
 (6119/200)a-32d(49/200)b.
$$
See [siteCharge](PairedLaw.lean). This keeps the different rates for singleton and packed positions. For other small labels use the earlier minimum rate per squared coefficient.

Replacing $2d$ field words at one site by the uniform digit grid costs at most $(2^{32}/q)^{2d}$ inside a root of order $2dgp$. Across $g$ early blocks this costs at most $(2^{32}/q)^{126/p}$, and across the five late blocks at most $(2^{32}/q)^{630/p}$. The collision, interpolation and Hölder steps preserve a common upper allowance since the exponents on the individual moment bounds sum to one. Consequently $(251/250)^{1/2}(2^{32}/q)^{3072/2}\le1.0023$ covers selection and density jointly. Constant terms need no loss. With all seven rows marked on each side the [four outer bounds](positive.log) are 319, 597499, 641993053 and 1155614576144.

## Keeping whole blocks together

In the [high estimate](../shiftprice/earlier.md#splitting-the-high-pair), use $h=171(j-2)\bmod512$ for the high cells. The set $B$ still uses the twelve masks selected at $r$. At least six early blocks coincide between these two layouts. All ten late cells coincide in block number. Pair each of these ten high-position late cells with a different early cell in the intersection. Each such pair has a uniform projection because a late product is uniform conditional on all early products and a single active product is uniform. If its early row is zero, charge the late cell alone. Use the [spectrum costs](../pairenergy/spectrum.md#uniform-images-in-small-groups) 16,390 per such pair and 9,735 per remaining image. No common projection of the ten pairs is needed.

Write $o=1_{h<448}$ and $s=1_{r\ge448}$. In this layout $s\le o$. There are $4-o+s$ high-position T1 images in $A$ and $24-s$ in $B$. There are $6+o-s$ openings in $A$ and $s$ in $B$. [check_split](charge.py) verifies the actual source of every slot in blocks 0 through 28 at every position. Block 29 uses the separate suffix cap $c_h$. With $\kappa=170374/10^9$ and $\xi=186/126976$ use
$$
\begin{aligned}
 a &= \kappa\left(8[224(8(26+48+9)+(6+o-s)47)+c_h]+(4-o+s)9735\right),\\
 b &= \kappa\left(10\cdot16390+(4-s)9735+8s\cdot224\cdot47\right),\\
 d_*&=\xi(8\cdot224\cdot9+28\cdot175).
\end{aligned}
$$
The old quadratic proof requires $(126976\kappa)^2\ge9\cdot52$, checked by [traceScale](PairedLaw.lean). The unrounded $\xi$ is the exact trace coefficient. Use these values in the [mixed powers and opening calculation](../shiftprice/joint.md#mixed-powers-with-the-whole-middle-digit) and then the [same fourth-power price comparison](../shiftprice/joint.md#charging-an-exhausted-search). [charge.py](charge.py) reads the already rounded price and reciprocal ceilings and [profiles.py](profiles.py) enumerates missing row sets. No price or proposal changes were made.

### Correction to the earlier split

The previous split moved block 15 into $A$ at 384 columns while pricing only its first cell, an opening, there. Its second cell is a T1 image. In these columns $h<448$, so this image is outside the seven designated early blocks at $h$. It was one of the individually priced images in $B$. For that earlier calculation move $\kappa\cdot9735$ from $b$ to $a$ using the earlier $\kappa=171/10^6$. This leaves the sum fixed. [check_history](controls.py) first reproduces the original three moment ceilings and then recomputes them with the corrected allocation for every affected suffix and profile. In [all 24 cases](controls.log) the first ceiling is unchanged and the second and fourth decrease. The older final numerical bounds therefore remain valid. The present proof computes both cell counts directly.
