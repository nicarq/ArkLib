# Adding information from partially free blocks

## Experiment and events

Fix any admitted root and ordinary query before setup. Fix a term $\tau$ of $F_jF_l$ in the [full-grid expansion](../lowrankcost/collision.md) for distinct columns. All probabilities below use the reached submeasure before L2 search, $R_2$. In block $b$ write $\gamma_b$ for the expectation of the joint character over one signed colex mask. Let $Z=\prod_{b=0}^{29}|\gamma_b|$. The [direct loss](../lowrankcost/residual.md#remove-terms-by-their-actual-phase) is $L=\sum_b L_b$ and $Z\le e^{-L}$. The old rank event $H$ is the availability of an eligible target with at most 48 bits missing in any of the twelve candidate blocks.

Two events have different meanings. The inexpensive test leaves a term when $H$ fails and $L<24$. Only terms with $H$ false and $Z>e^{-24}$ have positive excess in the exact residual. The latter event implies the former. The distinction matters when the sign of a cosine changes across supports.

## A conditional estimate for one block

Use the [same local observation](../lowrankcost/projection.md#local-test) in each candidate block, including the early-coin restriction where a passing L0 draw is needed. A legal target has $128-k$ independent words after the offset observations. Write $s$ for the number of distinct participating planes reading those words, including the target, and $m=4,8,16$ for the order of its low labels after combination. On the logical grid the target frequency is
$$
 P^t(uI+vR^d)\varepsilon\bmod m ,
$$
up to a common signed permutation of $\varepsilon$. Here $P$ is the packing matrix, $R$ is the signed shift with $R^{128}=-I$, and at least one of $u,v$ is odd. For a singleton set $v=0$. For the double, $d\ne0\bmod128$. Put
$$
 g=\begin{cases}\gcd(128,d)&u,v\text{ both odd},\\0&\text{otherwise},\end{cases}\qquad
 h=k(\log_2 m+4(s-1)).
$$

The kernel of $P^t$ has size $2^{48}$ because each pair requires both its sum and difference to vanish and every singleton has zero kernel. With just one odd coefficient the rotation map is invertible modulo two, hence modulo every power of two by lifting. With both odd, values in its kernel propagate around each cycle by an odd ratio and the shift signs. Its even cycle length is a power of two and the sign product is $-1$. For any odd ratio $a$, $a^{\rm length}+1=2\bmod4$. Closure permits at most two initial values per cycle modulo $m$. Thus the composite kernel has at most $2^{48+g}$ elements by counting fibers. [kernelCount](BlockCover.lean) proves the composition step.

For $n\in\{4,6,8,10,12\}$ take $p=.35,.31,.29,.28,.28$ respectively. Consider an auxiliary mask with independent coordinates of probabilities $p/2,1-p,p/2$ on $-1,0,1$. The probability of hitting the actual support family is
$$
 a(p)=2^{98}p^{31}(1-p)^{97}.
$$
Conditioning on that event gives exactly one signed colex mask. Each copy must pay this cost. Let $w_n(m,p)$ be the probability that the sum of $n$ such **unconditioned** one-coordinate walks is zero modulo $m$. This is the largest point probability, by splitting into two symmetric walks of length $n/2$ and applying Cauchy to a translate of their common law.

Averaging $|\gamma_b|^n$ on the logical grid expands into $n/2$ copies and $n/2$ conjugate copies. Orthogonality kills all terms except those whose signed sum of masks lies in the kernel. The other cells supply fixed factors of modulus one on this grid, even when those factors depend on the mask. Taking the absolute value on survivors and paying $a(p)^{-n}$ allows the independent-coordinate calculation. The unconditioned sum has independent coordinates, with each point mass at most $w_n^{128}$. The [missing-coordinate comparison](../lowrankcost/projection.md#why-missing-words-cost-only-the-indicated-bits) therefore gives the local bound
$$
 E|\gamma_b|^n \le D\,2^{h+48+g}w_n(m,p)^{128}/a(p)^n,
 \qquad D=(2^{32}/q)^{128}.
$$
This bound holds on the block's own successful fibers, before selecting the early proposals. The target can be chosen by a fixed priority order from the permitted local rank information. Choosing the largest observed cancellation and then conditioning on that choice would change the argument.

The [rational calculation](profile.py) uses both cyclic convolution and a binomial return count. Each displayed upper limit on $h+g$ ensures the right side is below $2^{-60}$.

| $m$ | $n=4$ | $n=6$ | $n=8$ | $n=10$ | $n=12$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 53 | 73 | 83 | 85 | 82 |
| 8 | 54 | 78 | 94 | 105 | 113 |
| 16 | 54 | 78 | 94 | 105 | 113 |

For example in a single-plane order-16 singleton, each of twelve blocks could lose 28 words. Four could instead lose 13 each. Either case can miss the old test in every one of the twelve blocks. This is a sufficient pattern, without a claim about how frequently it is realized.

## A joint bound with arbitrary dependence

Give each block the largest $1/n$ it earns in the table using any permitted target, or zero if none qualify. Let $W$ mean that the sum of these credits is at least one. No independence of the twelve tests or of their observed cells is required.

Write $x_b=|\gamma_b|$ and use the selected $n_b$ for the positive credits. On $W$, with $w=\sum 1/n_b\ge1$, weighted AM–GM gives
$$
 Z\le\prod_{\rm selected} x_b
 \le \left(\prod_{\rm selected} x_b\right)^{1/w}
 \le \frac1w\sum_{\rm selected} \frac{x_b^{n_b}}{n_b}
 \le\sum_{\rm selected}\frac{x_b^{n_b}}{n_b}.
$$
This is [cumulativeCover](BlockCover.lean). Enlarge the sum to all locally qualifying block and order pairs. Each summand now needs only its own local observations. Drop any unrelated stops on the nonnegative integrals. Apply the one-proposal comparison through L1 once. For any fixed term,
$$
 \int_{R_2,W} Z\,d\Pr
 \le1.009\cdot12(1/4+1/6+1/8+1/10+1/12)2^{-60}<2^{-56}.
$$
Since $e^{24}<2^{35}$, this gives
$$
 \Pr[R_2,W,\neg H,Z>e^{-24}] <2^{-21}.
$$
It is a joint reached probability for one fixed term. There is no division by $\Pr[W]$ and no claim that the probability of the union over all terms is this small.

## An independent bound on the inexpensive direct test

For $m=8,16$, consider $L<24$ itself. Fix a row of the table below, including $n,t$ and the maximal local cost $h'$. Require at least $n$ blocks in which a permitted target of that order has
$$
 k(\log_2(m/2)+4(s-1))+g\le h' .
$$
The probability of reaching L2 with that many qualifying blocks and $L<24$ is bounded by the last column, in parts per billion. Adding failure of $H$ can only decrease it. Each line is a separate sufficient condition.

| Order | Blocks | $t$ | $h'$ | Upper bound in ppb |
|---:|---:|---:|---:|---:|
| 8 | 8 | 1.25 | 44 | 647 |
| 8 | 10 | 1 | 53 | 657 |
| 8 | 12 | 1 | 60 | 565 |
| 16 | 8 | 2.5 | 71 | 454 |
| 16 | 10 | 2.5 | 91 | 552 |
| 16 | 12 | 2.25 | 106 | 473 |

Indeed if $L<24$, then $1\le e^{24t}e^{-tL}$. Use AM–GM on the $n$ selected factors $e^{-tL_b}$ and enlarge the sum to all locally qualifying blocks. The absolute cosine depends only on the target modulo $m/2$. On the logical digit grid modulo $m/2$, condition on the packed parities. Every packed pair is uniform over pairs of equal parity, since the two-coordinate packing has kernel of size two. Thus the remaining digits are independent uniform modulo $e=m/4$. The signed rotation map on these upper digits has kernel size at most $2^g$ by the same cycle argument. Its output law is dominated by $2^g$ times the full uniform law on the translated grid. This uses no assumption about the parities in adjacent cells.

Write $\ell(v)=1-|\cos(\pi v/128)|$. For $z=.245,.190$ let
$$
 C(z)=\max_{0\le a<128/e}\frac1e\sum_{i=0}^{e-1}
           \exp(-ntz\,\ell(a+128i/e))
$$
over integer offsets. Using the local comparison with only $m/2$ possible target residues at missing words, the joint upper bound is
$$
 1.009\frac{12}{n} D 2^{h'}e^{24t} C(.245)^{121} C(.190)^5.
$$
The [calculation](profile.log) uses downward prices for the losses and upward exponentials. At order four there are no uniform upper bits after fixing parity on this smaller grid. The signed moment test still applies at that order.
