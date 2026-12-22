# A low cell with just one active T0 slot

Keep the original [ideal fixed-request experiment](../historymass/README.md#experiment), masks, columns and 73,231-byte schedule. This sharpens the [low-channel moment estimate](../lowcost/low_charge.md#a-conditional-moment-from-one-channel). In that estimate one active T0 slot now suffices for the old four-slot bound, and two suffice for the old eight-slot bound. This is a statement about the moments **after** the L2 mask average. It does not assert the same improvement for arbitrary characters of an L1 digit cell alone.

For a physical channel set $X=\sum_i(2-1_{4\mid i})(d(z_i)^2-43/2)$ as in that estimate. On the reached good submeasure retain the stated $\sqrt{251/250}$ multiplier. At every order through 16 use the earlier moment ceiling with `error(n,4)` at one active slot or `error(n,8)` at two. The original T1 option is unchanged. Thus the old low-only reductions include the following cases, with the same guard, credit and definition of residual $D^*$ as in [lowcost](../lowcost/low_charge.md). Each fee is an addition to that residual.

| Active slots sufficient for the L1 option | Guard increase | Fraction of credit | Added fee in billionths |
|---|---:|---:|---:|
| 1 | 0 | 0.4 | 22,210 |
| 2 | 0 | 0.05 | 32 |
| 2 | 600 | 0.2 | 14 |

The earlier [root coverage count](../lowcost/low_charge.md#which-channels-can-be-used) now needs only 752 or 756 live root rows respectively for complete coverage. Partial coverage remains valid on any root.

## Average the second mask difference

All comparisons below precede first-success transfer. For a nonconstant physical label $a\bmod16$ in the low residue expansion choose one L1 low cell of the channel. Bound the other L2 mask factors by one at a fixed prefix. Expanding the squared modulus for the chosen block introduces two independent copies $m,m'$ of its mask, with logical label
$$
 y=P_{\rm pack}^{\,T}G(a)(m-m')\pmod {16}.
$$
Here $G(a)$ is the transposed negacyclic convolution up to reflection as in [the original calculation](../lowcost/low_charge.md#the-actual-l2-mask-average). This is the expansion of a square, with no extra proposal in the prover. The term $y=0$ has the old collision bound $p$. We bound the *average* absolute bias on all $y\ne0$ by $\epsilon$.

The label $y$ has sixteen lanes of eight consecutive taps in the L1 convolution of stride 16. Let $J$ count the nonzero lanes modulo 16. For each active T0 slot in this L1 column the mask signs and support are independent of the other masks at fixed tape. Those slots have distinct row indices. Bound the other factors by one. For one slot write $\psi$ for its conditional characteristic function at $y$ after its L1 mask average. Offsets in the other rows can depend on the whole setup. It suffices to bound $\mathbb E|\psi|^2$ for each slot separately. With one slot take its square root, and with two apply Cauchy to the two factors. The T0 images may coincide.

## A single field word

The [eleven-digit layout](../lowcost/activity.md) takes a slot from eight consecutive planes of 256 field words, using at most two word groups. Each selected T0 image is marginally uniform by a nonzero short unit. Enlarge the raw words to the centered interval $[-2^{31},2^{31})$ on the nonnegative square at total density $\rho=(2^{32}/q)^{512}$. On this grid the lower ten balanced radix-eight digits are independent uniform on $[-4,3]$. If their recomposed value is $r$, the top digit is an independent uniform choice from $-2,-1,0,1$, shifted by $1_{r<0}$. The sign of $r$ is the sign of the highest nonzero lower digit.

For a single word set $\omega=\exp(2\pi i/16)$. A character with $m$ nonzero lower labels and top label $c$ has absolute expectation at most
$$
 (19/25)^m(91/100)^{1_{c\ne0}}. \tag{1}
$$
Omitted digits have label zero. Here are the finite details used in [slot_bound.py](slot_bound.py). For a uniform lower digit $x$ and nonzero $t$,
$$
 |\mathbb E\omega^{tx}|\le.642,\qquad
 |\mathbb E[1_{x<0}\omega^{tx}]|+1/8\le.76 .
$$
Consequently the expectation of the lower phase times the negative-sign indicator is at most $.76^m$ in modulus. Strip off a leading zero label by conditioning on that digit. At a nonzero leading label the negative term fixes the sign, and the zero term continues the same recursion at cost $1/8$. The remaining full-digit factors cost at most $.642$ each.

For $c\ne0$ put $d_c=|\sum_{j=0}^3\omega^{cj}|/4\le.91$. Also $d_c|1-\omega^c|/8\le.063$. Strip higher zero labels by conditioning until reaching the first nonzero lower label $t$. If a higher digit already decides the sign the product bound is immediate. Otherwise
$$
 d_c\big|\mathbb E\omega^{tx+c1_{x<s}}\big|\le.683\qquad(s=0,1).
$$
This bounds the case $m=1$ by mixing over the lower sign at $x=0$. For $m>1$ take $s=0$ and add the zero-digit correction using the indicator bound above. The cost is at most $.683(.642)^{m-1}+.063(.76)^{m-1}\le.91(.76)^m$. For $m=0$ the top average suffices. This proves (1) without assuming independence of the top digit and lower digits.

## Each active lane

Expand the square for one L1 mask. Write $D$ for the binary difference of the two L1 supports. In one active lane divide the taps by their highest common power of two and reduce modulo two. A retained bit of the resulting binary convolution with $D$ forces a nonzero phase label at that entry modulo 16. The filter is nonzero of span at most seven. Each lane sees at most sixteen top entries and the other entries are lower digits. Mark sixteen positions at the higher cost even where no top is present.

By (1), independence across field words and Hölder over the $J$ active lanes, it suffices to bound the expected product in one lane with every factor raised to $J$. The binary filter's kernel lies inside the ideal $(1+Y)^{121}$ in the length-128 cyclic binary ring. The filtered difference has even weight, since each support has exactly 31 entries. Every output probability is bounded by the zero-output probability, by Cauchy on the autocorrelation of the two identical filtered support laws. This is at most $p_*=\operatorname{collision}(121)$ from [the support count](../lowcost/low_charge.md#computing-the-support-charges). With $u=(19/25)^J$ and $v=(91/100)^J$ we have therefore proved
$$
 \mathbb E|\psi|^2\le \rho p_*
 \frac{(1+u)^{112}(1+v)^{16}+(1-u)^{112}(1-v)^{16}}2 . \tag{2}
$$
One can cap the resulting bias at the original [slot bound](../lowcost/activity.md). If every label in $y$ is divisible by four, each word's digits are independent uniform modulo four on the grid, including the top conditional on its lower digits. Every nonzero phase then vanishes. It suffices to charge $\rho p_*$ for the square using any one active lane.

## How often few lanes remain

When $a$ is divisible by four use the preceding special case. Otherwise write $a=2^s a'$ with $s\le1$ and $a'$ nonzero modulo two. For $1\le j\le16$, retain the $8(16-j)$ logical positions outside an arbitrary set of $j$ lanes and let $f$ be the corresponding projection of $P_{\rm pack}^{\,T}G(a)$ modulo sixteen.

The image of $f$ contains every vector with entries in $\{0,8\}$. Indeed, in the integral negacyclic ring localized modulo sixteen, $1+Y$ has 128th power associated to two by the [earlier divisibility calculation](../mixed/argument.md#reading-a-mask-from-low-bits). More explicitly, modulo two the filter $a'$ has order below 128 in $1+Y$. Lifting a unit modulo two gives a unit modulo sixteen by the finite geometric series. The ideal generated by $a'$ contains two, since the order below 128 persists on lifting and $2$ is associated to $(1+Y)^{128}$. Reflection preserves this assertion. The packing transpose image contains all doubles by the sum-difference identity. Thus even before projection the composed image contains every multiple of $2^{s+2}$, which suffices.

For the binary reduction $p$ on the domain of $f$, the image $p(\ker f)$ has dimension $8j$. In fact
$$
 |p(\ker f)|\,|\ker(2\cdot)_{\rm target}|=|\operatorname{im}p|.
$$
[MaskParity.kernel_projection](pool/modules/MaskParity.lean) proves this identity for finite abelian domains when $\ker p$ consists of the doubles and $\operatorname{im} f$ contains all target elements killed by doubling. Thus whenever $J\le j$ the L2 support difference lies in one of $\binom{16}j$ binary subspaces of dimension $8j$.

Project each such subspace injectively onto $8j$ coordinates. A projection of weight $w$ determines at most one difference and its full weight is even and at least $2\lceil w/2\rceil$. The number of ordered supports for a prescribed difference of weight $2k$ is bounded by $U(2k)=\binom{2k}k\binom{128-2k}{31-k}$ for $k\le31$, zero afterwards. It decreases with $k$. Hence
$$
 \Pr[J\le j]\le \min\left\{1,\binom{16}j\,2^{-196}
 \sum_{w=0}^{8j}\binom{8j}w U(2\lceil w/2\rceil)\right\}.
$$
Sum the differences of the decreasing bias bounds from (2) times these cumulative probabilities. Counting $J=0$ here only increases the error. The two ceilings are $2.557\cdot10^{-14}$ and $7.29\cdot10^{-28}$. Adding the old exact zero-label charge separately gives a second norm at most $\sqrt p+\sqrt\epsilon$. All further [moment and price steps](../lowcost/low_charge.md#from-labels-to-moments) are unchanged. The computation compares the two ceilings directly to the old bias budgets. The proof connecting the filters to the physical reads is a written argument.
