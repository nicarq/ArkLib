# Raw energy and the first accepted nonce

[Results](argument.md) · [sign calculations](moments.py) · [reached prefix](fold.py) · [checks](review.md)

## The selection law for a fixed input

Hold the entire history through S3 fixed. At each fresh L3 proposal the twelve rows use independent weight-31 challenges. The same challenge is used in all positions of its row. Use the first $2^{98}$ supports in colex order and independent fair signs. The proposal passes when **all** unwrapped coefficients are in $[-528,495]$, the two-digit balanced base-32 range. Write $A$ for passage, $r$ for one-proposal failure and $W$ for the sum of squares with periodic weights $1,2,2,2$. There are 4,096 attempts.

For an event $B$ of one proposal, the joint probability of selection and $B$ on the selected proposal is
$$
 \Pr(A\cap B)\sum_{i=0}^{4095}r^i.
$$
This includes zero mass at $r=1$. For $r<1$, conditional on obtaining a response, the law is the single-draw conditional law given $A$. The pass probability and the numerator must both be averaged over the support distribution **before** using the geometric sum. For varying histories average the whole joint expression, retaining the earlier selection weights. A proposal that fails can be assigned an unwrapped $W$ for analysis even when the implementation stops early.

## Pairing opposite signs

Write $A^-$ for passage after reversing every sign of every row on the same supports. The transformation preserves the proposal law and $W$. Put $C=A\cap A^-$ and $D=A^c\cap(A^-)^c$. For **any sign-even event** $B$,
$$
 2\Pr(A\cap B)=\Pr(B)+\Pr(B\cap C)-\Pr(B\cap D).
$$
Indeed the sum of the two pass indicators is $1+1_C-1_D$. In terms of the minimum and maximum unwrapped coefficients $l,h$, the event $C$ is $\max |z_j|\le495$. The event $D$ is
$$
 l\le-529\quad\text{or}\quad h\ge529\quad\text{or}\quad(l\le-496\ \text{and}\ h\ge496).
$$
In particular, a single excursion to +496 need not discard the energy of its whole sign pair. Reversal is only a measure-preserving change of variables. It introduces no extra nonce. The exact failure rate is $(\Pr[\max|z_j|\ge496]+\Pr(D))/2$. A computable upper bound on $\Pr(D)$ uses individual absolute tails at 529 and opposite pairs via $z_i-z_j\ge992$. These are linear forms on the same signs. Same-side pairs and exact duplicates need no separate charge.

For an even score with mean $\mu$ and variance $\sigma^2$, put $b=\Pr(D)$. In the covariance with that score, replace the rejection indicator by the average of the two rejection indicators. Its values are $0,1/2,1$, with mass $b$ at 1 and $2(r-b)$ at $1/2$. Therefore
$$
 |\mathbb E[W\mid A]-\mu|\le
 \frac{\sigma\sqrt{r(1/2-r)+b/2}}{1-r}.
$$
This saves $(r-b)/2$ in the variance under the square root compared with using the original indicator. Equality of the two estimates is possible.

## What follows on the six-block placement

Take the [fixed assignment](../rawjoint/layout.json) and its [earlier one-draw estimate](../rawjoint/trace.json). The mass of reaching S3 on earlier first proposals with **every** support trace above 996,000,000 exceeds .606670. On that class the first proposal has $W>996000000$ with probability at least $3/97$ by the [quadratic sign estimate](../rawjoint/raw.md). The [reverse digit estimate](../high/rounding.md#5-reverse-implication) charges less than $2^{-182}$ for first passage with $W>996000000$ and $H\le850000$, integrated over histories. Here $H$ is the energy of the high plane. Thus for joint masses including the indicated earlier class,
$$
 2\Pr(A,\ H>850000)+\Pr(D,\ W>996000000) > .018762.
$$
In particular the disjoint union of these two events has mass above .009381. The second term asks for large energy and **both orientations failing**. The previous alternative charged every rejection. A bound on that second term below .018762 would give a positive lower bound on large selected high-plane energy. Its actual size on the six-block placement remains unknown. The inequality gives no positive lower bound on completeness failure.

## Computing restricted moments without independent output assumptions

Fix supports. Let $z_j=u_j^\top\epsilon$ for the common independent signs, $G=\sum_j w_j u_j u_j^\top$, $p_\emptyset=\operatorname{tr}G$, $p_{\{i,k\}}=2G_{ik}$ for $i<k$, and other $p_S=0$. The coefficient functions of $1,W,W^2$ in the monomials $\epsilon_S$ are respectively the unit, $p$, and $p*p$ with convolution by symmetric difference of index sets. For any tested integer direction $u$ the generating polynomial for the signed counts on the atom $u^\top\epsilon=a$ is
$$
 C_S(a)=[x^a]\prod_{i\notin S}(x^{u_i}+x^{-u_i})
                     \prod_{i\in S}(x^{u_i}-x^{-u_i}).
$$
Sum these counts against the three coefficient functions. After division by $2^n$ these give the probability and the first two unnormalized moments on the atom. Changing the sign of $u_i$ matters only if $i\in S$. The [code](moments.py) groups by the sorted list of marked magnitudes and retains that sign. Terms with a marked zero disappear.

Let the resulting integer counts be $N,S_1,S_2$, $d=NS_2-S_1^2$, and let $t$ be an integer. If $S_1\le tN$, the number with $W>t$ is at most $\lfloor Nd/(d+((t+1)N-S_1)^2)\rfloor$. If $S_1>tN$, it is at least $\lceil N(S_1-tN)^2/(d+(S_1-tN)^2)\rceil$. These are one-sided variance bounds on nonempty atoms. Each scalar partition also bounds the entire tail by summation. For the rejected part of that tail, take the largest scalar lower bound and the sum of scalar upper bounds. Subtract in the appropriate order and cap the passing upper bound by every scalar's passing estimate. A difference direction can be used in the restricted-moment identity even though the code for the full passage test uses the actual scalar directions.

[Exhaustive checks](moments.json) on three correlated forms in eight signs recover exactly 8 of 256 passing outcomes above 200 and 0 above 300. These are small validation cases. Building the squared coefficient table explicitly for 372 signs at every support is costly. The large example below uses repetition and sharp scalar bounds to avoid that enumeration.

## A reachable prefix with positive rejection

Start from the [14-entry root and flat setup construction](../high/controls.md). Keep the root, prescribed endpoints through S3, earlier first challenges and existing setup values. With $x=-2022213768$, set $x\bmod q$ at the additional scalar addresses
$$
 128(1024r+235)+4(k\bmod16)+\lfloor k/16\rfloor,\qquad
 0\le r<10,\quad16\le k\le46.
$$
This prescribes 1,913 nonzero words. Their joint probability alone is below $2^{-57390}$ because each word has mass below $2^{-30}$ under the ideal setup. This is a support example, not an estimate of how often similar histories occur. The [two reconstructions](prefix_budget.json) agree on the packed L4 main input for the specified first mask and zero endpoint. The earlier inputs and products use one shared tape. The construction only asserts reachability in the [specified model](../reachability/prefix.md).

At positions 384 through 463 only row 9 contributes. It supplies 70 copies of $-8h$ and ten of $-7h$. The length-128 vector $h$ equals two at 16 through 46, zero at 96 through 110 and 112 through 127, and one elsewhere. Its squared norm is 190. Row 9 vanishes outside those positions. The largest exposure envelope elsewhere is 279. Hence only row 9 can cause a rejection. Its largest possible absolute response is $31\cdot16=496$. Only +496 fails.

A coefficient attaining +496 must use **all** 31 doubled sites, with all signs forced by the negacyclic wrap. For each output $i$ take the support $k=(i-j)\bmod128$ with sign $-1$ if $i\ge j$ and $+1$ otherwise, for $16\le j\le46$. For the sorted support $k_1<\cdots<k_{31}$ use the rank $\sum_j\binom{k_j}j$. Exactly 96 distinct signed masks have rank below $2^{98}$. None has its opposite on the list. Repeated copies fail together, so the marginal sum is 70 times the actual probability
$$
 r=96/2^{129}=3/2^{124}.
$$

Write $W=R+W_9$. The other positions depend only on the other eleven challenges, hence $R$ is independent of both $W_9$ and the rejection indicator. Write $N=2^{129}$ and $m_v$ for the multiplicity of energy $v$ in the [rejection histogram](fold.json), summing over the two recorded digit scores. For **every** threshold
$$
 \Pr(W>t,A^c)=N^{-1}\sum_v m_v\Pr(R>t-v).
$$
The minimum rejected $W_9$ is 1,397,414,900. Below this value the joint tail on rejection is exactly $r$. Thus the selected tail given that a nonce was obtained equals $(\Pr(W>t)-r)/(1-r)$ in this range. This formula does not give an exact value of the unrestricted tail on its own.

Use the [common-support moments](../rawjoint/realized.py) to subtract the first two rejected moments of $W_9$ and add the independent contribution back. The mean before selection is about 85,775,944.04633431. Given rejection it is about 1,432,496,011.01135. Conditioning on passage lowers the mean by approximately $1.899674197\times10^{-28}$. The [exact rational values](fold.json) avoid cancellation in this small difference.

## Bounds on large selected responses

For the row-9 challenge $c$, put $J_h(c)=\sum_i w_i(hc)_i^2$ using negacyclic multiplication. Then $W_9=4970J_h$. For the 79 clean row-7 positions the cost is $4906J_{\mathbf1}(c_7)$. The other six positions add at most 19,804,288 as in the [two-path argument](../rawjoint/selected.md).

For a lower bound take $a_i=\lfloor((h\sum_{k=0}^{30}X^k)_i+6)/12\rfloor$. Compute $b_k=\langle a,X^kh\rangle_w$. By Cauchy–Schwarz, $4970(\sum_k b_k c_k)^2>t\|a\|_w^2$ suffices. Count this event by the [signed colex recurrence](../high/walsh.py) on the exact prefix of support ranks. Subtract the rejected masks counted and add their opposites when the projection missed them. Those opposites pass, and the row-9 energies agree. The resulting count divided by $N$ is already a lower bound on first passage above the threshold.

For the upper bound let $L_j=|h(e^{\pi i j/128})|$ and $C_j=c(e^{\pi i j/128})$ for odd $j$ modulo 256. In the weighted Parseval formula the diagonal weight is $7/4$ and the other three frequencies at offsets 64, 128 and 192 have coefficient $-1/4$. Bounding the two orientations of each cross term with $2|C_jC_k|\le |C_j|^2+|C_k|^2$ gives
$$
 J_h(c)\le\frac1{128}\sum_j d_j|C_j|^2,\qquad
 d_j=\frac{7L_j^2+L_j\sum_{s=1}^3L_{j+64s}}4.
$$
The [interval calculation](spectrum_bound.py) gives upper ceilings $19018,1045,595$ on the first three prices among the conjugate pairs for $h$, and $11699,1318,482$ for the flat vector. The first pair has index 1. Apply the top price to $2|C_1|^2$, the next to $2\cdot961$, and the third to the remaining mass out of 3,968. This redistributes mass upward since $|C_j|\le31$. For row 7 also use the previous summation-by-parts bound. Use the [16-axis projection counts](../rawjoint/selected.md#upper-count) on the full signed shell for the upper numerator. Only this enlarged shell is used with rotation invariance. Subtract $96N$ actual rejected pairs before dividing by $N(N-96)$. The full table is in [lower counts](fold.json) and [upper counts](spectrum_bound.json).

| $t$ | Lower bound on $\Pr(W>t\mid A)$ | Upper bound |
|---:|---:|---:|
| 752,500,000 | $2^{-35}$ | $2^{-9}$ |
| 996,000,000 | $2^{-52}$ | $2^{-20}$ |
| 1,100,000,000 | $2^{-62}$ | $2^{-25}$ |
| 1,350,000,000 | $2^{-107}$ | $2^{-40}$ |

## Every admitted response on this prefix fits the L4 budget

The per-scalar cost is $f(z)=(z-32d)^2+d^2$ with $d=\lfloor(z+16)/32\rfloor$. On row 7 the multiplier is odd in $[-31,31]$, so $\max(69f(-8j)+10f(-7j))=9812$. On row 9 the passing range is $-61\le j\le62$, giving $\max(70f(-8j)+10f(-7j))=37590$. The other six caps give $3\cdot257+2\cdot260+337=1628$. Multiply their sum by 224 to get $U+H\le10982720$. In addition $U\le6494208$ since the low digit of an odd multiple of eight has magnitude eight. Thus $W>1100000000$ forces $H>915000$ by $\sqrt W\le\sqrt U+32\sqrt H$.

The fixed A3 images cost 14,336. At most eight source rows have nonzero partials, costing at most $8\cdot344960$ for **any** endpoint. The suffix costs at most 49,152. The [total](prefix_budget.json) is at most 13,805,888. Using the [filtered L4 assumptions](../single/admission.md), Markov at this energy, the scalar encoding allowance and the sampler depletion probability gives per-attempt passage at least .446522. Thus $(3/2^{124})^{4096}+(1-.446522)^{4096}<2^{-3494}$. This concerns exhaustion at L3 or L4 given the earlier prefix and fresh ideal draws. It gives no bound at L5 or on other histories.
