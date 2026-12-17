# Response digits after the first passing nonce

Private draft, 15 December 2026. We keep the 30-variable fp32 dense schedule fixed and number the root L0. Read [the new concentration argument](transition.md) for the application to L4. No new rejection predicate, message, randomness or proof bytes are needed.

## Three probability questions

Fix an honest prefix at L3. Let $A$ be the event that one fresh response passes the complete predicate and $p=\Pr(A)$. Let $D$ include any desired digits of that candidate. Candidates may be defined before rejection by applying the balanced digit function to the integer responses, even when the resulting digits would not be encodable. An overflow symbol also works.

1. The selected digits given success have law $\Pr(D\in B\mid A)$ for $p>0$. For iid attempts, sum the disjoint masses $(1-p)^i\Pr(D\in B,A)$ and divide by the chance of at least one success. See [the earlier cancellation lemma](../witness/Transfer.lean).
2. The total variation of that law from the one-draw law is at most $1-p$. For any event, write $r=\Pr(D\in B,A)$ and $t=\Pr(D\in B,A^c)$. The difference is $(r/p)(1-p)-t$, with both terms in $[0,1-p]$. This works for a single digit, a full plane or the whole output vector. If the one-draw mass is $u$ and the rejection chance is at most $\beta<1$, the selected mass lies in $[\max(0,(u-\beta)/(1-\beta)),\min(1,u/(1-\beta))]$.
3. The joint probability of success **and** a selected bad property is at most $N$ times its one-candidate probability, even at prefixes with no lower bound on $p$. Pre-sample $N$ candidates at the fixed prefix, take the union of the individual bad events and forget all previous rejections. For 4,096 attempts this costs at most 12 bits. The same union argument works when the property depends on the setup. It needs a valid marginal law for each potential attempt before stopping. It does not condition the setup on earlier failures.

The first and second statements concern a fixed prefix. The third can be averaged over earlier histories. None licenses raising an averaged failure probability to the retry count. [Akita’s discussion on page 70](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=fbb8a3c400def2ce2b19e95cc56b3d8160301535e1658e3a53343e8b6e0b1a65#page=70) distinguishes witness-dependent grinding from a fixed family filter. The [actual selection code](../witness/input/fold_grind.rs#L193) returns the first passing counter in grind mode. For one-shot mode use $N=1$. All claims here use the independent ideal tapes in [Lemma 10.7](../refs/akita.pdf#page=72).

## An exact marginal calculation for arbitrary fixed L3 inputs

L3 has 12 input rows, 512 positions and ring dimension 128. The final 240 polynomials are padding. A response scalar sums 372 signed coefficients, each of magnitude at most 16. There is no field wrap. The coefficient route admits exactly the interval $[-528,495]$. The two balanced base-32 digits are $r=((z+16)\bmod32)-16$ and $h=(z-r)/32$.

[law.py](law.py) computes the exact one-candidate probability of any digit pair at one chosen coordinate for any supplied physical source. It uses the [pinned implementation’s unfiltered support ranks](../refs/stream.rs#L205) below $2^{98}$ and all 31 independent sign bits. This is a strict subset of the full shell. The applicable sampler must be specified when using the calculation. The sign bounds below also work for the full signed shell.

For the first $K$ colex ranks of size-$w$ subsets, choose the largest $a$ with $\binom aw\le K$. The first $\binom aw$ subsets are the full size-$w$ layer on indices below $a$. The rest include $a$ and use the residual prefix at weight $w-1$. For a coefficient row $v$, the count polynomial for each complete layer is the coefficient of $y^w$ in
$$
\prod_{j<a}(1+y(X^{v_j}+X^{-v_j})).
$$
Multiply by the two-sign factors of the forced indices and add the disjoint layers. Negacyclic signs are absorbed by the independent sign bits. Convolve the 12 count polynomials and divide by $2^{12(98+31)}$. The [tests](test_selection.py) exhaust small colex prefixes, including zeros and repeated coefficients. The scalar calculation alone cannot detect failure at a different coordinate.

## A rank-free bound on selection bias

At position $j$, take the 31 largest absolute coefficients in each of its 12 polynomials. Concatenate them to get $b_j$ of length 372. Every scalar at that position, conditional on the supports, is a signed sum with weights bounded termwise by $b_j$ after sorting. If $\max_j\|b_j\|_1\le495$, every candidate succeeds. Otherwise use the hinge bound
$$
\Pr(z\ge u)\le\frac{\mathbb E(\sum_k b_{jk}\varepsilon_k-t)_+}{u-t},\qquad t<u.
$$
Indeed a symmetric sign average of any convex function is nondecreasing in the absolute value of each coefficient, by convexity on the interval between the two larger endpoints. Apply this one coordinate at a time. The hinge majorizes the tail indicator after division. All $\varepsilon_k$ are independent fair signs. Negating all signs gives the other side at threshold 529. A union over the two tails and 128 rotations at each of the 512 positions bounds $1-p$ without assuming independent scalar responses.

[fixed_source](law.py) computes this envelope directly from any 5,904 live polynomials. With a global physical coefficient cap $b$ the comparison sum simplifies to $b(2J-372)$ for $J\sim\operatorname{Binomial}(372,1/2)$. [Exact results](law.json) give the following bounds for the whole response.

| $b$ | Selected distribution TV upper bound | Consequence |
|---:|---:|---|
| 1 | 0 | Every draw fits |
| 2 | $3.64\cdot10^{-36}$ | Negligible shift |
| 3 | $2.53\cdot10^{-13}$ | Negligible shift |
| 4 | $8.184\cdot10^{-6}$ | At most 0.000819 percentage points per event |
| 5 | 0.022898 | At most 2.29 percentage points per event |
| 6 | 1 | The global comparison is inconclusive |

These caps apply to physical coefficients after the trace packing. They are sufficient conditions, not claims that the schedule enforces them.

## Results on the two saved histories

[reached.py](reached.py) recovers the L3 inputs using the independent Rust harness. The original exceptional L4 history has maximum envelope 62. The second history with identical rows has maximum envelope 93. Both are below 495, so the first L3 candidate always fits. At this stage the distribution is unaffected by selection at either fixed input. The [saved marginal laws](reached.json) give the probability for each low digit, in order from $-16$ to 15, at one representative coefficient. Reaching the **prescribed** L4 history can still require particular L3 coins. Conditioning on a future event is different from selecting the first successful L3 nonce.

## Why this does not prove uniform digits for all packed inputs

Consider two complete rows with every physical coefficient equal to $-8$, all remaining entries zero. Within each polynomial the logical first half repeats $(-8,0,0,0)$ and the second half is all $-8$, which packs as required. This is a test of the packed-input relaxation. Honest reachability is unknown.

Every position has the same response polynomial. Each scalar equals eight times a sum of 62 fair signs. Modulo 32 it is equally likely to be 0 or 16 since flipping one sign toggles the residue. Thus its balanced low square has mean 128. Over the full packed low plane the mean is 14,680,064 and the maximum is 29,360,128. The only possible overflow is $+496$ with per-scalar probability $2^{-62}$. Across the 128 distinct rotations it costs at most $2^{-55}$. For the selected low energy $U$ given success,
$$
\Pr[U>10800000\mid\text{success}]
\ge \frac{14680064-10800000}{29360128-10800000}-2^{-55}>0.209.
$$
This uses the bound on the change under selection. The identical rows also show why a Gaussian or independent-coordinate argument for arbitrary packed inputs needs more justification. This example does not establish significant honest failure or a violation of Akita’s completeness theorem.
