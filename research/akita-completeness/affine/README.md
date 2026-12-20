# Which T1 ranks still need a probability bound?

For every fixed admitted root and ordinary query, **whole rank $t'\ge9$ now suffices** in the six T1 windows. Previously the unconditional affine-space cutoff was 15. Rank counts the two large component fields after fixing the local T0 observations and the target entries used by the live rows. This removes ranks 9–14 from the remaining comparison problem, including for inputs that fail the [earlier input tests](../middlelaw/README.md).

The [same scalar estimate](argument.md) gives tests for 20 positions in blocks 15 and 29. These tests can fail. We have no uniform bound on how often the remaining positions miss, or on their expected prices. The **0.004 L3 diagnostic and the full honest-completeness claim remain open**.

Use the [ideal shared setup](../historymass/README.md#experiment) and unchanged [direct fp32 schedule](../refs/schedule-catalog.tsv#L94). The 73,231 bytes are a planner estimate. This calculation makes no claim of an absolute serialization maximum. All tests are part of the analysis. No setup entry, parameter, message or retry changes.

## Rank after fixing a target

Use the [earlier notation](../reverse/README.md#tests-before-observing-the-target). Fix the setup-independent coins on the single-proposal law through L1. For a block $b=23,\ldots,28$ the observation $z=T_0[I_b]$ fixes the nine rows of $B(z)$, the live mask, the active target coordinates $K$ in each band, and the [four designated rows](../halfrows/pairs.md#choosing-the-rows). Test each remaining row separately. Fix $U_K$ and let the uniform tape vary in the kernel of the observations. The nine whole products are affine over the two component fields. Retain the last half of the first product, seven whole products and the first half of the last.

Write $f,g$ for the two ranks of the interior projection, $u,v\in\{0,1,2\}$ for the additional endpoint ranks on its kernel and $D$ for the retained scalar dimension. Then
$$
 t'=f+g+u+v,\qquad D\ge1024(f+g+\max(u,v)).
$$
Either sign embeds into the retained endpoint halves with the other sign fixed. All ranks refer to directions, before learning the values in the affine space.

* If $u=2$ or $v=2$, an endpoint component is free with all other products fixed. Use the [old one-product comparison](../reverse/moment.md#smaller-parts-of-the-window).
* If $u=v=1$, [the two-endpoint argument](argument.md#two-dependent-endpoints) applies at **every** whole rank. It counts both slopes with one short pair of polynomials.
* Otherwise $D\ge1024t'$. For $t'\ge9$ we have $2D-16384\ge2048$. Only 1,024 surplus pivots are needed for [the product estimate](argument.md#a-deterministic-bound).

More precisely use $N$ varying scalar words, omitting constants. For slope rank $r$ on a chosen pivot set the test is $D-r\ge1024$, implied by $2D-N\ge1024$. With $h$ varying halves, $2t'>h$ suffices in the last case. In particular a missed rank-eight case needs all sixteen halves varying and more than 15,360 varying words. The scalar test can also be applied after fixing a prescribed complement. Choose any one qualifying test based on the directions, with ties broken by index. Keep the earlier input, zero, forward, short-column and subset tests.

For **any** remaining positive rank the [four-basis condition](bases.md) is necessary. It tests all 512 subsets of whole rows and controls their shared use of the two endpoints. The same note gives a rank-eight example where even arbitrary scalar restrictions leave the pivot estimate inconclusive.

[The rank enumeration](bounds.log) gives 114 positive integer tuples left by the coarse rank and endpoint rules alone. This is a relaxation. It omits the other tests and says nothing about how often any tuple occurs. The [deficient low-band cases at $t'=0$](../reverse/zero.md#no-rank-left-after-revealing-the-target-entries) also still need attention.

## Two more blocks

Use a separate affine disintegration for each output. Fix its entire 64-entry target band, and the earlier coins as above. Follow the [L0 exposure order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) with the [corrected radices](../reference/model.py). Observe $T_0$, the ordinary L0 products including the response relation, then the products in both binary chains in order. This fixes $S_1$ including row 109. **Defer all T1 values** in this step. After each observation its multipliers are known for the next step. Every solution of the resulting affine equations reproduces the observations, so the conditional tape is uniform on that affine space. Do not condition on a later pass.

| Block | Varying part allowed in the test | Scalar capacity after padding | Sufficient dimension |
|---|---|---:|---:|
| 15 | $T_1[0..3]$ and first half of $T_1[4]$ | 9,216 | 5,120 |
| 29 | High coefficients of $A_1$, four $B_1$ products and $D_1$ | 3,322 | 2,045 |

For **block 15**, the [partial openings](../moving/points.hpp#L87) are fixed by $S_1$ and the coins. They occupy the first 448 small entries. The other 576 encode the listed linear T1 readout. Take $m=1024$.

For **block 29**, now expose all of $T_1$. This fixes its digits. The response $Z_1$, opening $E_1$ and consistency terms are fixed too. The [ordinary response relation](../moving/history.hpp#L160), [four products](../law/prefix.hpp#L105) and opening product are affine in the remaining tape. Reveal the reduced values of the four products and the opening product. Reveal both [binary chains](../moving/history.hpp#L74) stepwise, including their ordinary products. This fixes the bits and compression quotients without requesting the six high halves themselves. The response relation already has zero reduction. Dependencies among these observations are allowed.

Small entries 0–191 encode the T1 tail, 192–223 the consistency term, and 224–431 the six high halves. The rest is fixed. Each ordinary product of length-$d$ inputs has degree at most $2d-2$, so its last high coefficient is zero. This leaves at most $2047+5\cdot255=3322$ varying words. Use the full 3,328 positions only in the unconditional moment calculation. Take $m=768$. In both blocks the dimension cutoff follows from $2D-N\ge m$. A smaller set can qualify separately after fixing its complement.

## Charging actual misses

Let $R_i$ mean reaching level $i$, $H_i$ exhausting it, and $G$ the [earlier good event](../general/README.md#where-the-two-extra-costs-come-from). Use the original no-merge row. Of the 160 residual positions take the following 56 as a set $T$.

* For the six unpriced rows of each T1 window, let $F_j$ be failure of all available tests in an unmarked window. By the preceding result this requires $0\le t'\le8$. The [marked-window exceptions](../middlelaw/README.md#size-of-the-exception) remain in the old error allowance.
* For all ten rows each in blocks 15 and 29, let $F_j$ be absence of the stated scalar comparison. Always allow the structural zero offer.

Let $A_j$ be the original weighted charge capped at one, in its actual slot. Define
$$
 \mathcal L_T=\mathbb E\left[1_{R_2\cap G}
 \min\left(1,\sum_{j\in T}1_{F_j} A_j\right)\right].
$$
This is at most the reached mass on $G$ of any missed comparison. It can be much smaller. If only a few positions miss and all have small prices, only those prices enter. For arbitrary fixed requests the [previous estimate](../middlelaw/README.md#size-of-the-exception) becomes
$$
 \Pr[H_3]\le0.003941497+2^{-159}
 +\mathcal L_T+\Delta_{104}+\mathbb E[1_{R_2}D_{\rm response}].
 \tag{1}
$$
Here $\Delta_{104}$ sums the previous positive excesses for the other 104 positions, unchanged. The 58,503 parts per billion between the reference term and the diagnostic must cover **all** remaining terms. The rank cutoffs alone give no numerical saving out of that margin.

To prove (1), use the old pointwise inequality $y\le1$ and $y\le A+D_{\rm response}$. All charges are nonnegative. Thus one may cap the **sum of missed charges** at one, keeping every other charge intact. Pay one for the whole history on counted exceptions. For an available comparison, drop unrelated restrictions on its nonnegative price and integrate on its own raw fibers. The choice of slot and test is fixed by the earlier observations. The good product event reads only exposed target entries. For the endpoint argument its label union includes every offset. In particular we never select a row using the observed output, or condition a fresh affine law on passing a later test.

On those fibers the absolute bias at each nonconstant frequency on at most twelve words is at most $2^{-256}$. Apply the [polynomial norm bound](../general/README.md#approximate-cancellation-and-repeated-images) to the uncapped majorant, including at accidental zeros. The total approximation cost is at most $2^{-162}$ before selection since the weights sum to at most one. The [raw exceptions](argument.md#one-exceptional-event-for-all-these-spaces) plus this error, multiplied by $251/250$ for L0 and L1, fit with the previous $2^{-160}$ in $2^{-159}$. The [arithmetic](bounds.py) uses rational numbers. The result bounds joint mass and never divides by the probability of reaching L2.

## Marking a later failure

At a reached L3 history let $q_3$ be raw rejection probability and $x$ the **joint** probability of a raw pass and a marked continuation, or the raw pass-weighted conditional loss in $[0,1]$. Under the [first-success hypotheses](../halfrows/transport.md#any-finite-chain-with-shared-setup), with $n=4096$,
$$
 z=q_3^n+\sum_{i=0}^{n-1} q_3^i x,\qquad
 y_*=(z-t^n)_+,\qquad (t-q_3)y_*\le x.
$$
Indeed for $q_3<t$ the excess is at most the geometric sum times $x$, and $(t-q_3)\sum q_3^i\le1$. The other case follows from $y_*\ge0$. Since $x\le1-q_3$, we have $z\le1$. Use the [original constants and prices](../general/README.md#where-the-two-extra-costs-come-from), in particular $K=tS$ and $g=K-\alpha M$. [`marked_proposal`](Affine.lean) gives
$$
 (K-\alpha V)y_*\le P+Sx.
$$
Average on the selected L2 law including $1_{R_3}$. Apply the original raw comparison only to $P$. In the trial inequality replace $u$ by $u+S\mathbb E[1_{R_3}x\mid h_2]$. The same image proof gives
$$
 \mathbb E[1_{R_3}z]\le0.003941497+2^{-159}
 +\mathcal L_T+\Delta_{104}
 +\frac7g\mathbb E[1_{R_2}u]+\frac{7S}{g}\mathbb E[1_{R_3}x].
$$
Here $u=\gamma(\mathbb E_{\rm raw}P-\beta_0 V)_+$. A fallback valid only for exhaustion cannot be used unchanged for a mark. Marking L4 exhaustion yields a bound for $H_3\cup H_4$ subject to counting any other relevant stop explicitly. This leaves the selected L4, L5 and terminal obligations, including repeated abort opportunities, unresolved.

## Verification

Run `bash affine/check.sh` from the research directory. [Affine.lean](Affine.lean) and [Audit.lean](Audit.lean) cover 21 finite statements, including normalized Fourier inversion, the graph estimate, moment and tail inequalities, the two polynomial steps and the marked proposal. [Axioms](axioms.log) are limited to the standard three. The passage from the protocol to affine observations, rank counts, digit orthogonality and integration over selected histories also use written arguments. This is partial formal verification.

[Independent controls](controls.log) test both projections of packing, the digit moments by convolution, the physical positions, all pairs of nonzero slopes for degrees two and four over $\mathbb F_5$, and finite graph and retry inequalities. [The source review](sources.md) records the five repository checks and local paper searches.
