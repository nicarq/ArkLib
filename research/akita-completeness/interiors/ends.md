# Twenty positions at the ends of the T1 string

For any fixed admitted input and ordinary query in [the honest ideal experiment](../historymass/README.md#experiment), apply these tests to each of the ten physical rows in block 15 and each of the ten in block 29. A successful test removes that position from the [missed charge](price.md). All twenty comparisons together add less than $79062\cdot10^{-15}$ to the reference estimate. **There is no guarantee that a test succeeds.** These choices are for the analysis of the same proposal on the same setup. The [73,231-byte plan](../refs/schedule-catalog.tsv#L94) is unchanged.

## Observations common to both orders

Use the [earlier two blocks](../affine/README.md#two-more-blocks), with the [corrected radices](../reference/model.py). Fix the setup-independent coins. Defer the target band of 64 big entries, seen here as 1,024 cells of 128 coefficients. Observe $T_0$ and the L0 data through $S_1$, including the products needed in the two binary chains in their evaluation order. Defer all $T_1$ values until this step is complete. Each observation adds affine equations with coefficients known from the previous observations. The conditional law of the tape remains uniform on their solution set. Work before first-success selection and retain no extra pass constraints on the fiber.

For block 15 the partial opening is fixed. Let $Y$ be $T_1[0..3]$ and the first half of $T_1[4]$. These 9,216 scalar words have a linear readout and occupy cells 448 through 1,023 after digitization and packing.

For block 29 observe all of $T_1$. This fixes the response, partial opening and consistency data used in [the second level](../moving/history.hpp#L160). Observe the reduced four $B_1$ products and the reduced opening product $D_1$. In [the two chains](../moving/history.hpp#L74) observe just the two reductions at width 128. These fix the inputs to the width-64 products. No product follows them. The ordinary high parts are still affine readouts, including the high part of the response relation, whose reduction vanishes. Take $Y$ to be the following high parts, omitting the forced last zero of each ordinary high half.

| Cells, end excluded | Widths | Words |
|---|---|---:|
| $[224,432)$ | 2,048 and five of 256 | 3,322 |
| $[752,768)$ | two of 128 | 254 |
| $[832,840)$ | two of 64 | 126 |

This gives **3,702 words**. The remaining cells are fixed. The [layout check](ends.py) reconstructs both blocks using the schedule and the [high-part encoding](../moving/history.hpp#L23).

## Before exposing the band

Let $D$ be the scalar rank of $Y$ on this fiber. Let $P$ be the span of the scalar observations including the linear parts of $Y$. Intersect $P$ with functionals supported on the target band to obtain $W$. For each nonempty choice of active small factors, further intersect with functionals confined to those factors in each cell, then project onto the whole cells of $Y$. Let $h_2$ be the resulting dimension for both factors and $h_1$ the larger dimension for one factor. Use the comparison if
$$
                 \max(4h_2,8h_1)\le 32D-528.
$$
Choose this test before seeing $Y$. One may project onto a smaller union of whole cells recovering a selected affine subreadout instead. Take $D$ for that subreadout and keep all of $Y$ in $P$. Choose at most one successful test per position by the earlier observations and directions.

Indeed, fix a nonconstant character supported on at most twelve scalar output coordinates. After observing $Y$, cancellation on the remaining affine fiber fails only if its pullback lies in $W$. In the two-factor case undo multiplication on both fields and undo packing. At most $16^{h_2}$ digit patterns occur by choosing pivot coordinates. With one factor, [the paired coordinate change](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) gives at most $256^{h_1}$ patterns. Each pair is identifiable by shortness, as shown below. This uses the actual intersections and needs no invariance by shifts. Each possible readout has conditional mass $q^{-D}$ for $q=2^{32}-99$. The sparse character count is below $2^{450}$. With $(2^{32}/q)^{9216}<2$, the union over characters and twenty rows costs less than
$$
                 (251/250)\,20\cdot 2^{450}\cdot 2\cdot 2^{-528}<2^{-72}.
$$
Outside this charge the required sparse expectations agree with the uniform ones.

## After exposing the band

If the first test is unavailable, fix the target band on the same common fiber. Use the scalar direction of $Y$ after this additional observation. One can hold any complement and use just a chosen subset. One can also retain the final two reductions to recover the earlier, narrower observation. Their linear parts are known. Together with the chain high parts, they and the earlier reductions recover all ordinary chain products. Select the restriction from directions before seeing the active words. The [original tests](../affine/README.md#two-more-blocks) and structural zero offer remain available.

For one fixed nonconstant character write $h_j(s)$ for its phase on the eight digits of word $j$ with the target fixed. Put
$$
 M_j=\max_{c\in\mathbb F_q}\left|q^{-1}\sum_s h_j(s)\psi(cs)\right|,
 \qquad A_j=\left|q^{-1}\sum_s h_j(s)\right|
$$
for a fixed nontrivial additive character $\psi$. Here $A_j$ denotes a scalar mean only within this section. In the following moment estimates average over the **original uniform tape**, before imposing any of the observations, stops or choices.

For any fixed set $J$ of words in a physical pool, put
$$
 c_k=[z^{15k}]\,(1+z+\cdots+z^{15})^{2k},\qquad B_k=c_k^8/q^{2k-1}.
$$
For the positive integers $k$ below,
$$
 \mathbb E\prod_{j\in J}M_j^{2k}\le B_k^{|J|},
 \qquad \mathbb E\prod_{j\in J}A_j^2=q^{-|J|}.
$$
To see this, expand at fixed extra slopes. A uniform multiplier gives a uniform functional on the active factors, independently across physical cells. With both factors active, orthogonality enforces zero signed sum in each logical digit separately. For one factor the invertible change after [equation (3)](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) pairs logical positions $i$ and $i+64$, $0\le i<64$. This accounts for the reversal in [packing](../law/prefix.hpp#L33). At width 64 the partners are adjacent planes of one word. Elsewhere partners can lie in different words. Give omitted digits difference zero. Orthogonality for the pair enforces
$$
 a+\sigma b=0\pmod q,\qquad \sigma^2=-1,\qquad |a|,|b|\le15k .
$$
Then $q$ divides $a^2+b^2\le2(15k)^2<q$, so both differences vanish. See [shortPair](Ends.lean). Thus the **joint** expansion enforces the same separate digit equalities even when both sides are used. No conditional independence between partners is needed.

Discard the extra phases by absolute value. Per word the injective digit map and reflection of the second $k$ digits in each coordinate give at most $c_k^8$ tuples, divided by $q^{2k}$. Sum over all $q$ slope choices per word for the maximum. At zero slope with $k=1$ the surviving pairs are exactly the equal words. This proves both formulas.

On a chosen affine restriction with $N$ moving words and rank $d$, let $r$ be the rank of the slopes of the $N-d$ dependent coordinates in $d$ pivot coordinates. The [affine graph bound](../affine/argument.md#a-deterministic-bound) gives bias at most the product of $M_j$ over $d-r$ surplus pivots. It suffices to have $m\le d-r$, in particular $2d\ge N+m$ by [enough](Ends.lean). For a fixed enclosing pool of $n$ words the mean bias on this branch is at most
$$
                 \left(\binom nm B_k^m\right)^{1/(2k)}.
$$
Indeed the product is bounded by the maximum for any $m$ indices in the pool. After this pointwise bound, drop the indicator and use Jensen, bounding the powered maximum by a sum over fixed sets. [adaptiveMean](Ends.lean) gives the finite inequality, with exponent $2k$ and zero cost off the chosen branch. Direction tests, choices of restrictions and ties for that pool are covered by the one maximum. Charge each different pool separately.

If the direction contains $m$ coordinate unit vectors, hold every other word. Those coordinates are now independent uniform and there is no dependent phase. Use $A_j$ instead. The same argument gives the sharper bound $\sqrt{\binom nm/q^m}$. Projection onto $m$ independent coordinates alone would leave the dependent phase present.

## Cutoffs and price

The graph column gives $k,m$ and a sufficient rank on the full indicated pool after holding the complement. The free column counts coordinate unit vectors. The last two columns give exponents $b$ for mean absolute bias below $2^{-b}$. Each repeated pool is charged at its own physical location.

| Block and pool | Copies | $n$ | Graph $k,m$ | Rank | Free | Graph bits | Free bits |
|---|---:|---:|---:|---:|---:|---:|---:|
| 15, full | 1 | 9,216 | 7, 284 | 4,750 | 10 | 105 | 105 |
| 29, full | 1 | 3,702 | 6, 238 | 1,970 | 10 | 107 | 111 |
| 29, first six | 1 | 3,322 | 6, 233 | 1,778 | — | 107 | — |
| 29, chains | 1 | 380 | 4, 144 | 262 | 9 | 107 | 114 |
| 29, final pair | 1 | 126 | 3, 105 | 116 | 8 | 107 | 107 |
| 29, response | 1 | 2,047 | 5, 215 | 1,131 | — | 110 | — |
| 29, width 256 | 5 | 255 | 3, 134 | 195 | 9 | 111 | 117 |
| 29, width 128 | 2 | 127 | 3, 108 | 118 | 9 | 111 | 121 |

Multiply the sum of the applicable bias bounds, including copies, by the [weighted Fourier norms](../frequencies/README.md) and the $251/250$ selection bound. Each position has a single physical row. Sum its own weight and norm once, over ten positions in each block. This gives at most 57,820 and 21,242 quadrillionths respectively. The [exact replay](price.log) adds the forward cost before rounding. It checks each displayed threshold and rejects one fewer surplus or free word at the same exponent. The three [Lean statements](ends_axioms.log) cover shortness, the adaptive finite inequality and sufficient surplus. The disintegration, packing and moment applications above are written proofs.
