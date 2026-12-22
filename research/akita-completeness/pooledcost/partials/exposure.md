# Which opening prices apply

Use the [same physical hypotheses](../fullgroups/README.md). Every root label is active and the two rank losses on deleting the first 640 columns sum to at most two. Expose observations in their actual order, on a raw draw with the earlier independent coins through the passing L0 proposal fixed. Use the notation of [the ten-target comparison](../fullgroups/products.md). Every test below concerns a single target or a declared group under its own exposure.

Use [the six radix-eight response slots](../../reference/model.py#L41) and [the full A0 calculation](../../reference/profiles.cpp#L60). The sparse fixture in [history.hpp](../../moving/history.hpp#L111) supplies the placement and order only. Its example uses radix 128 and omits general quotient values.

## Block 14

Keep the nine-target comparison of [the missing-component argument](../fullgroups/opening.md). For the tenth target separately, its pre-point observations are just $T_0$. The dimension of their dual supported on that band is at most 2,048. On either half of the output every nonconstant character uses both small components. Test the two big addresses containing the partial opening of row 65. After the transform back to logical digits, the [projector comparison](projection.md) at cap 2,048 applies with label 0. It holds simultaneously as a bound for every fixed character, using a single common exception and common random variable Y. It does not assert simultaneous cancellation for every character on each tape.

## The rank of the early readouts

For block 15 first observe $T_0$. The remaining raw readouts here are the whole first four T1 products and the first half of the fifth. Their multipliers depend on the input and L0 masks only. Let d be their joint base-field rank on the native kernel. The whole products add multiples of 1,024 by the two large fields, and the last half adds either zero or 1,024. Indeed any varying field component of the last product on the joint kernel of the preceding readings maps bijectively to its first half. Thus the cases $d=0,1024,\ge2048$ are exhaustive and the case is known before U.

Write L for the observation dual extended by these d readings and the 6,646 [ordinary measurements](../../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). With the L0 proposal fixed each map is determined by $T_0$. The affine observation fiber is uniform. Use $Z_a$ for the subspace supported in the 64 big addresses of target a, Z for all ten together.

## Positive d

For all comparisons observe the two actual binary chains of ordinary products after the earlier observations. A failure of uniformity on either half requires an active multiplier with both small components. Their inputs are fixed by the earlier observed answers. The first chain product at width 128 reads 32 big entries, and the other three binary products use at most four. These observations together are supported in $Z_0$. At target 0, on offsets 28–63 only the first product remains. Its projected span has dimension at most 255 and depends on at most 8,192 bits of its input. The fixed list can include all $2^{8192}$ choices. See [the exact address count](../../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list).

For $d\ge2048$ consider a joint comparison and project to offsets 28–63 of one active target. The full supported dimension before the binary observations is at most $2048+6646+d$. All binary contributions can be subtracted within Z. Thus counting either half's rank failure by all nonzero multipliers and the worst additional cost at target 0 gives
$$
 10q^{128}2^{8192}16^{2048+6646+d+255}q^{-d}<2^{-9000}.
$$
As before, the list is fixed given $T_0$ prior to the d readings. This yields two joint uniform comparisons on all ten targets.

For $d=1024$ we need supported dimensions for the **individual** comparisons, including any binary contribution. Here it is important to use projected spans that allow the entire low band, since subtracting a vector supported in $Z_0$ need not preserve support in $Z_a$ for $a>0$.


Let $P_0=L\cap Z_0$. For $a>0$ let $P_a$ be the projection onto the whole band a of $L\cap(Z_a+Z_0)$. Put $p_a=\dim P_a$. A basis of $P_0$ together with lifts in L of a basis of each other $P_a$ is independent and supported in Z. Project onto each higher band in turn to see this. Thus
$$
 \sum_a p_a\le2048+6646+1024=9718 .
$$
The spaces used here are fixed given $T_0$. If a single target's pullback is in the extended dual, subtract its binary contribution, leaving precisely an element of the span allowed here. Hence if $p_0\le4800$ the list uses at most $2^{8192}16^{4800+255}$ readouts at each multiplier on that target. On a higher band with $p_a\le7000$ the list uses at most $16^{7000}$ per multiplier, since all binary contributions project to zero. The total for both half comparisons at all these positions is at most
$$
       10q^{128}(16^{7000}+2^{8192}16^{4800+255})q^{-1024}<2^{-60}.
$$
At most one target exceeds its limit. Choose any such omission **before** the readouts, using $T_0$. The actual binary constraints are used on the observation fibers. The union over patterns is only for counting failures.

## Zero d

The readouts are now determined by $T_0$. Use the same ordinary and binary observations. The binary chains use two products at width 128 and two at width 64. They contribute at most $2(255+127)=764$ further dimensions. Later multipliers depend only on earlier answers. The conditional setup law is uniform in the described affine fiber, and this observation fixes all of S1 including row 109. None of these choices uses the L1 point.

Let H be this full observation dual. This time use $p_a=\dim(H\cap Z_a)$. The intersections have disjoint supports, so by [WindowSigns.bands](../pool/modules/WindowSigns.lean),
$$
                 \sum_a p_a\le2048+6646+764=9458 .
$$
Omit any target with $p_a>2450$. There are at most three. On either half of the others a hit at a nonconstant character forces the digits of the opening of row 98 to belong to a linear space of dimension at most $p_a$. The projection uses offsets four and five, followed by undoing the same invertible multiplier and packing. Use [the projector comparison](projection.md) at the next larger or equal cap for all but the smallest widths. [The price calculation](price.md) handles the dependence of the width on U.

## A short test for width at most 508

Use all eleven slots of label 768, which are in this row. Take their 176 lane and slot vertices, with 128 time columns. Require independence of all columns modulo the constant column. As in [the common event argument](phase.md#a-common-event-for-every-sparse-frequency), each time column has at most sixteen top digits. The layers are now all eleven offsets in some order. On failure one column belongs to the span of the constant and the other 127. Scalar pivots and the count D there give a raw loss at most
$$
             128\cdot8^{128}D(176,16)<2^{-64}.
$$

At a hit recompose the digits in the projected space. This gives a space of dimension at most 508 in the 512 scalar coordinates of V. Take four independent F-linear tests annihilating it. On the retained table any nontrivial linear combination of the tests on V has phase $\psi(\sum_j u_j V_j)$ with $u\ne0$. The polynomial inside the character is nonconstant since the columns are independent modulo constants already at the chosen Boolean vertices. Integrate a variable with nonzero slope polynomial. That polynomial has degree at most eleven in the other eleven coordinates. The absolute mean of the character is at most $11/Q$ on the **full point**. Expanding the indicator of the four equations by the orthogonality of additive characters gives at most $q^{-4}+11/Q=12/Q$.

Only the 176-vertex test is retained for this last comparison. The other point exclusions may be dropped from its nonnegative price. Thus no bound on a signed average after arbitrary further selection of points is used.
