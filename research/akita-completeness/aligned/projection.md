# Conditional law of the aligned example

[Result and scope](argument.md) · [Rank computation](check.cpp) · [Shared setup argument](../moving/rank.md) · [Prior single-row correction](../consecutive/projection.md)

## Observations

Use the [same ideal experiment](../moving/energy.md) with the fixed root in [the original control](../moving/controls/aligned.root). A big slot has 2,048 independent uniform base-field entries, a small slot has 128, $q=2^{32}-99$ and $R=\mathbb F_q[X]/(X^{128}+1)$. Distinct tape addresses are independent and repeated addresses share the same word. Lowercase row numbers are zero-based. Assume fresh ideal oracle addresses, encodable first L0–L2 proposals, the opening law in [the earlier calculation](../selectors/openings.md), a nonzero tensor factor and the checked unit at challenge row 109.

1. Fix the early challenges and points. Observe the first four big slots, the root A0 slots 0–9 and the D0 read support. These determine $T_0$ and the D0 product. The B0 products touch slots 352–417. Observe their ordinary contributions separately from slots 352–383 and 384–417. The multipliers are now known. Keep the preimages of those contributions random.
2. As in [the earlier construction](../moving/history.hpp), observe the first F0 ordinary product. This determines $S_1$. Observe $T_1$, the ordinary A1 response product, the four B1 products, D1 and the first F1 product. The other F and H steps use the fixed prefix. These observations fix $S_2$, $Z_2$, the partials $E_2$ and the earlier encoding events. Observe D2 and hence the H2 chain. Fix unused entries outside the selected directions. Every observation is affine on the preceding solution set once its multipliers are fixed. Uniformity on the resulting nonempty affine set follows by finite counting.
3. Select images by the two component rank tests below using only these observations. Reveal the discarded images. Do not yet reveal any of the retained images, the B2 pair, the L3 images or the selected nonce. The scalar and occupancy tests may use the discarded images. Retained entries are replaced by zero placeholders in the fixed-data test. A passing test at this point is constant over all remaining values in the class.

All 17 active rows of $S_2$ have indices in $\{0,1,2,3,6,7,8,9,10,11,12,14,15,23,27,28,29\}$. Require this exact support for the numerical calculation. In particular, $S_2[16..22]=0$. Independently of retained values, position $j$ of $S_3[9]$ uses image number $\lfloor(9\cdot512+j-3312)/8\rfloor$, in 162–225. Dividing by 10 gives a row in 16–22. The image and each of its balanced digits are zero. Packing preserves zero, as do the subsequent inner product and partial evaluation. This removes eight random-output requirements and one partial from the energy estimate. [Lean checks the address implication](Aligned.lean).

## How 164 images remain uniform

For A2 row $a$, consider the map from available setup columns to the 17 images $T_2[b,a]$. In low rows $a=0,\ldots,3$ take the union of the eligible columns of groups $2a,2a+1$, with offsets 0 and 512. The [eligibility function](check.cpp) uses the previous restrictions on earlier reads, allows row 100 in group 0 and row 99 in group 7 and excludes the F2 and potential fresh row-11 positions from group 0. D2 acts only in group 0. Include both D2 restrictions before the image rows in row 0. In upper rows $a=4,\ldots,9$ all 1,024 columns are available for this first test.

A retained row must increase rank over all other rows and the D2 constraints in both degree-64 CRT components. This condition ensures simultaneous lifts of all retained targets with zero change to discarded targets and D2. Indeed a dependence modulo the discarded span would express a retained row in the span of all other rows. Recombine the two lifts by CRT. The A2 rows use disjoint columns.

| A2 row | Small columns | Images retained | Active source rows discarded |
|---|---:|---:|---|
| 0 | 672 | 13 | 9, 12, 14, 28 |
| 1 | 880 | 17 | none |
| 2 | 1,024 | 17 | none |
| 3 | 976 | 15 | 12, 14 |
| 4–9 | 1,024 each | 17 each | none |

Those lifts may disturb earlier ordinary products. The correction must lie in the kernel of **all** A2 outputs and D2.

* In A2 rows 5 and 6 the only additional constraint is each row's contribution to B0. Each [high certificate](high.hpp) finds ordinary rank 511 using negacyclic shifts of ring kernel vectors. Ordinary coefficients preserve the high half as well as the reduced product. Row 4 begins at big slot 256, beyond A1, B1 and D1. Its possible overlap with B2 is harmless because B2 has yet to be observed. Rows 7–9 have no further constraints.
* For the low rows [the solver](../moving/system.hpp) checks each half separately. The local kernels preserve A2 and D2 even without cancellation between halves. They also preserve fixed A3 outputs on that group. This latter restriction only shrinks the available correction space. Scalar ranks for groups in order $6,2,1,3,5,4,0,7$ are $1022,511,0,0,4095,0,2558,2048$. Group 6 handles B1 slice 3 and D1, group 2 handles B1 slice 2 and group 5 handles the ordinary A1 response product. Group 0 handles the two F products and reduced row 100, and group 7 handles reduced row 99. As in [the unit argument](../moving/rank.md#low-directions-and-the-ordinary-products), the remaining variation of row 109 must vanish. Every omitted earlier scalar coordinate is zero on the directions or already accounted for.
* Solve for the scalar residuals in reverse group order. A direction may change coordinates first handled earlier in the list. Those can be corrected later in the solve. It leaves every coordinate first handled later in the list fixed by the definition of the support. The [previous Lean composition lemma](../consecutive/Projection.lean) expresses the two-group step.

For each desired retained change $y$, subtract a correction with matching earlier scalar residuals from an initial lift. This gives a translation preserving every earlier observation and every discarded target. [The joint counting theorem](Aligned.lean) constructs a bijection between the observed class and the product of the retained target space with any one target fiber. Thus the 164 retained images are independent uniform $R$ elements on the class. The argument needs no independence between a multiplier matrix and the observations defining its entries.

## Rank and selection at L3

Now fix the 164 targets. Test the two B2 outputs and the 88 live A3 images by [the local moving-row argument](../moving/rank.md#moving-rows-and-the-actual-b2-pair). The group order above handles B2 output 1 in group 6 and output 0 in group 2. The low correction directions alone suffice after the targets are fixed. The selected digit in a column must occur only once in the entire tested subset including the reserve. For $k$ moving rows, $4a\ge32k+4$ for the number $a$ of such nibble columns outside the reserve. No binary entropy is used here. The same dual argument charges at most $8\cdot255\delta_*2^{-512}<2^{-501}$ with $\delta_*=q/(q-99(170\cdot128+256))$. The 256 extra words allow an independent candidate B2 pair. If the B2 pair lacks rank every candidate fails. Otherwise the uniform candidate comparison gives its actual failure probability. On passing pairs integrate the live A3 images first, then drop the rank indicator only for nonnegative bounds.

Use $\delta=q/(q-99\cdot170\cdot128)<1.001$ for the independent digit comparison at fixed candidate B2. The 1,312 fresh vectors occur once each. Exactly $16,80,152,128,136$ positions respectively have $0,1,2,3,4$ fresh vectors. The five moving rows have $272,344,384,232,80$ fresh vectors. Test all 768 fixed coefficient tables as before. The 40-position [affine argument](../law/next.md#all-partials-use-one-endpoint) applies to each live moving row, charging at most $\delta\,1536^2 q^2/16^{40}$. No comparison with a constant zero row is needed.

Use the previous [one-proposal histogram calculation](../selectors/energy.md#the-probability-of-selecting-a-proposal), extending the integer square table to four vectors and evaluating zero-vector positions deterministically. Require certified rejection $r\le0.12$. Charge histogram exceptions and exhaustion as in that argument. First-success selection bounds a nonnegative selected moment by its one-draw counterpart with factor $\delta/(1-r)\le1001/880$. [The retry lemmas](fragments/Retry.lean) prove the finite geometric identity and a bound averaged over retained histories. They require the one-step conditional inequalities. Shared signs and selection do not justify assuming independent post-selection digits.

## Energy and final arithmetic

Follow [the centered-square proof](../selectors/energy.md#raw-energy-and-partial-openings-in-the-same-inequality). Require raw mean upper bound $h\le800000000$ and variance bound $v\le75000000000000$, including the trace contribution for 1,312 vectors and the sign term computed with the zero row still in the 12-row Gram matrix. The two F spans still occupy 96 binary positions. With raw score $W$, low-plane score $U$, live image-digit score $T$ and partial score $P$, use
$$
 E\le49152+X+cW+P,\qquad X=(1036/1024)U+T,\quad c=12/(11\cdot1024).
$$

At fixed masks, 496 positions satisfy the [single-mask estimate](../single/argument.md). The positions 176–183 and 200–207 each cost at most $224\cdot16^2=57344$, for an excess of $16(57344-19152)=611072$. For $a=2^{32}/q$, $V=141183/4$, $t=8/5$ and $\theta=t/(38192\cdot1036/1024)$, the centering and exponential bound are
$$
 x_0=(1036/1024)(496\cdot19152+16\cdot57344)+88\cdot115248a\le20680794,
$$
$$
 \Pr[G,\ X>x_0+430000]\le\frac{1001}{880}
 f(t)^{496}\exp\left(\frac{88\cdot416aV\theta^2}{2(1-684\theta)}-430000\theta\right)
 <19\cdot10^{-6}.
$$

Here $G$ is the retained event through L3 selection and $f$ is the one-position factor from [the earlier calculation](../selectors/energy.md#completing-the-two-fold-bound). The 16 worst-case contributions require no independence.

At the fresh endpoint, $P$ has conditional mean $m\le11\cdot115248a+1\le1267730$ and variance at most $11\cdot416aV+(11\cdot224\cdot1026)^2\,8/q^2\le161513356$. Centering at $m$ cancels the mixed term with the earlier raw score. Outside the displayed exponential exception, $E>24900000$ implies $c(W-h)_++P-m>1620000$. Its mass is at most
$$
 \frac{c^2(1001/880)v+161513356}{1620000^2}<99\cdot10^{-6}.
$$

Under the [filtered L4 retry assumptions](../fullrank/retries.md), including the covariance, accepted fraction, independent attempts, symmetry and pool bounds there, exhaustion below this threshold costs at most $e^{-13.04}<3\cdot10^{-6}$. Rank, affine, histogram and L3 exhaustion together cost less than $10^{-6}$. The rounded allowances sum to 122 parts per million. [Rational arithmetic](energy.py), [independent checks](tests.py) and [Lean inequalities](Aligned.lean) support different parts of this calculation. The numerical rank certificates and analytical probability argument remain outside Lean.
