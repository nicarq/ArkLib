# The five opening rows at every ordinary query

This test is used only for the [thirteen-block line](README.md). Work separately in either large field and use columns $0\le c<235$. Rows 60 through 64 of $S_1$ consist of the balanced radix-eight digits of the raw E0 partials. We need them independent modulo twelve fixed vectors.

For $r=66,\ldots,76$ put a one at positions $256r+c=16768+11i$, zero elsewhere. For row 65 do the same only on $c\ge128$. In the signed case replace each one by the sign at i, continuing the prefix cycle. These twelve vectors are independent. The eleven full ones have distinct residues in the first 128 columns, and the last one is nonzero only in the second part. They give the [leading terms of a minor](products.md#two-minors).

## The cycle test

First continue the initial motif through all five rows, even if the true table later changes. Each root partial has 256 base-field words arranged as eleven planes of 256 digits each. Pack eight successive planes per column and let $y_c$ be its projection in the large field. The column sequence is periodic with period $L=11P/8$, where $P=64$ or 128 is the length of the motif. The five projected rows read $y_{c+256r}$ for $r=0,\ldots,4$. Put
$$
          z_c=y_{c+11}-y_c,\qquad (Tz)_c=z_{c+256}.
$$

Suppose a combination of the five rows with coefficients $a_r$ belongs to the twelve-vector span on the first 235 columns. Subtract columns c and $c+11$ for $0\le c<224$. In the unsigned case the right side cancels except possibly at $c=117$, the jump to slot zero at 128. Even the first 187 original columns suffice. The combination $\sum a_r T^r z$ vanishes on a whole period except possibly one index. Its sum on the period is zero by the difference formula, so it vanishes there too.

In the signed case discard $c=117$ and every c for which c or $c+11$ is a possible negative entry among the twelve vectors. For phase s these entries lie at
$$
         (16768+11i)\bmod256,\qquad i=s,s+64,s+128,s+192 .
$$
The [enumeration](layout.py) leaves a representative of every residue modulo 88 among the 224 differences at each of the 64 phases. Here the full 235 columns are available. We again obtain a relation over a whole period.

The shift T has order eleven on the column indices, since $\gcd(256,L)=P/8$. The polynomial $t^{11}-1$ has distinct roots over a splitting field. Any nontrivial eleventh root has five distinct conjugates under raising to $q^{1024}$, since $q^{1024}\equiv3\pmod{11}$ and 3 has order five. If $Tz\ne z$, at least one nontrivial eigenvalue occurs in z. A nonzero polynomial of degree at most four over the large field cannot vanish at that eigenvalue. Thus the dependence requires **$Tz=z$**. This argument also covers a dependence using only an initial subset of the five rows, by setting the other coefficients to zero.

[Shift.lean](Shift.lean) verifies this implication. `AkitaShift.unsignedOpeningCoefficientsZero` assumes the field size $q^{1024}$, period 88 or 176, a non-invariant difference sequence and the 187-column relations away from 117. `AkitaShift.signedOpeningCoefficientsZero` takes the same field size, period 88, non-invariance and the 235-column relations away from the specified sign and step exceptions. Both conclude that all five coefficients vanish. `AkitaShift.signedDifferenceRepresentative` proves coverage for every phase. See [the axiom audit](shift_axioms.log). The counting argument below supplies non-invariance outside the exception.

## Counting invariant differences

For every unsigned motif a prototype occurs just once per period. Fix all other prototypes. If two choices of its raw partial both give $Tz=z$, the change in y has support at most three columns per period, since eleven consecutive planes meet at most three eight-plane slots. The change in z thus has support at most six. A nonzero T-invariant sequence needs at least eleven entries. The change in z is therefore zero, so the change in y has period eleven. Its support, if nonempty, would have at least $P/8\ge8$ entries. Consequently y is unchanged. Short-slot injectivity and recomposition recover the chosen partial.

For the signed motif first subtract the hypothetical all-positive sequence. It has period eleven in c and contributes zero to z. The remaining correction has the same three-column support bound, at the single negative occurrence. Differences of two such corrections have coefficient magnitudes at most 14. Since $2\cdot14^2<q$, equal projections imply equal corrections coefficient by coefficient. Recomposing the correction gives minus twice the raw partial by linearity. Hence here too at most one value of that partial permits invariance.

For a fixed choice of the 14 relevant extension coordinates, a prescribed partial costs at most $A^{-64}$, with $A=q$ in the unsigned case or $16\cdot127^4-99$ in the signed one. Indeed in the [multilinear contraction](../earlywide/all.md#the-five-e0-rows), each of the 64 extension outputs has a nonzero weight on one of its own original field words. Fix all other words. Each of the 64 chosen words is independently uniform on the indicated alphabet and determined by that output. The union over both large fields, phases and all $q^{56}$ relevant choices is therefore at most
$$
           2\cdot64\,q^{56}(16\cdot127^4-99)^{-64}.
$$

## When the motif ends

For $k>128$ the first n root rows use the motif. In row $60+r$ of E0 keep the preceding test if
$$
                  2048r+8\cdot187\le11n.
$$
These rows have the same first 187 columns as the continued sequence, so they are independent modulo the twelve vectors by the unsigned argument. Treat the remaining rows in order. Of their first 235 columns at least 48 whole columns use only suffix labels. They contain at least 34 complete fresh partials by [the slot count](layout.py).

The span of the twelve vectors and the preceding opening rows has at most 16 pivot columns. Choose them before varying these 34 or more fresh prototypes. The pivots touch at most 32 labels since an eight-plane column meets at most two partials. Pick a complete fresh label missing all pivots and fix all other prototypes. If the current row belongs to the span, the pivots determine the whole projected row. Its short slots identify that label's partial. The fixed-query cost is at most $q^{-64}$. None of these chosen labels occurs in the preceding rows. This counting step does not condition on success of the preceding cycle test.

Both fields, five rows and all queries add at most $10q^{-8}$. Together with [the earlier count](tables.md) this gives the stated exceptional fraction. No price for drawing an opening point is substituted for the table count.
