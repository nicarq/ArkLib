# Eight-row signs and 88 consecutive digit columns

Use [twoearly.md](twoearly.md) with sign period dividing eight, replacing its
hypothesis on the number of early S1 rows by support of V inside a
fixed interval I=[j,j+88) of digit columns. Keep the same six whole
outputs and four separate two-half comparisons. The added selected
loss for outputs 0 through 3 remains below 2^(-248).

The possible early rows now occupy at most four consecutive rows,
since 528 consecutive slots fit within four rows starting anywhere.
Use the 88 residue sums as in [twoearly.md](twoearly.md). The row-65 argument
still works since V and these rows give at most five equations
before using the eleven disjoint perturbation slopes.

## Rank on H

Take H=H_a and C=C_a as in [twoearly.md](twoearly.md). Each coordinate p of H
has a partner in C at p+88 for a=0,1 and p−88 for a=2,3. For a=0
one can instead use p+176. Changes with opposite values on each
pair preserve the 88 sums. The largest possible separation among
these indices is 183. To meet them in four different early rows
the interval would have to contain at least 3·256−183+1=586 slots.
Thus at most three early rows are affected by these particular
variations. This proves that adjoining the early equations can
increase the rank gain by at most three beyond the residue sums.
The same argument with V included bounds the gain by four. Apply
the row-65 argument last, so including that row does not increase
either bound.

If j≥256 use a compensator at either c+704 or c+880 outside I for
each earlier variation at c. Both shifts preserve the ordinary
products and the options are 176 apart. Thus neither x nor A0 needs
a charge and the gain including the earlier rows is at most three.

If j<256 the shift by 704 is automatically outside I. For a=0
we claim that even with V the gain is at most three. If I misses
H, for each p choose the partner at p+88 or p+176 outside I. This
is possible because the partners are 88 apart. Otherwise j≤11, so
all early positions lie in the first three S1 rows. A gain of four
would require the restrictions of V and these rows to C to lie in
the span of the 88 residue sums. A row increasing rank on C would
limit the gain to three. In particular V would be constant
on each residue there. Every c of I with c≥53 belongs to C, and so
does c+88, which is outside I. Hence V vanishes at all those c.
This leaves support within [0,53), meeting only two early rows.
This contradicts a gain of four.

## Directions and Y cost

If j<256 the early rows lie among 0 through 8. The second B1 band
is zero and the first one uses only addresses below 72. Expose
both before Y. In the initial dimension argument for Y use only
k in [153,184) with k−88≥72. There are 24 such pairs, so after
the four early equations, V and row 65 there are d=18 lines per
field. This gives ℓ≤113. For j≥256 no advance B1 exposure is needed,
and the full K with the four early rows and row 65 still has a
direction in each field. In this case Y is uniform outside the
usual first-bit loss, since there is no A0 cost.

For a=0 the initial directions are on C, so use the same Y correction
and A0 saving as in [twoearly.md](twoearly.md). For positive a in the far case
j≥256, charge one more whole product for Y. In the remaining cases
charge one more field dimension if the gain is at most three, for
a maximum of four in that field. If the gain is four, the following
directions on C permit Y correction for free before imposing the
separately charged ordinary observations.

* For a=1 pair k in [153,168) with k+88. For a=3 use all of K with
  k−88. Both choices lie within C. More than six pairs are available.
  Impose V, four early equations and row 65. The other entries of
  row 109 on the pairs are fixed given x.
* For a=2 let C'=[32,128) ∪ [195,216) ∪ [224,256) and J=[181,184).
  All 88 residues occur on C'. Thus the total gain on J∪H over C'
  is at most six. The gain of H over C'∪J is at least four, since
  C'∪J is a subset of C. Adding J to C' alone therefore costs at most
  two, leaving a kernel direction nonzero on J. All entries of row
  109 on C' are known given x.

Use the leading bit argument on these fields, choosing the directions
from x and coins before B. One evaluation per positive output per
field suffices. Their actual use in the rank test may touch earlier
ordinary B1 observations, which are still charged explicitly below.

## Numerical costs

For j<256 output zero uses D≤13303−t+ℓ and b=8192 as before. A positive
output uses at most four field dimensions in each factor through Y.
Pay 2047 for A0, 4602 for the L1 observations, omitting the completely
zero B1 band at saving 511. Thus D≤14330, b=0. For j≥256 the
corresponding counts are D≤11256 with b=16384 at zero and D≤12794
with b=0 elsewhere. The two-half price and transfer calculation in
[width88.py](width88.py) checks these costs, all intervals and all corrections.
