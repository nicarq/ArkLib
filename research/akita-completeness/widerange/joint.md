# Earlier sources for intervals up to 107

Use the [signed-copy hypotheses](README.md) and suppose only that
the signs repeat after 16 and V has support inside
I = [i, min(i+w,2560)) with w ≤ 107. This establishes the earlier
source conditions. The [final comparisons](README.md#the-last-block)
use the smaller widths in the main result.

## Late minors

A largest segment of [128,256) outside I has length at least
ceil((128−107)/2)=11. Pick eleven consecutive free columns there.
For any chosen slot u, the signed x labels in any of rows 65–108
run through the eleven slots once on these columns. The ten, six
and eight product lists of sparsecost/sources.py retain distinct
row residues mod 11 for all their image rows. Consequently the
leading terms for that slot occur exactly once per image row,
on distinct columns. The labels themselves may have different
signs. All these setup entries stay free at fixed x.

If the sixth product is from rows 60–64 and E0 is nonzero, choose
its pivot separately. Every 22 consecutive columns there cover a
full period of the E0 string since 22 big slots hold 16 eleven-plane
labels. At least one is nonzero because each label is the digit
encoding of a signed nonzero partial. There is a free segment of
at least 22 columns in [0,256). Choose a nonzero entry there, then
choose u avoiding the five slots of the other rows at this column.
Thus the selected sixth column has no slope and coincides with no
other pivot. It need not be in the eleven-column segment. The short
unit and minor proof in [the earlier source proof](../sparsecost/sources.md) now applies unchanged.

For the individual marginals of rows 65–108 one may simply use the
same minor proof with a single row and u=0. This avoids requiring
alignment of the free segment with a label boundary. Include 44
such tests in the raw bound, still below 2^(-380) in joint.py.
Rows below 65 retain the zero or uniform marginal at fixed coins.
In the earlier low cells the four appearances of each x slot differ
by 256 labels, so their signs still agree. The signed grid, Fourier
error and single-side proof are unchanged.

## Openings and layout

The early S1 rows R touched by [6i,6 min(i+w,2560)) are consecutive.
Even for w=107 the largest start offset 254 plus 642 occupies at
most four rows. Thus each stride-four T1 and stride-sixteen E1 list
touches at most one from R. Both [0,32) and [32,60) contain a row
outside R, giving zero packed entries for openings 12 and 13.
Use the same four-variable estimate. For 16–22 either all products
are zero or a live row determined by the coins gives an affine
half. The proofs for blocks 0–11, 14, 15 and 23–29 use only activity,
the signed label injection and the marginals just verified. Keep
the original deterministic empty-block rules on the enlarged R.

Each S1 column has 44 T0 entries. The E0 count is six below column
128 and five otherwise. Only the latter columns can also have a
suffix entry of row 109. Hence the high scalar count is at most

    50 + ceil(6w/256).

Use 52 through width 85 and 53 from 86 through 107. For E0 zero
one can use 45 + ceil(6w/256). The [address check](joint.py) verifies
the placements and source costs. The [price replay](wider.py)
uses these counts on the two families in the main result.
