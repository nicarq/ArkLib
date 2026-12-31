# Leaving a full setup band free

For any fixed coefficients and query and q = 4294967197, both
[exhaustion at L3](../../Challenge.lean) and the reached [bill with
cap 40](../../RetainedBudget.lean) are at most

    1 − q^(−1179688)/140.

This is a written result. [Routes.lean](Routes.lean) proves the exact
setup mass and transfer conditional on the local fresh estimate below.
Compared with [the earlier bound](../direct_baseline.md), the saving
grows by (40/140) q^131072. It remains negligible. No L3 allocation or
later hypothesis is discharged. This is a bound on the whole honest law,
with no claim that the setup chosen in this proof is typical.

## Local estimate

Number ten consecutive bands of 131072 words from 0. Set the first
ten bands to zero except band 5. Leave all later words free. Set the
ten quartic point entries 5 through 14 at index 1 to zero. Impose no
restriction on proposal tables. The event has mass q^(−9·131072−40).

On reaching L2, [second_digits](../../EarlyCells.lean) supplies
arbitrary packed radix-16 digits. [One additional property](../../StockFold.lean)
holds. The L1 image matrix reads only the first 256 · 2048 words.
So X₂ cells 15808 through 29887 are zero, following 12288 response
and 3520 opening cells. Packing stays inside a cell. Only rows 0
through 15 and 29 can be nonzero.

For the last six physical rows of X₃ the following statements use
[the stock sources](../../StockSource.lean).

* As in [opening_select](../DirectBaseline.lean), the opening gives
  the first cell in each active block. The eight planes have energy
  ceilings 14336, 224 and six zeros because entries have magnitude
  at most 16 before decomposition. They start at column 8r for row r.
* Only the image on band 5 of each active block can contribute.
  Its eight cells start at column (240 + 8(10r+5)) mod 512. Each
  costs at most 14336. All 17 tiles are distinct.
* Outer and opening products read prefixes of length 614400 and
  61440 respectively. Both are zero. Compression of zero is zero.
  At least four of the six cells in every column are zero, so
  [direct11](../../l3/rotation.md) applies.

Use [the paired response proof](e.md) with 17 replacing 30 only
in the high-site exponential bound. Zero cells contribute one to
the moment product. The other estimates remain valid even for zero
total energy. A constant lift of the convex interpolation, when
needed, is the largest positive integer deficit after flooring
each interpolated price. It preserves monotonicity and convexity.
[The exact check](sparse.py) verifies all 57345 offsets in each
guide and reprices each residue pair and high magnitude. Prices
are in billionths and include the L2 fresh pass indicator.

| Extra energy | Columns | Tilt × 10000 | Price |
| ---: | ---: | ---: | ---: |
| 0 | 350 | 90 | 365195709 |
| 224 | 13 | 90 | 377137407 |
| 14336 | 141 | 75 | 2265807901 |
| 14560 | 4 | 70 | 2323494761 |
| 28672 | 4 | 50 | 11050777402 |

Thus the fresh L2 mean of L3 rejection, zero on L2 rejection, is at
most 252848643567/256000000000 < .988. Multiplying by the L2
first-passing weight costs at most 1/(1−.0047198061). This gives
at most 139/140. Both the 4096th power and the bill are at most
one-trial rejection. Charge zero on earlier stops and at most one
on the complement. This proves the claim. The checker also tests
bands 6 through 9. The same argument works for 6. For 7 through 9
this particular upper bound exceeds one.

## Savings when the root image has smaller rank

There is a further written improvement. Let T be the linear map
from the setup to all root images modulo q, for the fixed native
input. Let H be the words after the ten bands. For a subset S of
the nine pinned bands write

    r(S) = rank T restricted to (S ∪ H) − rank T restricted to H.

Use A = bands 4,6,7,8,9 and C = all nine pinned bands. Replace the
exponent above by

    40 + min(1179648, 524288 + r(A) + 17792, r(C) + 257664).

The ranks concern this specific map only. At r(C) = 0 the exponent
is 257704. No positive dimension is needed. Both savings can vanish
at larger rank.

To count, start at each base outcome above, fixing also the proposal
tables through L1. The S-variations that admit an H-correction keeping
T unchanged form the kernel of T on S modulo the image on H. Its
dimension is |S|−r(S), counting words. Choose one linear correction
on this kernel once for the fixed input. Impose further linear
equations on the variations, always evaluating their coefficients
at the base outcome. After translation the S entries recover the
variation itself. Subtracting its correction recovers the entire
base tape. Thus even when the extra equations depend on the base,
we may multiply the base count by q to the dimension lower bound.
Use zero variation if that bound is negative.

Here are the extra equations. Keep the indicated products unchanged
modulo q. Each output word costs at most one equation. The counts
follow [productRows](../../StockSource.lean) and [suffix](../../StockFold.lean).
The image and opening digits are fixed before imposing outer equations.

| Outputs held fixed | A | C |
| --- | ---: | ---: |
| Root high part in aQuotient, full outer and opening products | 2048 + 9·512 | 2048 + 9·512 |
| Root first compression pair, full formal outputs | 0 | 512 |
| L1 images | 0 | 110·2048 |
| L1 high part in aQuotient, full outer and opening products | 0 | 2048 + 5·512 |
| L1 first compression pair, full formal outputs | 0 | 512 |
| L2 images on varied bands | 5·17·128 | 9·17·128 |
| L2 reduced outer and opening outputs | 256 | 512 |
| Total | 17792 | 257664 |

Indeed the root response and opening are independent of the tape.
With T fixed, the upper quotient term involving T is unchanged
modulo q. All decompositions and negative bits read residues.
The first compression products on the base are zero, so fixing
them leaves zero input to the second pair. Thus X₁ is unchanged
and its first passing nonce, if any, stays the same. The identical
argument at L1 fixes X₂. In column A the omitted terms use only
the unchanged first 524288 words. In particular the L1 outer
products read at most 458752. At L2 band 5 stays fixed, the
remaining products on inactive rows vanish, and the final two
reduced outputs remain zero. No later L2 quotient is present and
compression is still zero. If a stage stops, omit all subsequent
equations. The saving also holds on a stop. No constraint looks
at the L2 proposal table. This proves the rank formula by the same
fresh test transfer.

Run `python3 -I -B sparse.py`. A separate reduced check enumerates
729 choices of a two-output map on two varied and one correction
coordinate over three elements, with a further base-dependent equation.
It checks the count, injection and correction on every base fiber.
It is an implementation check of the counting rule only. The field
argument and the address counts above are written mathematics.
