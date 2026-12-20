# Opening estimates at low lane rank

Fix an admitted root with all 1,024 digit rows equal and an ordinary
query before drawing the honest shared ideal setup and points. Keep
the [73,231-byte plan](../refs/schedule-catalog.tsv#L94), the same
proposals, selection, carries, credit and [original response
charge D](../residualrank/response.md). The table bounds
$\mathbb E[1_{R_2}D]$ and the probability of reaching L3 and exhausting
all 4,096 attempts there. The direct exhaustion bound already includes
the response. These are joint probabilities or expectations with the
original reach mass.

[Lane rank at least two](../twoextension/README.md) suffices for a bound
at all twenty periods. A [determinant test](rank_two.md) gives a
stronger result for 58 of 64 relative shifts of two monomials.

## Results on fixed inputs

All entries below are upper bounds in parts per billion. The
**lane rank** is the extra [modulo-19 test on lists of
lanes](../fiveactive/sources.md#the-root-test). The examples cover
every lane rank from 0 through 15, including 0 through 8. This
parameter is distinct from the ranks in the 36 individual image
positions and the ranks of the full root matrix over the two large
fields. All roots below have large-field rank one.

| Repeated row in digit columns | Lane rank | Expected response | Direct exhaustion |
|---|---:|---:|---:|
| Scalar 1 in every column | 1 | 95,905 | 2,846,040 |
| Alternate 1 and $-1$ in successive columns | 0 | 95,905 | 2,846,040 |
| $1+X^{16}$ in every column | 0 | 42,249 | 3,051,818 |
| Every one of the original $2^{30}$ coefficients equal to 1 | 0 | 82,909 | 3,091,373 |
| The polynomials $P^{(d)}$ below, in every column | Each d from 0 to 15 | **27,581** | **3,037,553** |

All five rows use the three-template **price**, with a longer cycle
proved separately for the original all-ones table. The first two
also have all exponents below 16 modulo 32. Their centered opening
comparison uses just one active lane. For the actual all-ones table,
[the original packing](../reference/profiles.cpp) gives period five
with $P_0=1+X+\cdots+X^{2047}$ and the other four entries zero.
The two lanes at h zero are equal to $1+Y+\cdots+Y^{63}$ with
$Y=X^{32}$. Use the fixed-parity twin estimate with column one
supplying the zero slots. In particular the original all-ones table
is a different input from the repeated scalar digit row.

### A witness at every lane rank

Put $Y=X^{32}$ and
$$
 P^{(d)}=1+X^{16}(Y^{14}+Y^{27}+Y^{50}+Y^{53})
              +\sum_{i=1}^{d} X^iY^{i-1},\qquad 0\le d\le15.
$$
All entries are binary digits. The largest recomposed integer is
$1+128+128^2+128^3+128^4<q/2$, so the pattern is admissible.
The original test omits lane zero because its mate is nonzero. Its
remaining nonzero polynomials are $1,Y,\ldots,Y^{d-1}$, independent
in both degree-32 factors. This gives rank exactly d, including the
empty list when d is zero.

In the new test the same two lanes at h zero have squared norms 1
and 4. Each of the 1,820 choices of four group indices gives 32
independent rows modulo two, still independent after adding the
all-ones row. This proves the free-parity condition for both lanes,
since reduction of H modulo two is the even-sum subspace.
Every smaller choice extends to four. [lane_tests.py](lane_tests.py)
checks these minors, two negative controls and all 16 old ranks.
The result is [recorded for each rank](lane_tests.log).

## Broader comparisons

Use the [period and source conditions](sources.md) and the
[retained image comparisons](pricing.md). For general earlier
support the following values hold. In the final column add the
[3,704,842 ppb reserve](../repairclass/README.md) only when its
hypotheses are available. This is an alternative to the direct
bound.

| Early comparison | Opening test | Expected response | Direct exhaustion | Response plus reserve |
|---|---|---:|---:|---:|
| Separate pairs | Previous rank 3 or 4 | 245,630 | 4,291,912 | 3,950,472 |
| Separate pairs | Previous rank 5 or 6 | 187,653 | 4,235,552 | 3,892,495 |
| Separate pairs | Single lane, free parity | 267,355 | 4,313,077 | 3,972,197 |
| Separate pairs | Single lane, fixed parity | 414,683 | 4,456,571 | 4,119,525 |
| Separate pairs | Twin lanes, fixed parity | 244,635 | 4,290,995 | 3,949,477 |
| Separate pairs | Both lanes, fixed parity | 190,133 | 4,237,962 | 3,894,975 |
| Three-template price | Single lane, fixed parity | 246,588 | 3,250,703 | 3,951,430 |
| Three-template price | Single lane, free parity | 105,251 | 3,113,084 | 3,810,093 |
| Three-template price | Twin lanes, fixed parity | 82,909 | 3,091,373 | 3,787,751 |
| Three-template price | Both lanes, fixed parity | 29,993 | 3,039,895 | 3,734,835 |
| Three-template price | Both lanes, free parity | 27,581 | 3,037,553 | 3,732,423 |

The single-lane fixed-parity line with separate pairs does not
certify 0.004. The [arithmetic log](replay.log) also includes the
earlier even-support improvement and the two free twin comparisons.
The old rank-three result needs no small high slots. It comes
from [retaining the second basis direction](pricing.md#the-previous-rank-test-also-improves).

Use the 39 whole image comparisons with retained raw L0 timing,
as specified in [pricing.md](pricing.md). For the fixed examples
above the period is one, two or five and the [signed-copy image
calculation](../signedcopies/tail29.md) applies with constant signs.
In blocks 12 and 13 the nonconstant string supplies a nonzero raw
partial polynomial by the [same Boolean test](../fiveactive/README.md#combining-with-the-300-images).
Thus the image and zero-source losses fit the previous
$5\cdot10^{-12}$ allocation. The general price table is conditional
wherever these comparisons are not separately established. A split
law outside these 39 whole-group hypotheses requires its own price
or comparison. Neither the periods alone nor arbitrary rank-zero
inputs guarantee the necessary local projections.

## Extending the previous rank-three condition to twenty periods

Keep the original [lane test and period rule](../fiveactive/sources.md#the-root-test).
Rank at least three now suffices for the following bounds at every
ordinary query. Use the separate-pair general price with $R=245630$.
The extra opening terms above are confined to columns 96–111. They
use the same sorted weights as the previous profiles, with the
deterministic cap of five where indicated. Thus [the split-price
conversion](../splitprice/README.md#reusing-response-estimates) applies.

| Periods | Expected response in ppb | Joint L3 exhaustion |
|---|---:|---:|
| 1–10, 12, 14, 16, 18, 20, 24, 28, 32 | 245,630 | 0.003938320 |
| 36 and 40 | 248,784 | 0.003941265 |

The first line uses the whole comparisons with normalized L0
pricing. The second uses one split in [block 29](../cyclic29/README.md).
Its two ceilings are $\lceil 1.010414R\rceil+240+356$ and
$(3695278+R+1+356)10^{-9}$ respectively.

## Verification

The [mask law](projection.md) controls the lowest two digits jointly
on up to 32 selected words. The [moment proof](moments.md) uses these
digits as witnesses at the common E1 point, counts deficient tuples
and bounds the effect of a single relation at the common L2 point.
The [price calculation](pricing.md) keeps the raw L0 mass outside
the sorted price bounds. None of these tests are added to the
prover.

Run `bash run.sh` with Python 3.11 or later. The script uses the
parent directory as the research source tree unless SRC names
another directory. It rebuilds the tariff, checks all placements,
recomputes the projection bounds, enumerates the tuple incidences
and integrates the added prices in both directions. It compares
the results with [replay.log](replay.log) and [lane_tests.log](lane_tests.log).
The probability reductions are written arguments. The arithmetic
check is separate from the original formal results.
