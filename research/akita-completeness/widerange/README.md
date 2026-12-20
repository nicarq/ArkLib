# The honest response on wider intervals

Fix any nonzero row V whose digit columns outside an interval
of width w vanish. Every row of the table is $s_i V$ with
$s_i\in\{1,-1\}$, and the signed table is admitted. The start,
active subset, values and signs are fixed before the
[shared ideal setup](../historymass/README.md#experiment).
The estimates hold at **every fixed ordinary query** with the
[73,231-byte plan](../refs/schedule-catalog.tsv#L94).

Write $D_*=10^9\mathbb E[1_{R_2}D]$ for the
[original response charge](../residualrank/response.md).
The joint probability of reaching L3 and exhausting its 4,096
proposals, $\Pr[H_3]$, already includes the response. Both
columns below give upper bounds.

| Support width | Sign period divides | $D_*$ | $\Pr[H_3]$ |
|---|---:|---:|---:|
| At most 88 | 8 | 3,029,176 | 0.003354262 |
| At most 53 | 16 | 3,013,234 | 0.003344680 |

There is no requirement on the lane ranks, the nonzero entries
inside the interval or its distance to either end. For width 27
with eight-row signs the [whole image argument](../sparsecost/README.md)
gives a smaller joint bound. No conclusion on later nonce searches
is needed or supplied.

## The last block

Use [the first 280 outputs](../signedcopies/body.md) and
[block 15](../signedcopies/point15.md). For block 29 the last
six outputs have [whole comparisons](../signedcopies/wide29.md).
For each of the first four outputs compare its two halves
separately. No joint law of those halves is required.

* For sign period dividing eight the [two-row comparison](twoearly.md)
  establishes the variation and counting rules. The
  [88-column argument](width88.md) allows four early rows. When
  all four could be involved in the correction, the distance
  between the paired addresses leaves room for at most three.
  The near case has 18 free directions per large field before
  charging the ordinary response product.
* For sign period dividing sixteen the [period-16 proof](period16.md)
  counts two orientations of the slot labels and the
  [53-column argument](cycle53.md) allows a third early row.
  The exceptional orientations use a reduced set of columns
  for output two. The near case has 15 free directions per field.

These estimates use the original affine order on each retained
measure at fixed prospective passing L0 masks. Keep the losses
on their unconditional law. Together the first four outputs
cost below $2^{-248}$ on the near branches. For sign period 16
and starts at least 256 keep the earlier $2^{-90}$ package for
block 29. All comparisons and zero-half exclusions fit the
existing selected image allowance of $5\cdot10^{-12}$.

## Earlier products and deterministic zeros

The [source proof](joint.md) allows the ten late rows and the
single-side sixth product to use different pivot sets. It also
supplies the marginal comparisons, the high scalar counts and
the ordinary and weak openings in the [earlier calculation](../sparsecost/pricing.md).
Let E0 be the ordinary root partial. With E0 nonzero use six
late products per side. With E0 zero use five and remove all
known E0 cells. Each side keeps the four earlier low cells.
Apply the original [one-side inequality](../sparsecost/SingleSide.lean)
before expanding the powers.

For an interval beginning at i take
$R=\{\lfloor u/256\rfloor:6i\le u<6\min(i+w,2560)\}$.
Only these early rows can be nonzero. Delete the deterministic
zero blocks under the [original rules](../sparsecost/pricing.md#deterministic-zero-sets).
The rows in R have different residues modulo four, so a high
stride still touches at most one T1 and one E1 entry of R.
The [layout calculation](wide_layout.py) uses the actual residues
and the following uniform scalar counts.

| Width | E0 nonzero | Scalar count | Row sets | $D_*$ | $\Pr[H_3]$ |
|---|---|---:|---:|---:|---:|
| 53 | No | 47 | 118 | 3,013,234 | 0.002799861 |
| 53 | Yes | 52 | 118 | 2,594,667 | 0.003344680 |
| 88 | No | 48 | 117 | 3,029,176 | 0.002809104 |
| 88 | Yes | 53 | 117 | 2,606,069 | 0.003354262 |

## Combining split images with empty blocks

In physical column j write m for the original image count and
k for the number remaining after deterministic deletions.
We have $k>0$. In band i use the grid price
$$
         h(e)=1+p_i(\lceil ke/m\rceil).
$$
For a whole term e is its energy. For a split term take the
average of $h(2A)$ and $h(2B)$ for its two half energies A,B.
Multiply the sum over live terms by $m/k$. This bounds the
original pooled $W_j$ by convexity before rounding. Indeed
the actual average of m energies is the average of the k
scaled energies, using the two scaled half energies with
weights one half on a split. Monotonicity permits the inner
ceilings and the extra one covers final rounding. Keeping it
even at $k=m$ makes the bound valid throughout.

Outputs 0–3 of block 29 supply one split each in columns 0–31.
Their image contribution in the sorted integral is therefore
$m((k-1)Q+Q_{1/2})/k$ where Q is the grid upper quantile for h
and $Q_{1/2}$ the corresponding half-grid quantile. The other
columns use $mQ$. For this step use density 201/200. For a
split term integrate on each of its two marginals and average.
Each of the eight planes on a side uses that side's 64 words.

For the direct reciprocal keep [the earlier empty-block bound](../sparsecost/pricing.md#pooled-allowance-and-direct-denominator).
Center each live weighted price rounded up at its rounded-up
grid mean. In each split singleton use the centered sum on
one half grid for the norm calculation. The triangle inequality
bounds the norm of the average of the two actual centered sums
by that same bound. The mean and the 2nd, 4th, 6th and 8th
norm estimates are maximized across all layouts for each
width and E0 case before sorting. The first absolute deviation
candidate retains the factor .503. [The guard calculation](wide_guard.py)
takes the smaller of this reciprocal list and the four-split
direct list.

Use [the four-split guards](../pairedlanes/pricing.md#the-two-priced-quantities)
at cutoff $4/5$ throughout, using the fixed-mask comparison
to obtain density 1.000030 for their order-24 norms. Keep
the original credit reciprocal for D. Charge
$432\cdot10^{-12}+2^{-39}$ plus the full direct guard tail
at cost one for direct exhaustion and at $5\gamma S/g$ for D.
Add $2^{-490}$ to the direct branch for retries.
The [integration](wider.py) retains the original positive
part and the full 4,816 opening saving on a known zero block.
The probabilities are upper bounds on the actual reached law.
The first maximizing start in a price log need not describe an
input attaining that probability.

## Verification

Run `bash check.sh` with Python 3.11 or later and NumPy. It
replays the [two-row counts](rank.log), [eight-row signs](width88.log),
[sixteen-row signs](check16.log), [exceptional choices](cycle53.log)
and [source placements](joint.log) before the [prices](wider.log).
The [independent controls](wide_control.py) reassemble the actual
addresses for all 2,560 starts in each case, convolve both energy
grids and compute the sorted sums from the high end. They check
[all 746 integrals](wide_control.log) and the resulting ceilings.
The proofs here are written arguments and finite checks.
