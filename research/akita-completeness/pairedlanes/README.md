# All lane patterns on the listed periods

Take any fixed admitted table with one nonzero digit row V repeated
at all 1,024 positions. A period p refers to its 2,560 digit columns,
allowing a partial final period. Fix any ordinary query before
[the honest shared ideal setup](../historymass/README.md#experiment).
On the [unchanged 73,231-byte plan](../refs/schedule-catalog.tsv#L94)
the original expected response charge is at most **0.000625404**
and joint L3 exhaustion is at most **0.003092805** in either case.

* With identical rows, p is one of 1–10, 12, 14, 16, 18, 20, 24, 28,
  32, 36 or 40.
* With row i equal to $s_i V$, the signs are any fixed pattern with
  $s_{i+16}=s_i$ and the signed input itself is admitted. Here p
  is one of 1–10, 12, 14, 16, 18, 20 or 32.

There is **no lane-rank or high-digit condition** on these families.
In particular the equal pair $(1,1)$ as the only nonzero lane
pair at period one is covered. It has rank zero in the
[modulo-19 test](../fiveactive/sources.md#the-root-test).
The root ranks in the two large fields are both one. The rank
of the four readings below is a different quantity again.

Write $D_*=10^9\mathbb E[1_{R_2}D]$ for the
[original charge](../residualrank/response.md) in parts per billion
and $H_3$ for reaching L3 and exhausting all 4,096 proposals.
The joint bound already includes the response.

| Opening argument | $D_*$ at most | $\Pr[H_3]$ at most |
|---|---:|---:|
| [Unit in the span](../oneextension/README.md#the-span-condition) | 244,444 | 0.002718061 |
| A nonzero pair with both sides nonzero | 625,404 | 0.003092805 |

These cases cover every nonzero row. If any nonzero lane has a
zero mate, it supplies a unit. Otherwise use any nonzero pair.
The period fits in both [covered intervals](readings.md#which-readings-are-available).
When both arguments apply one may take the smaller limits.

## Sources, images and response

The [sixty exchanges](../oneextension/masks.md) exclude an invariant
early string for any nonzero row in the stated periods. For the
signed case absorb each row sign into its mask. From noninvariance
onward use [the early pairs and ten late products](../fiveactive/sources.md#two-early-rows-and-ten-late-rows)
and their [signed projection](../signedcopies/rows.md#ten-late-products-with-the-early-products).
The [previous application](../oneextension/README.md#image-comparisons-and-exceptions)
gives the image comparisons and existing failure allocations,
including the weak-block witness. These steps precede the use
of a lane condition on the opening moments. A whole comparison
also gives the separate halves used here by projection.

For columns 96 through 111 the [two-lane proof](readings.md)
uses four scalar readings of each opening frequency. A rank
below two requires each parity to contain a pair of group labels
eight apart. Those quartets have total weight below .002.
[The opening argument](opening.md) pays their entire contribution,
including possible nonparallel columns, and uses the rank-two
atom everywhere else. It does not require a shared nonzero
lane across input rows.

The [tariff calculation](pricing.md) uses the actual mass through
one for power moments, including first order for signed averages.
It retains the smaller cutoff on the logarithmic bounds. This makes
it possible to pay for all the rank-two tests in the direct joint
estimate. For a unit in the span [the separate calculation](span.py)
uses the previously proved [per-digit errors](../oneextension/incidence_one.log)
rounded upward. Both use the same guards, four split outputs and
per-column prices.

## A comparison for varying rows

For other inputs the following implications separate the
opening requirement from the other comparisons.

1. Use the [separate early pairs and general high inputs](../fiveactive/moments.md)
   including both low projections and the ordinary openings outside
   physical columns 96–111. Keep the
   [fixed-mask comparisons](../fewlanes/pricing.md#keeping-the-raw-mask-mass)
   for the corrections.
2. Use the [four split image comparisons](../splitprice/README.md)
   with the first four singletons of block 29 available by separate
   halves. Keep the [exception allocations](pricing.md#the-two-priced-quantities)
   and zero conventions.
3. In **each root row** require at least one nonzero digit column
   among 0–1,364 and one among 1,366–2,559. Columns and lanes can
   vary with the row. For the first line of the next table require
   a pair with both lanes nonzero in each interval of every row.

Under these assumptions the [row-by-row rank proof](readings.md#different-root-rows)
and [parallel counts](opening.md#parallel-readings) give these ceilings.
The last line checks a coarser count on the same generally active rows.

| Witnesses | Cubic allowance | Quartic allowance | $D_*$ | $\Pr[H_3]$ |
|---|---:|---:|---:|---:|
| Paired | .015 | .004 | 625,404 | .003092805 |
| Generally active | .027 | .008 | 699,637 | .003165797 |
| Single-pair calculation | .053 | .055 | 1,287,939 | .003744542 |

The opening condition alone does not establish the other comparisons
for an arbitrary table. The estimates here do not cover later
nonce searches.

## Checks

Run `bash check.sh` with Python 3.11 or later, NumPy and Lean 4.36.0
with Mathlib. The replay rebuilds the tariff,
[all four reading maps](readings.log), [atoms and spectra](atoms_mean.log),
[reference rates](prices_mean.log), [three prices](totals_mean.log),
[span price](span.log) and [controls](controls_mean.log).
The controls check 512 high layouts, 4,810 order choices,
24 reverse integrations and 64 per-digit rates.
[Lean](readings.md#lean-scope) checks seven statements in the
rank and averaging proofs. The [sorted comparison](../oneextension/SortedCap.lean)
has its own audit. The probability applications are written proofs
with finite checks.
