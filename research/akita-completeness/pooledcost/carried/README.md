# Conditional carried energy and the reached response charge

The [fixed proposal law](../law.md) and [Lean definitions](../Statement.lean) use the same [research inputs](../../README.md). All entries in the table are upper bounds.

## Bounds

Use the fixed honest experiment of `historymass/README.md` and `pooledcost/law.md`. The entire root digit matrix and ordinary query are fixed before the shared ideal setup. Retain all labels, repeated addresses, proposal laws and first-success selection through L1, the L2 stops, guards, cap, credit, all multiplier branches and the original direct 73,231-byte proof. The field has order 2³²−99. The root response uses the corrected six radix-eight slots of `reference/model.py`. The zero root has zero charge by `zerorow/README.md`.

Here M(p) denotes one **actual carried middle** energy on a prospective raw L2 mask set. Extend its balanced residues through L2 stops. The sum covers 1,024 channels. Reached expectations include the original mass of reaching L2, without division by that mass.

| Fixed input | Reached expectation of ∑ M(p) | Reached expectation of D |
|---|---:|---:|
| Every admitted input | **5,131,357** | **11.554208067** |
| One nonzero root matrix entry, arbitrary short polynomial there and arbitrary ordinary query | 3,034,603 | 11.114324728 |
| One entry equal to the constant +1 or −1, with zero root partials E0 | 1,889,033 | 10.642317323 |

The middle comparison reduced the earlier [quotient bound](../quotient/README.md) of 11.814468762 to 11.717307265. Pairing opposite positions in the low response and sharpening the moments of the parity count together reduce it further to 11.554208067. The charge can exceed one. The estimates apply to honest expectations. Adding that source’s 8,388,219 low bound gives **13,519,576** for the sum of low and middle. The energy upper bounds also apply with one unselected draw per earlier level, retaining stops. All columns retain their shared L2 masks. [The quotient calculation](../quotient/assembly.log) reproduces the low ceiling.

At **every fixed S2**, even when no T1 window can supply a uniform digit, one side with total squared packed input U has conditional raw mean at most **min(5,011.090448, 6801 U/32000 + 16989/64)**. For the two sides of a physical middle column with sum Z,

    E_m [(Z − 224 t)₊] ≤ 224 b(t)/10⁶.

The same holds with Z equal to twice one side. Here are selected integer bounds from [four.log](four.log). The full table has knots every four through 124 and zero at 128. Between knots use a chord.

| t | Earlier b(t) | New b(t) |
|---:|---:|---:|
| 0 | 45,791,626 | 44,741,879 |
| 56 | 8,882,240 | 8,345,232 |
| 72 | 4,224,955 | 3,593,230 |
| 84 | 2,267,081 | 1,643,804 |
| 88 | 1,806,309 | 1,178,751 |
| 92 | 1,437,050 | 904,542 |

The cases with 896 structurally empty T1 channels have reached expected middle sums **on those channels** at most 1,883,966 for one entry and 1,228,638 for the constant selector. The definition and all counts are in [physical.md](physical.md) and [finish.log](finish.log). Neither those counts nor extremizers of the comparison are assigned a probability.

## Proof and checks

1. [middle.md](middle.md) gives the paired-sign estimate, the packed histogram bound and the four-position trigonometric certificate. It uses actual colex shifts and the placement of the paired logical digits.
2. [physical.md](physical.md) proves the sparse bounds on inputs to the middle and high planes. It includes a two-mask scalar calculation on A1, a rank-one example and the support enumeration.
3. [low.md](low.md) treats opposite positions together and bounds the moments of the packed parity count using the active slices.
4. [pricing.md](pricing.md) integrates the conditional comparisons and explains the exact numerical hypotheses for the charge. In particular the mean energy is never substituted inside an increasing convex price.
5. [sources.md](sources.md) records the prior mathematical query and limits of its use.

Run `bash pooledcost/check.sh --kernel` from the research directory. The [replay driver](../../leanpool/experiment.py) starts with the earlier marginal checks. It recomputes the four-position bounds from signed integer coefficients, verifies the tariff and compares the resulting files with the saved [audit](audit.log) and [ceilings](finish.log). The coefficient search is outside the proof. No optimizer runs during verification.

The Lean pool contains [SignedCarryCost](../pool/modules/SignedCarryCost.lean), [QuarterTurns](../pool/modules/QuarterTurns.lean) and [CarryBudget](../pool/modules/CarryBudget.lean). The argument uses `Independent.mean_add` and `mean_scale` from `Pool.IndicatorAverage`, `DigitLaw.capped_chord` through the existing two-site bound, `LastWindow.event`, `SharedError.hinge`, `price` and `allowance` for the comparison with errors, and `PooledColumns.integrate` for the reached charge. [OrbitCorrections.rotate](../pool/modules/OrbitCorrections.lean) controls the exceptional mask rates across the positions. The three specializations of [OppositePrice.price](../pool/modules/OppositePrice.lean) check the numerical conclusions given the nonnegative error, pointwise price and integrated budget. `CarryBudget.uniform` records the earlier unrestricted arithmetic. The sampler, geometric comparisons and exhaustive integer programs remain separate written and executable arguments.

## Remaining gap

The 100,309-billionths diagnostic in `residualrank/response.md` includes two more unresolved image terms. It remains open by a wide margin. This approach maximizes each column over an image bin, aligns the upper energy curves on a common interval, then uses the multiplier ceiling five. A substantially tighter connection between the actual image data, conditional mask costs and centered multiplier would be needed to infer the diagnostic. The fixed-history example rules out a specific three-value concentration premise. It gives no frequency bound for expensive proposals.
