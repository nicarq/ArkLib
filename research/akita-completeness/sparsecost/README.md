# The original response on a short interval of digit columns

For every fixed admitted input in the family below, and every ordinary
query fixed before setup, the original expected response charge is at
most **0.002973777** and joint L3 exhaustion is at most **0.003306394**.

Take any nonzero digit row V supported in an interval of at most 27
consecutive columns among the 2,560. Any subset of that interval can
be active. Use $s_iV$ at all 1,024 rows for any fixed signs with
$s_{i+8}=s_i$. The signed table itself must be admitted. This includes
one nonzero digit column in any location, with no lane test. The
large-field root rank is one. These estimates concern the
[honest ideal shared setup](../historymass/README.md#experiment)
and the unchanged [73,231-byte plan](../refs/schedule-catalog.tsv#L94).

Write $D_*=10^9\mathbb E[1_{R_2}D]$ with the [original pooled
charge](../residualrank/response.md). $H_3$ means that the prover
reaches L3 and exhausts its 4,096 coefficient proposals. The two
branches concern the ordinary root partial E0. The joint probability
in the table already accounts for the response.

| E0 | Late products on each side | $D_*$ at most | $\Pr[H_3]$ at most |
|---|---:|---:|---:|
| Zero | 5 | 2,973,777 | 0.003251103 |
| Nonzero | 6 | 2,549,930 | 0.003306394 |

## Why the two bounds can be close

Many of the first 60 folded rows vanish identically. This removes
whole image blocks, including their opening energy. It also leaves
too few early products for the [seven early pairs](../fiveactive/moments.md)
used for periodic inputs. Use the four L1 low cells on each side
of the middle response instead. The [low-cell estimate](sources.md#four-earlier-low-cells)
keeps the same common image and prior masks. It gives a small error
after averaging one function on all 128 residues, separately on each
of the four cells.

The [pricing proof](pricing.md) charges the resulting fourth norm
against the actual empty blocks and the smaller denominator factor
they permit. The direct price pays the full bound on the raw proposal.
The separate response charge uses the original multiplier and its
positive part. Adding that response estimate to a separate image
reserve would give 0.004233467 and 0.004378805 on the two branches.
The direct calculation reaches the 0.004 diagnostic in both cases.

## Checks

Run `bash check.sh` with Python 3.11 or later, NumPy and Lean 4.36.0
with Mathlib. The script reproduces the original tariff, [the
projection checks](sources.log), [opening arithmetic and layouts](controls.log)
and [both prices](replay.log). Each branch includes all 119 possible
sets of early rows from the padded intervals. The reverse calculation
checks 345 different integrations. The largest bounds occur already
for the interval starting at column 486. A worst bound for a layout
does not identify an input attaining it.

[Six Lean statements](SingleSide.lean) check the second- and
fourth-power comparisons, the four-block inequality and the lifting
of a scalar error to products of two, three and four factors.
The [audit](axioms.log) lists their dependencies. The sampling law,
rank arguments, [opening comparison](opening.md), Fourier estimates
and probability applications are written proofs with finite checks.
The result gives no universal estimate outside the family or for
the later nonce searches.
