# What the six-site comparison can prove

**Unrestricted L3 remains open.** Fix the input and query before drawing
one setup. [Stock.Challenge](../../Challenge.lean), its nonce policy,
the downstream allowances and the 73,231-byte row are unchanged.

The [rank-one calculation](floor.md) isolates a loss introduced by the
proof. Even under the original earlier folds, charging the entire
one-trial direct price costs more than 2⁻¹² on that request. The convex
six-site price costs more than 2⁻⁷. Both statements allow clipping at
one. No refinement of the integration of those same first moments can
make either cost ≤2.5792/2¹³⁶ for all requests. Neither floor is a
lower bound on failure. The [older unrestricted bound](../direct_baseline.md)
still gives the strongest general numerical ceiling established here.

## What changed

| Argument | What it removes | What remains |
| --- | --- | --- |
| [First history](02.md) and [high increments](09.md) | The fixed L2 supports and the sampled signs. The selected upper price is <.63214. | Frequency of earlier histories and cost on other histories |
| [Dense integration](integration.md) | The fixed L2 supports on the second history. Repeated signs are counted exactly before bounding residuals. The selected upper price is ≤.951041596. | Other arrays and offsets |
| [Earlier products](donors.md) | Separate assumptions of uniform low letters and small middle coefficients for qualifying sources. At most three cells per eligible group fail outside mass <2⁻¹⁵⁵, uniformly over requests. | Empty or uncovered sources, product 109 and cross-column dependence |
| [Price checks](prices.md) | An independence premise between low, middle and high cells. There are explicit ceilings for four combinations of offsets and high norms. | Distribution of these combinations and cost of the other columns |
| [One-trial floor](floor.md) | Rules out using the two first moments alone as the entire L3 expense. | A bound on the shortfall of realized outputs |

The [dense offset example](08.md) also rules out a pointwise price
below one on every earlier setup. Its prefix has 112 identical nonzero
cells in product 77, so it lies in the exceptional set of [10](10.md).
The two exception counts in [10](10.md) and [donors](donors.md) need
not be independent. Neither estimate pays for all unqualified histories.

## Which expectation to prove next

Use U(X₃) equal to the mean **direct** column price of the realized
packed X₃, with direct11 where permitted. Set U to 1 outside the domain
of the rotation theorem. Put

    H(U) = min(1, max(0, 40 U − 39)).

The sufficient target is `firstThree f r (H ∘ U) ≤ 2.5792 / 2^136`.
This averages over one fresh L0, L1 and L2 proposal with zero mass after
a failed trial. Compute H on the same output, before averaging over its
930 signs or the shared setup. [SixSite.at_output](../SixSite.lean)
proves the **unchanged** third field and the reached bill bound given
this inequality and a pointwise rejection certificate. The latter
uses the written [rotation theorem](../../l3/rotation.md) for this U.
L4 through L6 retain the selected histories through
[Retained.third_bound](../../RetainedBudget.lean). The diagnostic
budget sensitivity in [09](09.md) is unused.

Equivalently H(U) integrates 40 times the exceedance indicator over
thresholds from .975 to 1. The next calculation should keep the sum
of 512 direct prices together at these thresholds and use the low-cell
covariance count on the earlier measure to bound simultaneous excesses.
The one-cell estimates here supply no product rule. Empty groups and
shared rotations must stay in that calculation. On expensive outputs
a tighter bound on actual rejection may still be needed. The two
[graph estimates](../../RESULTS.md) are separate open obligations of
that alternative route.

## Experimental check of the order of operations

[order.py](order.py) uses 128 fresh L2 proposals per earlier history,
Random(69) reset at each history. All 30 supports and all signs are
redrawn each time. For each output compare the raw direct price,
the grouped convex price with two fixed shift choices, and a greedy
pairing. For the latter expand each cell to 224 weighted positions,
sort the running sums upward and add the next row downward. This
preserves the energy on each draw. No global optimality is asserted.

| History | Price | Sample mean U | U > .975 | Sample mean H(U) |
| --- | --- | ---: | ---: | ---: |
| First | Direct | .141736 | 0 | 0 |
| First | Aligned | .525020 | 0 | 0 |
| First | Shift 20 | .525151 | 0 | 0 |
| First | Sorted | .171458 | 0 | 0 |
| Dense | Direct | .762343 | 26 | .192223 |
| Dense | Aligned | .992811 | 38 | .295945 |
| Dense | Shift 20 | .839628 | 30 | .230618 |
| Dense | Sorted | .793629 | 28 | .211579 |

In the dense sample H of the mean direct price is zero. Its mean
output charge is positive. Exact arithmetic on these samples illustrates
the order of operations. It cannot estimate a 2⁻¹³⁶ tail, the earlier
mass of these histories or the actual admission probability.

## Research ledger and reproduction

[Ten approaches](methods.tsv) were assigned in batches of 3, 3, 3 and
1. [Discovery](discovery.tsv) records each IACR query and the two hits
from each of Denseon and Graphify. No paper claim is used in a proof.

| Batch | Distinct tests |
| --- | --- |
| 1 | [Shared sign counts](01.md), [periodic comparison](02.md), [high tails](03.md) |
| 2 | [Two directions](04.md), [pairing dual](05.md), [tied letters](06.md) |
| 3 | [Joint tilt](07.md), [offset saturation](08.md), [clipped increments](09.md) |
| 4 | [Marginal product count](10.md) |

From the parent diagnostics directory the first command rebuilds both
fixture pairs in a temporary directory, checks their hashes, runs the
ten Python blocks in these notes and then runs the additional checks.
It uses Python 3.12, NumPy and clang++ with C++20. SciPy is used only
for the optional proposal and comparison commands.

```sh
python3 -I -B six/replay.py
OPENBLAS_NUM_THREADS=1 python3 -I -B six/propose.py compare
OPENBLAS_NUM_THREADS=1 python3 -I -B six/propose.py > /tmp/six-weights.txt
cmp /tmp/six-weights.txt six/weights.txt
```

For d=24000 and V=31000, retaining 4, 8, 16, 24, 32 and 48 middle
frequencies gave verified fresh ceilings in billionths of 1160084254,
981422975, 973398483, 872329264, 870496169 and 837295329. Different
optimizer versions can propose different weights. Verification of
[the saved weights](weights.txt) needs no solver.
