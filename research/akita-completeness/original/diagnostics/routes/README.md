# Three routes to a uniform L3 exhaustion bound

**The useful numerical bound is open.** For every fixed coefficient
array and query the best whole-event bound obtained here is

    exhaustion f r 3 ≤ 1 − (4294967197)^(−1179688)/140.

It holds also for the reached cap-40 bill. [The proof](sparse.md)
leaves 131072 more setup words unrestricted than the previous
bound, and gives a rank-dependent improvement. The worst-case
saving remains negligible. Even a .99 ceiling would be new.
The target [third estimate](../../RetainedBudget.lean) and all three
later estimates are open. No conclusion of protocol failure follows.

## What would give a useful number

Use [the two orientations](interface.md). Split the actual L3
response into the first six rows R and remaining rows B. The reached
probability of all |R| ≤ 512 and all B in [−528,495] is at least
.27401, counting previous stops as zero. Let D be the event that
these conditions hold but both B+R and B−R fail the range test.
The failures then occur at distinct sites.

    exhaustion and the reached bill are each ≤ .726 + Pr[reached and D].

An upper bound .264 on the remaining term would save one percent
uniformly. This is a milestone, far from the original budget. On
two fixed histories the observed counts were 2 and 4 in 256
attempts. Those are measurements with no worst-case implication.

**Recommendation.** Compare two L2 masks on the same earlier setup,
keeping the raw difference through the digit carries. [The paired
calculation](paired.md) already cancels every other row before using
a single honest T₁ marginal. It gives an actual tail for the low
digits, including rank-deficient inputs. The missing step is to
control how often both orientations fail on this same comparison.
The middle digit is periodic modulo 256 and the high digit changes
at its carry thresholds. The packed T₁ digits supply residues
modulo 16 only. Extending the argument by simply declaring them
uniform modulo 256 would be invalid. [A first exact test](lifts.md) found
a lower worst-translation middle price for reversing all signs on
one support than for a disjoint pair. Next integrate that comparison
over the actual colex law, keeping the same translation across the
two words and the carries into the high digit. Reject a candidate if it also certifies
[the small-low example](interface.md#why-the-new-low-digit-tail-is-still-insufficient)
using just its local summaries. That example has poor admission
even with the same support and sign law. It is rare on the honest
law. A useful estimate needs to distinguish those two facts.

## Research ledger

Ten researchers worked in four overlapping batches of three, three,
three and one. Each letter links to the mathematical argument and
the corresponding checker in this directory. The [decision log](../../../../../.audit/l3-routes.tsv)
also covers the combined tests and changes of direction.

| Direction | Work | Result and limit |
| --- | --- | --- |
| Direct | [a](a.md) weighted counting | Admission above .065 on the dense reached history, averaged over actual supports. No uniform mass for the certified class. |
| Earlier | [b](b.md) image and opening average | Expected number of standalone B overflows at most .4925614. It leaves the interaction with R. |
| Later | [c](c.md) matched histories | The same request, points, X₃ and perfect L3 admission can give zero or maximal L4 admission on different tapes. No uniform credit from X₃ alone. |
| Direct | [d](d.md) fixed column laws | Relabeling columns can make both sums fail. This relaxation discards shared taps. |
| Earlier | [e](e.md) paired middle digits | Standalone R overflow sum at most .478115273. No hypothesis on the distribution of low digits. |
| Later | [f](f.md) exact comparison | A hypothetical 2⁻²⁷⁵ L3 exhaustion ceiling suffices for the individual allowances given all three later hypotheses. The ceiling is unproved. |
| Direct | [g](g.md) shared rotations | All seven separate prices allow a local array with exhaustion above .99938. Its family has honest mass below 2·10⁻¹⁰. |
| Earlier | [h](h.md) eight-plane moments | Reached probability of B₀ ≥ .975 at most 5.2446·10⁻⁸. B₀ is the standalone expected overflow count at fixed history. |
| Later | [i](i.md) weighted covariance | Joint first L3 and L4 success exceeds 1/12000 on the dense replay. It does not leak at L3 and gives no general downstream credit. |
| Combined | [j](j.md) price saturation | Even jointly uniform T₂ images leave the direct price almost always above one on a relaxed L2 input. [Actual earlier readings](banks.md) exclude those families cheaply. |

The estimates are written mathematics with numerical checks.
[Routes.lean](Routes.lean) verifies the mass of the larger setup
event and several conditional implications. [The audit](../../../../../.audit/l3-routes.md)
states their premises and checks the unchanged target. No field of
Retained.Estimates was discharged. All the arguments leave the
shared setup, first passing selection, filters, norm checks,
parameters and 73,231-byte proof unchanged.

## Reproduce

Use Python 3.12.16, NumPy 2.6.0 and SciPy 1.18.1, clang++ with
C++20, and the installed Rust toolchain 1.99.1. From this directory
with that Python environment active, run the following. The two
replay outputs are rebuilt from the existing stock fixtures. Use
a fresh scratch directory. The scripts check the hashes before use.

```sh
set -eu
export RUSTUP_TOOLCHAIN=1.99.1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export TMP_REPLAY=$(mktemp -d)
mkdir "$TMP_REPLAY/0" "$TMP_REPLAY/1"
(cd ../breadth && python -B - <<'PY'
import os
from pathlib import Path
from stock import _trace, _layout
root = Path(os.environ['TMP_REPLAY'])
_trace(root / '0')
_layout(root / '1')
PY
)
for test in a i interface
do
    python -I -B "$test.py" "$TMP_REPLAY"
done
for test in b c d e f g j sparse banks paired lifts
do
    python -I -B "$test.py"
done
python -B h.py
```

The [search record](literature.tsv) gives both queries and ranked IDs
for the lead and ten assignments, with arXiv hybrid and BM25 results,
IACR Denseon and Graphify results and graph snapshot. The searches
suggested comparisons to try. For example, the [sphere comparison](https://arxiv.org/abs/1602.07995)
addresses Euclidean norms and does not supply the simultaneous
coordinate event here. No paper provides a numerical premise in
these proofs. Source-specific notes are in the individual reports.
