# Broad comparison of L3 completeness arguments

**Unrestricted L3 remains open.** Ten research agents tested 220 candidate
arguments, algorithms and controls in four batches of 3, 3, 3 and 1.
[The ledger](ledger.tsv) records the statistic, result and outstanding
obligation. The [experiment design](design.md) fixes the two reduced
laws. The separate [stock calculations](stock.md) use the original
folds on two inputs. No new hypothesis of [Retained.Estimates](../../RetainedBudget.lean)
has been discharged.

## What changed the decision

* **Counting good sign assignments** looked promising on small arrays.
  On 1,756 reduced histories a conflict graph gave a charge numerator of
  64128 against 60952 exactly. At the original size, a starting sign
  assignment in that construction covers less than 2⁻³⁵⁵ or 2⁻³⁴² of
  the sign cube on the two replays, uniformly over supports.
  [Width and incidence](transfer.md) explain why. Implicit unions and
  simultaneous cancellations are still candidates.
* **Binary observations** have an exact limitation. Any nonnegative
  statistic of at most 4096 independent admission bits that covers
  shortfall on the whole proposal grid needs earlier mass below 2⁻⁹⁶
  through 3% admission to pay the fresh budget. The shortfall itself
  vanishes there. [Probe comparison](probes.md) proves this restriction
  without a rank assumption. It does not estimate that mass.
* **Joint information** mattered more than changing the optimizer.
  On the reduced history law all six pair tables permit a worst-case
  numerator of 8362 over 65536. Keep setup and attainable tuples and
  the exact worst case falls to 7630, still above 7619. Two extra
  statistics fitted to this gap fail in 24 of 27 other groupings.
  [Matching histograms and dual bounds](pairs.md) separate information
  loss from inequality slack.
* **Downstream costs** matter even when retry exhaustion is small.
  The test continuation gives total loss .474523 against .535231
  under the blanket cap price. A capacity correction gives .494482
  on that same diagnostic. [The calculation](i.md) uses continuation
  information unavailable so far for actual L4–L6. It grants no credit
  in the stock ledger.

No one method wins all four tests. Some of the sharpest bounds need
the same information as an exact count. A failure to certify admission
gives no upper bound on actual admission.

## What to pursue in parallel

Use the [unchanged experiment](../../Challenge.lean) and compare three
independent questions next. A new bound must say how to compute the
required information without enumerating the full history space.

1. **Can response information certify enough passing masks?** Compare
   simultaneous cancellations with upper bounds on the union of violations.
   On the dense replay, the conditional tree still costs 2.401237009
   at one support. Three alternative splits by farthest pairs at that
   support also cost above 2.4. Improving an already vacuous sum is
   insufficient. A useful milestone is an upper bound below .975 for
   rejection after integrating the true support law on that output.
   It must then cover an earlier class of quantifiable mass.
2. **Which earlier constraints make costly outputs impossible?** Work
   conditional on a coarse observable of the setup and folds. Use
   actual packed response equations to prove which tuples of admission
   masses are possible. Compare the price range given those constraints
   against the range after adding joint information near the cutoff.
   Use the rank-free row-span check in [partitions.py](partitions.py)
   wherever the allowed support is finite and known. Drop an extra
   statistic if its expectation already needs the unknown tail itself.
3. **Is continuation credit measurable cheaply?** Test i19 on genuine
   admitted outputs by bounding two moments of downstream success and
   its product with admission. A gain requires a proved lower bound on
   credit specifically where selection exceeds the cap. Retain all of
   L4–L6 unless the original selected cost is bounded in full. A
   diagnostic continuation provides no such bound.

Compare all three to the earlier [per-output upper price](../six/README.md).
That remains a control. A first useful uniform numerical bound on
actual exhaustion would measure progress even before the final budget
is met. The [existing general numerical saving](../direct_baseline.md)
is negligible. The fresh sufficient target stays

    firstThree f r shortfall ≤ 2.5792 / 2^136
    shortfall = (1 − 40 p₃)₊.

Here p₃ integrates the original support **and** sign law at each
realized output. [Stock.third_output](../../OutputLaw.lean) compares
fresh and reached means for positive tests, with factor .992.
[Retained.third_bound](../../RetainedBudget.lean) then pays for
first-passing amplification and exhaustion. This keeps the remaining
fields in [challenge_of_estimates](../../RetainedBudget.lean).
Neither this route nor the [graph route](../../RESULTS.md) is closed.

## How to read the ledger

| Batch | Family | Comparison |
| --- | --- | --- |
| 1 | [a](a.md) | Explicit sets of passing signs |
| 1 | [b](b.md) | Overlap and first violations |
| 1 | [c](c.md) | Analytic tail bounds |
| 2 | [d](d.md) | Exact inference and its cost |
| 2 | [e](e.md) | Joint sign law and symmetry |
| 2 | [f](f.md) | Earlier response, digits and carries |
| 3 | [g](g.md) | Shortfall and retry tests |
| 3 | [h](h.md) | Shared setup and selection |
| 3 | [i](i.md) | Credit for actual continuation structure in a test law |
| 4 | [j](j.md) | Joint information across mask groups |

There are 165 bounds, 40 exact calculations or controls, 13 failed
premises and two diagnostics. These labels refer to the indicated
test. None is a count of Lean theorems. In particular b12, e21 and
e22 overstate admission on 836, 815 and 482 histories in the
[second experiment](transfer.tsv).

I compared the 220 records with the 180 earlier assignments in
[explorations](../explorations/methods.tsv), [survivors](../survivors/methods.tsv),
[movements](../movements/methods.tsv), [planes](../planes/methods.tsv),
[prefixes](../prefixes/methods.tsv) and [six](../six/methods.tsv).
[The overlap index](overlap.tsv) groups 87 current records under
24 recurring ideas, with some methods using several ideas. Read each
group together when choosing follow-up work. It distinguishes, for
example, the same inclusion-exclusion update in b14 and d12 from
different ways of measuring its cost. The gross total includes rejected
premises, exact controls and variants. Mathematical independence of the
other entries is not asserted. No tuning runs or additional sign
partitions are included in 220.

## Literature search

[Queries and ranked paper IDs](literature.tsv) record the local arXiv
hybrid and BM25 searches and IACR Denseon and Graphify searches for
all ten families. Abstracts served as ideas for tests, including
[partial colorings](https://arxiv.org/abs/1409.2913) for a20 and
[intersection information](https://arxiv.org/abs/2505.12243) for b03.
The [polytope sampler paper](https://eprint.iacr.org/2024/411.pdf#page=1)
prompted testing the geometry of the fixed acceptance region.
[The Graphify result on abort and conditional output, Lemma 4](https://eprint.iacr.org/2024/265.pdf#page=9)
motivated keeping both costs visible. Its experiment is different.
The frozen local evidence is page 9 of paper 2024/265 at the snapshot
in the start Graphify row. No independence, numerical bound or
cryptographic assumption from these sources is imported into the proof.

## Reproduce

Use Python 3.12 with assertions enabled and clang++ with C++20 in this
directory. The runs used Python 3.12.16. Floating optimizers may break
ties differently. Exact checks must pass independently of which proposal
is returned.

```sh
python3.12 -m venv /tmp/akita-breadth-env
. /tmp/akita-breadth-env/bin/activate
python -m pip install numpy==2.6.0 scipy==1.18.1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python -B exact.py
python -B screen.py > /tmp/akita-ledger.tsv
cmp ledger.tsv /tmp/akita-ledger.tsv
python -B pairs.py > /tmp/akita-pairs.tsv
cmp pairs.tsv /tmp/akita-pairs.tsv
python -B partitions.py > /tmp/akita-partitions.tsv
cmp partitions.tsv /tmp/akita-partitions.tsv
python -B probes.py > /tmp/akita-probes.tsv
cmp probes.tsv /tmp/akita-probes.tsv
python -I -B stock.py
```

[Cross-check commands](transfer.md#reproduction) run a–e on every
passing history. [Audit](../../../../../.audit/l3-breadth.md) records
the Lean checks for [Slabs](Slabs.lean) and [Probes](Probes.lean).
The source definitions, nonce policy, setup, challenge filter, norm
caps and 73,231-byte proof are unchanged.
