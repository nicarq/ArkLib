# Charging the size of a miss

Keep the direct [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), all six radix-eight slots, labels, sharing, proposals, stops and first successes. Fix the admitted input and ordinary query before the [ideal setup](../../historymass/README.md#experiment). Write $H_3$ for reaching L3 and exhausting its 4,096 attempts.

These bounds apply to every such request. The full upper bound of .004 is **open**. We give three ways to state what remains. Each can be used on its own. The [fractional charge](proposal.md) improves the earlier test on a single proposal. The two tests below use the conditional mean over one proposal at a reached prefix. No conditioning on a successful attempt enters their averages.

## Two means on the original reached law

Use the [response moment](../separate/prices.md#two-measured-quantities) $\mu$ and [remaining score](../bridge/README.md#what-to-measure) R. Both are functions of the exact history up to the raw L2 proposal. The 102 remaining images have their signs, references and physical multiplicities. Use integrals over the actual selected L0 and L1 prefixes reaching this step, with no renormalization. Choose **one row** of the [table](weighted.log) before integration. It suffices that
$$
 \int \mu + h\int(R-s)_+ \le L .
$$

| Cutoff s | Multiplier h | Sufficient L |
|---:|---:|---:|
| 0 | 3.296236 | .003122458 |
| .100 | 2.239577 | .002025728 |
| .150 | 1.683970 | .001637891 |
| .200 | 1.487439 | .001327838 |
| .250 | 1.274120 | .001043485 |
| .300 | 1.161306 | .000795694 |
| .400 | .723239 | .000470359 |
| .500 | .527847 | .000213719 |
| .600 | .266523 | .000082268 |

One can restrict both integrals to any set of reached prefixes. The conclusion then bounds exhaustion **on that set**. To bound exhaustion everywhere one can instead add the mass of the omitted prefixes to the probability estimate in [the proof](history.md#one-line-and-two-means). This distinction matters when importing a mean with its own discarded mass.

## Simultaneous tests on a history

For each of five programs in [direct.log](direct.log) take the union of all tests in that program with a positive entry. A test compares both R and $\mu$ to ceilings on the **same** history. For example, these rows belong to the first program.

| R at most | $\mu$ at most |
|---:|---:|
| −.100 | .010985120 |
| .000 | .006638813 |
| .100 | .004140861 |
| .200 | .002629630 |
| .300 | .001708786 |
| .400 | .001119187 |

The probability of $H_3$ **and** membership in this union is at most .004. The [full inequality](history.md#one-program-and-many-lines) gives an integral with continuous charges for histories outside the displayed tests. It would suffice to bound that remaining integral by .002757561 for the first program.

## Checks

Run `bash pooledcost/check.sh --kernel` at the [research root](../../README.md). [weighted.py](weighted.py), [direct.py](direct.py) and [fractional.py](fractional.py) use rational bounds, including for the polynomial minima, fees and integer thresholds. [HistoryEnvelope](../pool/modules/HistoryEnvelope.lean) and [FractionalPrice](../pool/modules/FractionalPrice.lean) prove the indicated finite inequalities given their hypotheses. The numerical tables, filtering of histories and application to the honest experiment are written and computational arguments outside Lean.
