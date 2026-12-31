# Six-site comparison under the original draws

Starting revision `c9418c077` on `akita-offset-completeness`.
[Decision log](l3-six.tsv) and [research ledger](../research/akita-completeness/original/diagnostics/six/README.md).
The ten research assignments used 3, 3, 3 and 1 workers. The
[search record](../research/akita-completeness/original/diagnostics/six/discovery.tsv)
contains discovery leads only. No external theorem is inferred from a search hit.

## Scope

* Rows 3 through 6 record the four research batches. The first and dense
  prices condition on two specific **earlier histories**. The bound in
  row 5 for the first history improves on row 3. Row 8 removes the support
  restriction for the dense history. Row 5 also gives a different
  earlier history with large price for every L2 proposal. Its offsets
  differ from the dense replay. It is among the exceptions in row 6.
* Row 9 integrates the full low cell through a two-rotation count. The
  exceptional probability is on the original earlier measure. The limit of
  three bad cells per group does not guarantee a donor in every source.
  The conditional prices in row 11 need the coverage and offset hypotheses
  in [prices.md](../research/akita-completeness/original/diagnostics/six/prices.md).
* Row 10 rules out absorbing the full one-trial direct or convex price
  into the budget. This floor uses a different input from the dense example
  and includes earlier mass. The Python check now uses .9999 as in Lean.
  The rank-one construction and the donor argument are written proofs.
* Row 12 preserves the nonlinear shortfall on each realized output. A
  comparison of 128 fresh draws at each history illustrates the choice.
  This sample supplies no probability guarantee. The rare upper tail of
  the sum of 512 direct prices on the actual joint law remains unbounded
  at the required scale. No field of Retained.Estimates was discharged.
  The protocol, downstream assumptions and proof length are unchanged.

## Verification

Two fresh builds of the replay fixtures produced identical logs using
Python 3.12 and NumPy 2.6.0. Run the commands in the research ledger
from the diagnostics directory. The replay runs the ten reviewed Python
blocks and the additional checks. Its stdout and stderr are combined in
the digest below. With SciPy 1.18.1 the optional coefficient generator
reproduced the checked weights byte for byte. The frequency comparison
recomputed its bounds using integer arithmetic. The independent arithmetic
checker consumes plain integers, including in the optional comparison.
The first attempt to call this checker directly from the optimizer used
NumPy coefficients and raised an overflow exception. Conversion to Python
integers fixed it. The saved weight file was unaffected.

The ArkLib command `./scripts/validate.sh --axioms` passed for 28,354
declarations in 1,506 modules. For the separate original experiment,
prepared local sources matched the cached original build byte for byte.
OverflowLaw and EntropyLaw were rebuilt. Comparator controls passed with
the target open. All six frozen digests matched. The original sweep
passed for 2,854 declarations in 125 modules, with 147 separate entropy
scope reports. See [original checks](../research/akita-completeness/original/RESULTS.md#reproduce-the-checks)
for a full build from scratch. The private diagnostic is outside that
sweep. From the original directory with that build's lean directory
and dependencies on LEAN_PATH, run

    lean -j2 -DautoImplicit=false -DwarningAsError=true diagnostics/SixSite.lean

All six reports allow only propext, Classical.choice and Quot.sound.
The private lemmas verify weighted Jensen, selected transfer for both
costs, the two conditional lower-bound steps and the implication from
a realized certificate to the original third field. Numerical premises
and their applicability to the stock words are separate. This run reused
the unchanged direct tables checked in [the baseline](l3-baseline.md).

| Artifact | SHA-256 |
| --- | --- |
| Combined replay output | 5180fb960cb559f1770c0eb0ece225c55bc117d8a0f74577ee3a3e1d575a468d |
| Frequency comparison | 955744a267afbf1c2095f2d741f843fe22a3c485f0e76f9d4f387cd1b0e3d10a |
| six/weights.txt | 6d2180cafb81cb1cb135c529a258a9def4871b8ccc236c19fd96306700ca1b87 |
| Lean reports | 5953a5c6581d588e1137bf9a38d9834bf1ae7c8050c35c5df2bda8c0d3537c5c |
| direct11.txt | 49afcfae299c23d8ea760cfcb51657d8e865a0f028813909f105bd8bbb132dfa |
| direct12.txt | 3c217ce875b5511fb27ed53de03593e18a2288de955d63c472c24161316b3c57 |

The local run kept verified.log, repeat.log, compare.log, validate.log,
SixSite.log and audit/log under /tmp/l3six. The checks can be regenerated
without these logs. Mathematical reviews covered the two integrations,
donors, column prices and the first-moment floor. The comment review
reported no findings.

## Evidence index after review

The TSV uses one primary pointer per row. The following files supply
the other claims on rows with several checks. Paths are relative to
[the six-site directory](../research/akita-completeness/original/diagnostics/six/README.md).

| TSV row | Additional evidence |
| ---: | --- |
| 3 | [02.md](../research/akita-completeness/original/diagnostics/six/02.md) and [03.md](../research/akita-completeness/original/diagnostics/six/03.md) give the first history's periodic and high bounds. |
| 4 | [05.md](../research/akita-completeness/original/diagnostics/six/05.md) covers the 240 pairings. [06.md](../research/akita-completeness/original/diagnostics/six/06.md) proves the tied-state bound. |
| 5 | [08.md](../research/akita-completeness/original/diagnostics/six/08.md) proves saturation. [09.md](../research/akita-completeness/original/diagnostics/six/09.md) checks the improved first price. |
| 11 | [Reproduction](../research/akita-completeness/original/diagnostics/six/README.md#research-ledger-and-reproduction) records the six frequency checks in compare.log. [floor.py](../research/akita-completeness/original/diagnostics/six/floor.py) checks the .9999 premise from [floor.md](../research/akita-completeness/original/diagnostics/six/floor.md). |

The additional [retained replay](../research/akita-completeness/original/diagnostics/retained.py)
checked the reduced shared-setup experiment and the original allocation
of 10481719/40960 in units of 2⁻¹³⁶. Its stdout digest was
`1522f9d7add55f0e48fa36c18379e793264dab297c077eee9701d8ee24b99f39`.
