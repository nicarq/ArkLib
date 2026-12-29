# Original L3 verification record

Run from `research/akita-completeness/original`. The conclusions and
scope of each result are in [RESULTS](../research/akita-completeness/original/RESULTS.md).
The [decision log](l3-backward.tsv) starts this continuation after 6e60866c2.
This file records the run outputs. None of these checks supplies
a solution of Stock.Challenge.

## Source discovery

The IACR skill returned the following searches. The paper links in
[the analysis](../research/akita-completeness/original/diagnostics/balance.md)
identify the pages inspected. Search rankings motivated the tests.
No statistical estimate depends on them.

```json
{
  "method": "denseon",
  "query": "lattice proof folding completeness rejection sampling norm bounds Akita",
  "papers_in_order": [
    "2026/1983",
    "2026/721",
    "2026/2853",
    "2026/359",
    "2017/988",
    "2026/551",
    "2021/924",
    "2026/1809",
    "2025/247",
    "2026/1857",
    "2024/257",
    "2025/2239",
    "2019/1011",
    "2017/1226",
    "2024/1964"
  ]
}
```

```json
{
  "method": "bm25+denseon+graph",
  "query": "lattice proof folding completeness bounds norm infinity convolution rejection sampling",
  "papers_in_order": [
    "2024/1964",
    "2014/1027",
    "2026/2640",
    "2026/1809",
    "2022/509",
    "2024/2052",
    "2020/737",
    "2026/1790",
    "2026/1983",
    "2026/1857",
    "2024/257",
    "2025/247",
    "2017/854",
    "2019/642",
    "2026/1317",
    "2021/1664"
  ],
  "snapshot": "eb35bcb9a32a60e63f04334d13165b98e56f0b1ccc560a5e6c7896dcb0132ab2"
}
```

PDF 1964 SHA-256 `4b7bb6388d6e969366f1acf8a78a47110bd5fa1047b4da8580f4ed8cd80de5d1`.

PDF 1983 SHA-256 `f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5`.

## Research proof checks

For a clean build run `python3 -I -B check.py /tmp/akita-lean --jobs 6 --all`
with an unused destination. For the incremental run below, the scratch
directory's `checked` points to the earlier complete build. The following
driver ran from the original directory with `python3 -I -B`. It compares
the prepared sources, builds the changed leaf and checks the statement.
A separate copy appends print commands within the namespace to inspect
the private proofs. The dependency sweep uses the actual rebuilt module.

```python
from pathlib import Path
import sys
import os
import subprocess
import json
import shutil
sys.path.insert(0,str(Path.cwd()))
import check
w=Path(__file__).resolve().parent
d=w/'checked/lean'
assert (w/'checked/original.json').is_file()
final=w/'final'
final.mkdir()
lean=Path(check.output(["elan","which","lean"],check.ARK))
pkgs=check.ARK/'.lake/packages'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[final,d,*pkgs.glob('*/.lake/build/lib/lean')])),LEAN_NUM_THREADS="2",LEAN_SYSROOT=str(lean.parents[1]),PATH=str(lean.parent)+os.pathsep+os.environ["PATH"])
verify=w/'prepared'
verify.mkdir()
delta=[]
for module in check.LOCAL:
    path=Path(check.source(module))
    check.prepare_local(module,verify)
    if (verify/path).read_bytes()!=(d/path).read_bytes():delta.append(module)
print('changed local inputs', delta, flush=True)
assert delta==['OverflowLaw'],delta
assert not any('OverflowLaw' in v for v in check.LOCAL.values())
shutil.copyfile(verify/'OverflowLaw.lean',final/'OverflowLaw.lean')
check.build(lean,final,env,{'OverflowLaw':[]},1)
check.compare(lean,final,env,check.frozen(),None)
audit=final/'Scope.lean'
audit.write_text((final/'OverflowLaw.lean').read_text().split('end Overflow\n')[0]+''.join('#print axioms '+x+'\n' for x in ['saving_le','optimal_saving','zero_of_saving','response_iff_gate','response_forced','forced_mass','forced_prefix','response_le_shift','response_of_shift','challenge_of_response'])+'end Overflow\nend AkitaOriginal.Stock\n')
subprocess.run([lean,'-j2','-DwarningAsError=true',str(audit)],env=env,cwd=final,check=True)
report=final/'original.json'
sweep=check.ARK/'.lake/build/bin/axiomsweep'
subprocess.run([sweep,*[s for target in check.LOCAL for s in ('--root',target)],'--check','--out',report],cwd=final,env=env,check=True)
data=json.loads(report.read_text())
assert {r['module'] for r in data['declarations']}==set(check.LOCAL)
assert any(r['module']=='OverflowLaw' and 'firstThree_predicted' in str(r) for r in data['declarations'])
print(len(check.LOCAL),'modules',data['declarationCount'],'declarations')
```

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs ['OverflowLaw']
Built 1 modules
The target is open. Comparator controls passed.
'_private.Scope.0.AkitaOriginal.Stock.Overflow.saving_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.optimal_saving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.zero_of_saving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_iff_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.forced_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.forced_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_le_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_of_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AkitaOriginal.Stock.Overflow.challenge_of_response' depends on axioms: [propext, Classical.choice, Quot.sound]
axiomsweep: 2775 declarations across 124 modules under #[Influence, Readout, Roots, Correction, MaskPacking, MiddleTail, Avoidance, PrefixRatio, Shear, AxisAverage, StockSource, StockFold, ColumnLayout, CellOrigin, StockSampler, Challenge, First, StockPayload, Initial, SignedLag, Retry, Adapted, Replica, Marginals, Normalized, Omission, PairedRotation, PairedTilt, Principal, Radial, Bernstein, Quadratic, Shift, Prefix, Cubic, Fourth, Moments, Exceptional, Uniform, EarlyRows, EarlyCells, EarlyColex, EarlyRoot, EarlyFold, EarlyPack, EarlyTail, EarlyAdmission, EarlyNative, EarlyStock, OutputLaw, EndpointLaw, DrawLaw, FourDrawLaw, ShortProductLaw, SplitMomentLaw, SevenLaw, RetainedLaw, PolicyLaw, LedgerLaw, RetainedBudget, OverflowLaw, SurvivalLaw, ThirdDeficitLaw, ThirdFloorLaw, ProductFloorLaw, CoupledFloorLaw, TwoTailLaw, ActivityLaw, ThresholdLaw, MomentLaw, MatchLaw, JointLaw, OrderLaw, StockBudget, TierBudget, ExactShell, CandidatePool, PoolBijection, PoolBridge, RootTable, StockRounded, PoolMasks, PoolPrices, ShellCyclo, ShellPacking, ShellArcs, ShellRows, ShellMoments, ShellCharge, ShellAverage, ShellSplit, ShellBlocks, ShellSchedule, ShellProfile, ShellBand, ShellReps, ShellCheck, ShellGrid, ShellTruth, ShellPoint, ShellGeom, ShellRadius, ShellPrice, ShellChord, ShellAngle, ShellGap, ShellBins, ShellPairs, ShellSum, ShellRealize, ShellAnnulus, PoolTransfer, PoolMean, PoolEnergy, PoolAdmission, ShellData, ShellChecks, ShellBound, PoolSupport, PoolDigits, PoolSecant, PoolTail, PoolFourth, Zero]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2775 declarations
```

Checked source SHA-256 for `OverflowLaw.lean` is `c8c5878c3293a723ef3d436962ee4ab61a3710842df3ce78575c7e33efbdd66e`.

## Repository validation

The end of `./scripts/validate.sh --axioms` at the ArkLib root reads as follows.

```text
✓ Axiom sweep executable fixture matrix passed.

# Checking that no declaration depends on sorry or a non-standard axiom
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).

All requested validation checks passed.
```

## Replays

The arithmetic checks ran in two groups. Each group used a separate output directory.

```text
ok retained 00-retained
checked retained
ok uniform_images 00-dense
ok physical_traces 00-physical
checked physical_traces
ok uniform_images 01-dense_law
checked uniform_images
ok shared_images 00-shared
checked shared_images
ok direct_rotations 00-direct
ok direct_rotations 01-rotation
ok direct_rotations 02-overlap
checked direct_rotations
Passed arithmetic and fixture checks. The response bound remains open.
```

```text
ok grouped_shortfall 00-balance
ok grouped_shortfall 01-balance_bound
ok grouped_shortfall 02-forced
ok grouped_shortfall 03-image_budget
checked grouped_shortfall
Passed arithmetic and fixture checks. The response bound remains open.
```

The cutoff comparison used `python3 -B diagnostics/balance_bound.py --compare`.

```text
L0 range -1 2
L1 range -36 36
L2 range -162 160
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
joint images 300 third 19cbbb0cee24775daa1efcc1c2a0b6a95af29b7282df1f556f51890311e377f8
positive frequencies retained 20
limit 6 lower score x10^9 36072019
balance enclosure x10^9 52044835 52129284
bare enclosure x10^9 6884952851 6885037301
grouped admission lower bound exceeds .036
limit 4 lower score x10^9 12903515
balance enclosure x10^9 5233261 5317711
bare enclosure x10^9 6884952851 6885037301
limit 5 lower score x10^9 26554452
balance enclosure x10^9 18514738 18599188
bare enclosure x10^9 6884952851 6885037301
limit 7 lower score x10^9 22314895
balance enclosure x10^9 122237992 122322442
bare enclosure x10^9 6884952851 6885037301
limit 8 lower score x10^9 -39685765
balance enclosure x10^9 247464406 247548855
bare enclosure x10^9 6884952851 6885037301
```

The partial setup and rank-dependent calculations gave these results.

```text
3 rows, per column 6069456225/140737488355328 columns needed 23188
4 rows, per column 422059971877/281474976710656 columns needed 667
5 rows, per column 3369468808681/281474976710656 columns needed 84
suffix lower bound 70758844982301/70368744177664
L0 range -1 2
L1 range -36 36
L2 range -162 160
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
constrained products 60 free 240 third 37d4e73adc3658de86552e3b892b7be914672028f39a318ba8b1b2fdea085d1a
```

```text
image exception in units 2^-136, ceiling millionths 54932
rank 128 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 455081 296675 278171 274843 90934
rank 120 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 656958 405086 373678 369954 129561
rank 112 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 928973 541863 496334 490899 178959
rank 104 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 1298039 727844 663192 655621 242712
rank 97 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 1717564 948740 866383 857479 315120
rank 96 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 1786119 985662 900665 892540 326995
rank 95 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 1856627 1023849 938620 929929 339133
rank 94 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 1929426 1063586 977952 968859 351839
rank 93 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 2003808 1104177 1019306 1009991 364548
rank 88 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 2412781 1343434 1257969 1248255 437706
rank 64 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 5340317 3596042 3462134 3445042 1313208
rank 32 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 11316535 10102611 9929556 9907501 4938609
rank 0 ceilings x10^6 (order, allocation, bins 256, bins 1024, small opening) 14071618 14071618 14071618 14071618 7554383
dense suffix 6022523061/64000000000 shift score floor x10^6 27772
```

## Review scope

The comment review covered code additions since 6e60866c2 and the
subsequent changes to image_budget.py. It found no comments or lint
suppressions to remove. The trail reviewer inspected the saved terminal
logs, source and commits. A complete conversation transcript was
unavailable to that reviewer. The final Lean change makes all nine
new theorems private. No protocol source, parameter or challenge
statement changed.
