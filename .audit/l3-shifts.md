# L3 shift checks after 85aa458d6

The mathematical scope, the two inequalities and their remaining hypothesis
are in [the result index](../research/akita-completeness/original/RESULTS.md).
All commands except the ArkLib validation run from
`research/akita-completeness/original`. The files below record the run
at 073784702. No protocol or comparator input changed.

## Discovery and numerical choices

The [lower bound](../research/akita-completeness/original/diagnostics/shifts.md)
was found by changing the repeated digits of the earlier replay into
seeded independent letters outside plane two. Pilot searches used
floating-point Gram calculations and truncated distributions. I also
tried restricting the alphabet to subsets including {−8,0}, {−8,7}
and {−8,−4,0,4}. The binary mixture had too few eligible columns.
The two extreme letters reduced the mean shift energy. The four-letter
mixture increased variation. I retained the original seed 15 search
with the full alphabet for certification. No pilot approximation is
used as a bound. The exact search varies the number of columns and the
slope and computes all inclusion rates under the actual colex law.

The following pilot output records requested and available column
counts, then rounded energy mean and the two standard deviation
estimates, all per coordinate. The last two estimates used the
trial inclusion rate 31/126 and its square, replaced by exact count
bounds for the proof. The variants substituted a uniform seeded
choice from the listed arrays in the same order as the fixture.
For the rare mixture use seven copies of −8 and one zero. For
nozero use −8 to −4 and 4 to 7. For scaled use the even digits.
These scratch trials did not check surjectivity for the variants.

```text
binary 25 24 5700 1914 755
binary 30 24 5700 1914 755
binary 34 24 5700 1914 755
rare 25 14 8917 2793 1038
rare 30 14 8917 2793 1038
rare 34 14 8917 2793 1038
extreme 25 25 2277 178 129
extreme 30 30 2234 170 131
extreme 34 34 2193 162 114
nozero 25 25 3335 128 150
nozero 30 30 3309 123 152
nozero 34 34 3288 117 149
quart 25 25 3757 559 400
quart 30 30 3729 550 401
quart 34 34 3708 541 400
scaled 25 25 3201 172 213
scaled 30 30 3179 166 211
scaled 34 34 3163 163 210
```

For the upper bound, using the energy measured at one replay cannot
justify a claim about all completions. I first tried bounding the
hidden perturbation separately at each site. The absolute-sum and
divisibility constraints and the opening support give a sharper
deterministic calculation. The [integer check](../research/akita-completeness/original/diagnostics/shift_budget.py)
tests these caps over eight-column groups, varying the number of lost
directions. It also exercises the optimal saving upper bound and
fractional weights on reduced examples through the two scripts.
Only the conditional response profile of the prescribed mask is covered
by the physical calculation. The raw price still fails on earlier dense
examples. The proposed sign-class linear program for the uncovered set
is a recommendation, without a numerical bound on that set.

## Replay

Use a new output path for the command in [RESULTS](../research/akita-completeness/original/RESULTS.md).
The seven sections below include the scalar table regeneration.
The separate optional cutoff search in that file was not needed here.
Both Ruff check and format check passed on the three shift scripts.

```text
ok grouped_shortfall 00-balance
ok signed_shifts 00-shift_replay
ok grouped_shortfall 01-balance_bound
ok grouped_shortfall 02-forced
ok grouped_shortfall 03-image_budget
checked grouped_shortfall
ok signed_shifts 01-shift_budget
checked signed_shifts
ok physical_traces 00-physical
checked physical_traces
ok uniform_images 00-dense
ok shared_images 00-shared
checked shared_images
ok retained 00-retained
checked retained
ok uniform_images 01-dense_law
checked uniform_images
ok direct_rotations 00-direct
ok direct_rotations 01-rotation
ok direct_rotations 02-overlap
checked direct_rotations
Passed arithmetic and fixture checks. The response bound remains open.

reduced 576 136 4352/3 1504
L0 range -1 2
L1 range -36 36
L2 range -117 121
directions 2710 28 81
defect 0 sum and peak in tenths 2704 256
defect 64 sum and peak in tenths 4846 427
defect 72 sum and peak in tenths 5224 454
columns 33 baseline up, millionths 472063 saving up, millionths {49: 50288, 53: 35516, 56: 33543, 59: 35549, 63: 52219}
columns 34 baseline up, millionths 486368 saving up, millionths {49: 23547, 53: 15146, 56: 14523, 59: 16037, 63: 26495}
columns 35 baseline up, millionths 500673 saving up, millionths {49: 9238, 53: 7548, 56: 8313, 59: 9258, 63: 13054}
L0 range -1 2
L1 range -36 36
L2 range -117 121
remaining mean upper, billionths 10023398
fixed 115 free 185
chosen [274, 276, 283, 286, 302, 334, 340, 341, 344, 359, 362, 363, 366, 370, 373, 374, 375, 377, 386, 387, 393, 404, 411, 421, 430, 442, 458, 462, 478, 485, 488, 500, 501, 510] third 7ee63b9e189c0d74619cef07bbbeb62a27190798466bcc9689c59fc850ffdf30

reduced controls passed
5 0 [17550, 25800, 25850]
4 0 [23750, 31150, 31200]
5 64 [12900, 20650, 20700]
5 96 [10600, 18050, 18100]
5 128 [8350, 15500, 15550]
5 160 [6050, 12950, 13000]
5 192 [3800, 10400, 10450]
4 96 [16950, 23450, 23500]
5 256 [None, 5300, 5350]
5 640 [None, None, None]

```

## Lean

For a new build use `python3 -I -B check.py /tmp/akita-full --jobs 6 --all`
with an unused path. This run reused the prior full build after checking
all prepared local inputs. Run the following driver with `python3 -I -B`
from the original directory, placing it in a fresh scratch directory
with a `checked` link to the full build. The recorded run compared
against a **pre-change** build. To repeat against a fresh build of the
current sources, change the single delta assertion in this historical
driver to `assert delta == [], delta`. The temporary Scope module
prints private dependencies. The rebuilt module itself was used for
the comparator and sweep. The numeric estimates and affine geometry
remain external to Lean.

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
audit.write_text((final/'OverflowLaw.lean').read_text().split('end Overflow\n')[0]+''.join('#print axioms '+x+'\n' for x in ['sum_mean','saving_moment','moment_cost','exact_shift_eq','shift_excess','equation_one_of_excess','equation_one_remainder','response_of_exact','response_le_shift','response_of_shift','challenge_of_response'])+'end Overflow\nend AkitaOriginal.Stock\n')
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
'_private.Scope.0.AkitaOriginal.Stock.Overflow.sum_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.saving_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.moment_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.exact_shift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.shift_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_one_of_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_one_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_of_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_le_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_of_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AkitaOriginal.Stock.Overflow.challenge_of_response' depends on axioms: [propext, Classical.choice, Quot.sound]
axiomsweep: 2784 declarations across 124 modules under #[Influence, Readout, Roots, Correction, MaskPacking, MiddleTail, Avoidance, PrefixRatio, Shear, AxisAverage, StockSource, StockFold, ColumnLayout, CellOrigin, StockSampler, Challenge, First, StockPayload, Initial, SignedLag, Retry, Adapted, Replica, Marginals, Normalized, Omission, PairedRotation, PairedTilt, Principal, Radial, Bernstein, Quadratic, Shift, Prefix, Cubic, Fourth, Moments, Exceptional, Uniform, EarlyRows, EarlyCells, EarlyColex, EarlyRoot, EarlyFold, EarlyPack, EarlyTail, EarlyAdmission, EarlyNative, EarlyStock, OutputLaw, EndpointLaw, DrawLaw, FourDrawLaw, ShortProductLaw, SplitMomentLaw, SevenLaw, RetainedLaw, PolicyLaw, LedgerLaw, RetainedBudget, OverflowLaw, SurvivalLaw, ThirdDeficitLaw, ThirdFloorLaw, ProductFloorLaw, CoupledFloorLaw, TwoTailLaw, ActivityLaw, ThresholdLaw, MomentLaw, MatchLaw, JointLaw, OrderLaw, StockBudget, TierBudget, ExactShell, CandidatePool, PoolBijection, PoolBridge, RootTable, StockRounded, PoolMasks, PoolPrices, ShellCyclo, ShellPacking, ShellArcs, ShellRows, ShellMoments, ShellCharge, ShellAverage, ShellSplit, ShellBlocks, ShellSchedule, ShellProfile, ShellBand, ShellReps, ShellCheck, ShellGrid, ShellTruth, ShellPoint, ShellGeom, ShellRadius, ShellPrice, ShellChord, ShellAngle, ShellGap, ShellBins, ShellPairs, ShellSum, ShellRealize, ShellAnnulus, PoolTransfer, PoolMean, PoolEnergy, PoolAdmission, ShellData, ShellChecks, ShellBound, PoolSupport, PoolDigits, PoolSecant, PoolTail, PoolFourth, Zero]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: wrote report to <scratch>/final/original.json
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2784 declarations
```

The fork root command `./scripts/validate.sh --axioms` checked ArkLib
separately. It does not include the standalone research modules.

```text
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).

All requested validation checks passed.
```

The comment reviewer covered all eight source, replay and note files
against 85aa458d6. No added comments or suppressions were flagged.

Ruff commands from the original directory were
`ruff check diagnostics/shift*.py` and
`ruff format --check diagnostics/shift*.py`.

```text
ruff 0.17.8
All checks passed!
3 files already formatted
```

The comment review returned the following report.

> Reviewed all eight scoped files against `85aa458d6`. No added code
> comments, lint suppressions, or commented-out code. Zero deletions,
> `MUST KILL` flags, or `HOLD` items. Markdown prose and the unchanged
> `replay.py` docstring were excluded. No files edited.

## Trail review and rerun

The reviewer read the saved evidence and Git history without the full
conversation. The report identified the description of 45,167 in
row 46, the fresh-build delta assertion, and the missing lint and
comment review records. The log correction preserves the original row.
45,167 bounds the sum of the response, opening and bit energies in
a column. The scripts use this upper bound throughout.

For the zero-delta rerun I combined the prior checked dependencies
with the rebuilt OverflowLaw source and artifacts, then ran the
driver with the fresh-input assertion. This was an incremental check.
The earlier modules were reused.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs []
Built 1 modules
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2784 declarations
```
