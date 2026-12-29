# Fractional L3 tests after 643767c10

The [argument and limitations](../research/akita-completeness/original/diagnostics/fractional.md)
correspond to 0e2d93246 on akita-offset-completeness. The
[decision log](l3-backward.tsv) continues at 09:36:35 UTC. All code
commands below run from `research/akita-completeness/original` except
the repository validation. Use previously unused output directories.

## How the comparison was selected

I tested the paired maximum on the dense request by varying the
locations and signs of the 31 taps of L2 mask 25. The retained
candidate uses NumPy default_rng(0), takes 16 different indices below
110 in sorted order, alternates +1 and −1, then adds +1 on 110 through
124. The committed driver uses the resulting word, independent of
NumPy. The search used a fast floating-point response calculation.
I checked the resulting word by physical replay including the lift.
The replayed L2 coefficient range and third digest appear below.

One scratch evaluator used a binary with the cutoff fixed at six.
The zero-frequency mass check failed at the next cutoff. I discarded
that run and rebuilt the evaluator. Every cutoff in the committed
certificate checks the zero-frequency mass. The proof uses the
integer Fourier enclosures on the grid, without the pilot estimates.

An independent pilot used 8,192 mask halves from Python Random(231),
a floating-point negacyclic FFT and Gaussian suffix tails. Thresholds
7,900 and 550 round the first half's promising choices near 7,868
and 551. I retained the natural predicted-count cutoff one, and
compared a ramp to it. The final response test instead uses seeded
physical samples, integer shifts and the grid histogram. It is still
a diagnostic. Neither pilot data nor Monte Carlo error bars are used
as proof. The following pilot rows show the two threshold choices.

```text
2 7868.297897338867 0.05622617169630496 0.04610206898939864
3 551.0 0.07422287447161068 0.06577860529727335
```

## Replays and controls

```sh
python3 -B replay.py /tmp/akita-frac-recheck --jobs 3 --section fractional \
  --section response_test --section grouped_shortfall --section signed_shifts \
  --section retained --section uniform_images
python3 -B replay.py /tmp/akita-frac-event --section event_test
```

```text
ok grouped_shortfall 00-balance
ok grouped_shortfall 01-balance_bound
ok grouped_shortfall 02-forced
ok response_test 00-response_test
checked response_test
ok grouped_shortfall 03-image_budget
checked grouped_shortfall
ok retained 00-retained
checked retained
ok uniform_images 00-dense
ok uniform_images 01-dense_law
checked uniform_images
ok signed_shifts 00-shift_replay
ok signed_shifts 01-shift_budget
checked signed_shifts
ok fractional 00-fractional
checked fractional
Passed arithmetic and fixture checks. The response bound remains open.
ok event_test 00-event_test
checked event_test
Passed arithmetic and fixture checks. The response bound remains open.

L0 range -1 2
L1 range -36 36
L2 range -124 144
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -124 144
response sum 21887293 peak 52132 digest 27dd7d6f6420c786f351f870b4c0cd5de2af772facb7fba7ceb7e9479c3bf469
cut 3
cut 4
cut 5
cut 6
cut 8
cut 7
cut 10
cut 9
cut 11
cut 12
cut 14
cut 13
cut 15
cut 16
cut 17
cut 18
cut 62
unpriced mass up in millionths 7420
shell, mass up, lower costs at 0/6/12 omissions in millionths
4 12989 11105 9004 7168
5 26933 28882 23530 18743
6 43048 59200 48464 38542
7 56437 100900 82741 65496
8 63226 147993 121272 95680
9 62330 191444 156309 123393
10 55283 222647 180995 143061
11 44887 236495 191555 151598
12 33824 232505 187762 148790
13 23911 213944 172355 136760
14 15991 185938 149506 118788
15 10179 153704 123363 98182
16 6195 121453 97342 77564
17 3616 92019 73677 58737
18 2028 66947 53569 42733
outside 531712 2491137 2018494 1600343
omitted 0 saving up in millionths 9304
omitted 3 saving up in millionths 11206
omitted 6 saving up in millionths 14806
omitted 9 saving up in millionths 18181
omitted 11 saving up in millionths 23239
omitted 12 saving up in millionths 25935

L0 range -1 2
L1 range -36 36
L2 range -124 144
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -124 144
response sum 21887293 peak 52132 digest 27dd7d6f6420c786f351f870b4c0cd5de2af772facb7fba7ceb7e9479c3bf469
L0 range -1 2
L1 range -36 36
L2 range -124 144
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -124 144
response sum 21887293 peak 52132 digest 27dd7d6f6420c786f351f870b4c0cd5de2af772facb7fba7ceb7e9479c3bf469
0 all weight, saving (millionths) 1000000 -4616456
0 paired weight, saving (millionths) 79101 -80079
0 energy weight, saving (millionths) 148681 41503
0 large weight, saving (millionths) 194091 77636
0 grid weight, saving (millionths) 237304 97900
0 ramp weight, saving (millionths) 233558 87613
4096 all weight, saving (millionths) 1000000 -4832764
4096 paired weight, saving (millionths) 91308 -38819
4096 energy weight, saving (millionths) 152343 47363
4096 large weight, saving (millionths) 193359 68603
4096 grid weight, saving (millionths) 239013 95458
4096 ramp weight, saving (millionths) 234314 88795

coarse gaps 10
binary supports [(0, 16), (1, 120), (2, 140), (3, 30), (4, 1)] events 75968
field 2 binary minimum total 1 fractional 0 full 1
field 3 binary minimum total 3 fractional 0 full 1
field 5 binary minimum total 3 fractional 0 full 1
field 7 binary minimum total 3 fractional 0 full 1
rank four ratio above 104 affordable rank five events 41174638
```

## Lean

All new Lean definitions and theorems are private. The source diff
is additive in OverflowLaw.lean. No parameter, public declaration or
comparator input was edited. The original target has no submitted
solution. Its existing positive and negative comparator controls
ran against the rebuilt module. The sweep on the actual module and
explicit checks inside a temporary module containing the same proofs
are separate. The integer certificates, affine geometry and replay
calculations have no Lean instantiation.

For a full build run `python3 -I -B check.py /tmp/akita-full --jobs 6 --all`.
This run reused the pinned dependencies of an earlier full build.
The driver compares **every prepared local file**. OverflowLaw alone
differed and no other local module imports it. I then repeated the
audit with OverflowLaw updated in a temporary copy of the dependency
tree. Both rebuilds passed. To repeat on current inputs, place this
driver in a fresh directory with a `checked` link to the full build.
Run `python3 -I -B /path/to/refresh.py` from the original directory.
The shown driver is the second run. In the first run the assertion
was `assert delta==['OverflowLaw'],delta`.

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
assert delta == [], delta
assert not any('OverflowLaw' in v for v in check.LOCAL.values())
shutil.copyfile(verify/'OverflowLaw.lean',final/'OverflowLaw.lean')
check.build(lean,final,env,{'OverflowLaw':[]},1)
check.compare(lean,final,env,check.frozen(),None)
audit=final/'Scope.lean'
audit.write_text((final/'OverflowLaw.lean').read_text().split('end Overflow\n')[0]+''.join('#print axioms '+x+'\n' for x in ['event_optimum','event_exact','small_events','event_limit','event_bound','event_max','equation_two_iff_events','equation_two_of_fractional','best_gain','best_attained','class_sum','gain_split','early_obstruction','equation_two_of_classes','equation_one_remainder','response_of_exact','challenge_of_response'])+'end Overflow\nend AkitaOriginal.Stock\n')
subprocess.run([lean,'-j2','-DwarningAsError=true',str(audit)],env=env,cwd=final,check=True)
report=final/'original.json'
sweep=check.ARK/'.lake/build/bin/axiomsweep'
subprocess.run([sweep,*[s for target in check.LOCAL for s in ('--root',target)],'--check','--out',report],cwd=final,env=env,check=True)
data=json.loads(report.read_text())
assert {r['module'] for r in data['declarations']}==set(check.LOCAL)
assert any(r['module']=='OverflowLaw' and 'firstThree_predicted' in str(r) for r in data['declarations'])
print(len(check.LOCAL),'modules',data['declarationCount'],'declarations')
```

First result, with scratch paths shortened.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs ['OverflowLaw']
Built 1 modules
The target is open. Comparator controls passed.
'_private.Scope.0.AkitaOriginal.Stock.Overflow.event_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.event_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.small_events' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.event_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.event_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.event_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_iff_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_fractional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.best_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.best_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.class_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.gain_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.early_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_one_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_of_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AkitaOriginal.Stock.Overflow.challenge_of_response' depends on axioms: [propext, Classical.choice, Quot.sound]
axiomsweep: 2807 declarations across 124 modules under #[Influence, Readout, Roots, Correction, MaskPacking, MiddleTail, Avoidance, PrefixRatio, Shear, AxisAverage, StockSource, StockFold, ColumnLayout, CellOrigin, StockSampler, Challenge, First, StockPayload, Initial, SignedLag, Retry, Adapted, Replica, Marginals, Normalized, Omission, PairedRotation, PairedTilt, Principal, Radial, Bernstein, Quadratic, Shift, Prefix, Cubic, Fourth, Moments, Exceptional, Uniform, EarlyRows, EarlyCells, EarlyColex, EarlyRoot, EarlyFold, EarlyPack, EarlyTail, EarlyAdmission, EarlyNative, EarlyStock, OutputLaw, EndpointLaw, DrawLaw, FourDrawLaw, ShortProductLaw, SplitMomentLaw, SevenLaw, RetainedLaw, PolicyLaw, LedgerLaw, RetainedBudget, OverflowLaw, SurvivalLaw, ThirdDeficitLaw, ThirdFloorLaw, ProductFloorLaw, CoupledFloorLaw, TwoTailLaw, ActivityLaw, ThresholdLaw, MomentLaw, MatchLaw, JointLaw, OrderLaw, StockBudget, TierBudget, ExactShell, CandidatePool, PoolBijection, PoolBridge, RootTable, StockRounded, PoolMasks, PoolPrices, ShellCyclo, ShellPacking, ShellArcs, ShellRows, ShellMoments, ShellCharge, ShellAverage, ShellSplit, ShellBlocks, ShellSchedule, ShellProfile, ShellBand, ShellReps, ShellCheck, ShellGrid, ShellTruth, ShellPoint, ShellGeom, ShellRadius, ShellPrice, ShellChord, ShellAngle, ShellGap, ShellBins, ShellPairs, ShellSum, ShellRealize, ShellAnnulus, PoolTransfer, PoolMean, PoolEnergy, PoolAdmission, ShellData, ShellChecks, ShellBound, PoolSupport, PoolDigits, PoolSecant, PoolTail, PoolFourth, Zero]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: wrote report to <scratch>/final/original.json
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2807 declarations
```

Second result, with repeated dependency listings omitted.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs []
Built 1 modules
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2807 declarations
```

## Repository checks

I ran `./scripts/validate.sh --axioms` in the repository root during
the numerical search. This is a separate validation of ArkLib. It
does not include the original research modules.

```text
# Checking that no declaration depends on sorry or a non-standard axiom
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).

All requested validation checks passed.
```

```sh
ruff check diagnostics/{event_test,response_test,fractional}.py replay.py
ruff format --check diagnostics/{event_test,response_test,fractional}.py replay.py
clang-format -style='{BasedOnStyle: LLVM, FixNamespaceComments: false}' --dry-run -Werror \
  diagnostics/{fractional.cpp,response_test.cpp,balance_kernel.hpp,balance.cpp}
```

```text
All checks passed!
4 files already formatted
C++ format check passed
```

The independent comment review found zero added comments, suppressions,
flags or holds in all nine changed code files through 0e2d93246.
It excluded the mathematical notes. The transcript check used the
current thread's user request, progress messages and tool records
starting at 09:26:59 UTC. No unrelated thread was used.

## Review record

The scoped transcript excerpt sent for trail review included the
dispatch of the comment reviewer. The reviewer returned its verdict
separately as an agent message. The following is that message from
the fractional_comments reviewer, also confirmed from the task list.

> No added comments or lint suppressions in the nine changed code files
> through `0e2d93246`. Reviewed `OverflowLaw.lean`, `replay.py`, and
> diagnostics files `balance.cpp`, `balance_kernel.hpp`, `event_test.py`,
> `fractional.cpp`, `fractional.py`, `response_test.cpp`, and
> `response_test.py`. Skipped `RESULTS.md` and `diagnostics/fractional.md`
> as requested. Zero deletions, flags, or holds. No files modified.

The trail reviewer checked rows 52 through 59 against the scoped
transcript and the saved logs. The missing verdict was the only flag.
The review addressed the evidence trail. No review or sweep supplies
the missing estimate on the stock histories.
