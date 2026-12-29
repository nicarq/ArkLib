# L3 response and affine projection audit

The [decision log](l3-backward.tsv) for this continuation starts at
10:17:53 UTC on 2026-12-29. The starting commit is 844e1152c on
akita-offset-completeness. The work is in a2ec5c858, ce185b26d,
c78522134 and 228b1146a. See the [mathematical argument and open
count](../research/akita-completeness/original/diagnostics/profile.md).
All commands below except repository validation run in
`research/akita-completeness/original`. Choose fresh output directories.

## Selecting what to certify

The early pilots used the previous 8,192 mask halves and Gaussian
suffix estimates. Squaring the magnitude of the first odd Fourier
mode of each of the three paired row sums, then summing and optimizing
the cutoff, gave an estimated .01989 saving. Using the maximum gave
.01975. These were search scores. A test of separately paid scalar
errors consumed the saving at the unit predictor cutoff. The early
Gaussian fit that pooled rotations gave about .04287 at cutoff .625.
Pooling does not preserve the original colex orientations. I kept
separate coordinates even though that small pilot gave only .001535
after pricing the suffix. I discarded the early exploratory fits
with solver issues or an incorrect zero-mass treatment. The committed
arithmetic checks each integer shift, including at magnitude zero.

The first line below is the pilot mode comparison. The other rows
report the cutoff, mean and tilted scores from the small separate
coordinate pilot.

```text
sum (0.01989, 1.1576, 0.1085) max (0.01975, 0.5742, 0.0822)
0.625 0.015192827551720425 0.0015351934447283416
0.5 0.01689587397242756 0.007702313190123503
0.7 0.008384995885668795 -0.008759646919830971
```

The following throwaway pilot used 262,144 entries on seed 7142,
sampled four rotations per column with NumPy default_rng(512) and
compared degree 20 with 14. The rows show selected fraction, mean
score and tilted score. I retained degree 14. The final checker uses
all rotations and exact inequalities. The pilot estimates do not
enter the proof.

```text
sel 0.13107681274414062 0.05186515793748622 0.04013364021205913
sel 0.13107681274414062 0.05184441017570471 0.04011283246536296
```

At quarter rank I tried predictor cutoffs 7/16, 1/2 and 9/16 on
seed 7142. The largest bit counts for .025 in a grid of ten tilts
with the balanced partition were 93, 117 and 112. I retained 1/2
to compare the two partitions. An early price script stopped on
a work limit at sixteen sets. I make no claim from that run. The
balanced .025 check with the larger tables gave the following pilot
results in the order log₂ N, selected count, k and bits. The replay
tests .02525 on the larger table after rounding coefficients up.

```text
19 48039 520 137
19 48039 480 140
19 48039 450 142
19 48039 420 140
20 96462 520 151
20 96462 480 156
20 96462 450 157
20 96462 420 156
```

## Checked numerical evidence

The seven-section replay and the independent frequency calculation
used the following commands. The final frequency calculation compares
integers by cross multiplication. This gave the same output as
reducing the large fractions and ran faster.

```sh
python3 -B replay.py /tmp/akita-profiles --jobs 3 --section response_profile \
  --section event_test --section response_test --section signed_shifts \
  --section retained --section fractional --section uniform_images
python3 -B replay.py /tmp/akita-count --section certificate_frequency
```



```text
ok event_test 00-event_test
checked event_test
ok signed_shifts 00-shift_replay
ok response_test 00-response_test
checked response_test
ok retained 00-retained
checked retained
ok signed_shifts 01-shift_budget
checked signed_shifts
ok uniform_images 00-dense
ok uniform_images 01-dense_law
checked uniform_images
ok response_profile 00-response_profile
checked response_profile
ok fractional 00-fractional
checked fractional
Passed arithmetic and fixture checks. The response bound remains open.
ok certificate_frequency 00-certificate_frequency
checked certificate_frequency
Passed arithmetic and fixture checks. The response bound remains open.
```

The following rows are the response profile log. The last six
rows after the profile log give the reduced threshold checks and
the sufficient frequencies in the order N, saving in hundred
thousandths, integer threshold m, reciprocal tilt d and frequency.
The profile rows certify fixed finite tables only.

```text
projection checks 3524 independence violations 9
L0 range -1 2
L1 range -36 36
L2 range -124 144
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -124 144
response sum 21887293 peak 52132 digest 27dd7d6f6420c786f351f870b4c0cd5de2af772facb7fba7ceb7e9479c3bf469
seed 7142 selected 34361 of 262144 cutoff in eighths 5 rank zero saving down in millionths 52788
sets 1 credit in thousandths 37 tail bits 158
sets 2 credit in thousandths 30 tail bits 154
sets 4 credit in thousandths 25 tail bits 94
sets 4 credit in thousandths 17 tail bits 156
seed 7142 selected 24079 of 262144 cutoff in eighths 4 rank zero saving down in millionths 44374
balanced .025 bits 117 whole .0255 bits 154
seed 20260 selected 34408 of 262144 cutoff in eighths 5 rank zero saving down in millionths 52645
sets 1 credit in thousandths 37 tail bits 158
sets 2 credit in thousandths 30 tail bits 152
sets 4 credit in thousandths 25 tail bits 92
sets 4 credit in thousandths 17 tail bits 155
seed 20260 selected 24054 of 262144 cutoff in eighths 4 rank zero saving down in millionths 44212
balanced .025 bits 114 whole .0255 bits 151
seed 97170 selected 34416 of 262144 cutoff in eighths 5 rank zero saving down in millionths 52739
sets 1 credit in thousandths 37 tail bits 158
sets 2 credit in thousandths 30 tail bits 153
sets 4 credit in thousandths 25 tail bits 93
sets 4 credit in thousandths 17 tail bits 155
seed 97170 selected 24128 of 262144 cutoff in eighths 4 rank zero saving down in millionths 44342
balanced .025 bits 115 whole .0255 bits 152
seed 7142 selected 96462 of 1048576 cutoff in eighths 4 rank zero saving down in millionths 47221
balanced .02525 bits 155
reduced thresholds 324
262144 3700 9699 2 2^-974
262144 3000 7864 5 2^-181
262144 2550 6684 50 267/500
1048576 2525 26476 100 527/1000
262144 5000 13107 1 2^-3767
```

## Lean and frozen comparator

The repo validation command was `./scripts/validate.sh --axioms`.
Its final lines concern ArkLib. The separate research sweep below
includes the original challenge.

```text
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).

All requested validation checks passed.
```

I used the previously built pinned dependencies described in
[the preceding audit](l3-fractional.md). The first pass prepared
every local source and compared the bytes to those checked inputs.
Only OverflowLaw changed. I checked it has no local importers,
rebuilt it, ran the comparator controls and checked its private
theorems in scope. An earlier sweep counted 2,823 declarations after
the first table comparison and another counted 2,825 after the
projection argument. The first pass on the final code reported
the following summary.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs ['OverflowLaw']
Built 1 modules
The target is open. Comparator controls passed.
axiomsweep: 2837 declarations across 124 modules
sorryAx-tainted: 0
non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2837 declarations
```

For a second pass I assembled the unchanged sources and objects
with the rebuilt OverflowLaw files and the new report. The same
driver with an empty expected delta rebuilt the module again and
ran both the comparison and the sweep. These are incremental
checks on shared pinned dependencies. To reproduce from a fresh
directory, save the Python block as `refresh.py` in that directory
beside `checked` and use the following commands.

```sh
mkdir -p /tmp/akita-response-audit
python3 -I -B check.py /tmp/akita-response-audit/checked --all --jobs 6
python3 -I -B /tmp/akita-response-audit/refresh.py
```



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
assert delta==[],delta
assert not any('OverflowLaw' in v for v in check.LOCAL.values())
shutil.copyfile(verify/'OverflowLaw.lean',final/'OverflowLaw.lean')
check.build(lean,final,env,{'OverflowLaw':[]},1)
check.compare(lean,final,env,check.frozen(),None)
audit=final/'Scope.lean'
audit.write_text((final/'OverflowLaw.lean').read_text().split('end Overflow\n')[0]+''.join('#print axioms '+x+'\n' for x in ['selected_total','selected_saving','paired_mean','count_profile','profile_bound','split_profile','equation_two_of_profiles','occupancy_mean','occupancy_bound','batch_saving','table_credit','equation_two_of_tables','mean_of_product','equation_two_of_projections','tilted_sum','scarce_tables','benefit_bounds','paired_benefit','certificate_price','cell_bound','equation_two_of_certificates','equation_one_remainder','response_of_exact','challenge_of_response'])+'end Overflow\nend AkitaOriginal.Stock\n')
subprocess.run([lean,'-j2','-DwarningAsError=true',str(audit)],env=env,cwd=final,check=True)
report=final/'original.json'
sweep=check.ARK/'.lake/build/bin/axiomsweep'
subprocess.run([sweep,*[s for target in check.LOCAL for s in ('--root',target)],'--check','--out',report],cwd=final,env=env,check=True)
data=json.loads(report.read_text())
assert {r['module'] for r in data['declarations']}==set(check.LOCAL)
assert any(r['module']=='OverflowLaw' and 'firstThree_predicted' in str(r) for r in data['declarations'])
print(len(check.LOCAL),'modules',data['declarationCount'],'declarations')
```

The second run gave these results. Both summaries omit the long
list of module names and the temporary report path. The private
names have the temporary module prefix Scope. The final three
declarations connect to the unchanged conditional result.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs []
Built 1 modules
The target is open. Comparator controls passed.
'_private.Scope.0.AkitaOriginal.Stock.Overflow.selected_total' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.selected_saving' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.paired_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.count_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.split_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_profiles' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.occupancy_mean' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.occupancy_bound' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.batch_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.table_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_tables' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.mean_of_product' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_projections' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.tilted_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.scarce_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.benefit_bounds' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.paired_benefit' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.certificate_price' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_two_of_certificates' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.equation_one_remainder' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'_private.Scope.0.AkitaOriginal.Stock.Overflow.response_of_exact' depends on axioms: [propext,
Classical.choice,
Quot.sound]
'AkitaOriginal.Stock.Overflow.challenge_of_response' depends on axioms: [propext, Classical.choice, Quot.sound]
axiomsweep: 2837 declarations across 124 modules
sorryAx-tainted: 0
non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).
124 modules 2837 declarations
```

The comparison still reports the target open. In particular the
per-table exceptional probabilities and the cardinality condition
in the last section of the argument are hypotheses at the Lean
boundary. The integer calculations check particular exceptions and
calibrate how many qualifying tables would suffice. They do not
count the tables on arbitrary earlier parts.

## Scope and code checks

Ruff check and format check passed for the three changed Python files.
Clang-format checked the C++ with LLVM style and FixNamespaceComments
disabled. The replay compiles with warnings as errors and signed
overflow trapping. The changed Lean declarations are private. The
frozen source files, comparator, proof size and Git work outside this
scope are unchanged by these commits.

```sh
ruff check diagnostics/{response_profile,certificate_frequency}.py replay.py
ruff format --check diagnostics/{response_profile,certificate_frequency}.py replay.py
clang-format -style='{BasedOnStyle: LLVM, FixNamespaceComments: false}' --dry-run -Werror diagnostics/response_profile.cpp
git diff --check 844e1152c 228b1146a -- .
```

The separate read-only comment reviewer on 844e1152c through
228b1146a reported the following result.

> Pass. The added code in `OverflowLaw.lean`, `diagnostics/certificate_frequency.py`,
> `diagnostics/response_profile.cpp`, `diagnostics/response_profile.py`,
> and `replay.py` contains no comments or lint suppressions. The `//`
> matches are Python integer division. Zero deletions, refactor flags,
> or holds. Skipped `RESULTS.md` and `diagnostics/profile.md` as research
> prose. No files changed.
