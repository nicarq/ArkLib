# Unrestricted L3 relative entropy audit

The [decision log](l3-backward.tsv) starts this continuation at
14:50:32 UTC on 2026-12-29, row 71. Base c03a49953 on
akita-offset-completeness. Work recorded in 88d690b40, e50070cfc,
6b710be83 and fe67bb9c3. The [argument and remaining estimate](../research/akita-completeness/original/diagnostics/entropy.md)
distinguish the checked implications from the unproved uniform
bound. No retained estimate is discharged. Stock.Challenge remains
open. The setup, verifier, prover, filters, parameters, nonce rule,
later retained weights and 73,231-byte row are unchanged.

## Choices and failed attempts

I tested changing the mask law, the conditional setup law and
the earlier distribution separately. The scratch prototype at
`/tmp/akita-entropy.c6zg2ATp` is throwaway. Its first floating point
pilot compared conditioning, no change and two intermediate tilts.
The initial log overgeneralized the conditioning loss. The fixed
rank-zero example loses about 1.838 bits per entry. The four other
losses exceed two bits. Row 76 supersedes the earlier claim.
The checked replacements use integer arithmetic and rational log
intervals. The table comparisons start from empirical frequencies.

The first attempt to simplify a zero cell mean unfolded the stock
tape size. Rewriting the zero sum directly worked. Specializing the
entropy and strict-credit arguments directly to the full history
also hit Lean recursion limits. Proving the finite event and
single-point comparisons first on arbitrary types avoided expanding
the stock space. The final run keeps the default recursion limits,
warnings as errors and the existing public interface.

The first rank experiment varied three affine offsets. Subtracting
one from the product test then gave the stronger loss in (7).
The additional 4,096-count example separates this weighted estimate
from the count estimate. The bound applies to eligible **parts**.
The example's small prior mass prevents using it to infer failure
of (4). Splitting all the way to a completed history gives a
sufficient implication with a strict price inequality. It does not
certify a fixed early partition. The global inequality (8) is
sufficient for (4) with eligibility. It is necessary and sufficient
for the slightly stricter J < B. I have no proof that it is necessary
for every eligible solution of (4).

## Replays

Use fresh paths in `research/akita-completeness/original` with the
research replay dependencies and a C++ compiler. I ran the eight
sections below, then the measure section, reran the rank and
measure sections after the centered-product calculation and reran
the measure section after adding the price comparisons. I also ran
the command in RESULTS.md for the two new sections together
without the scratch Python paths. Both output files matched the
archived final results byte for byte.

```sh
python3 -B replay.py /tmp/akita-entropy-replay --jobs 3 \
  --section entropy_rank --section response_profile --section fractional \
  --section certificate_frequency --section event_test --section retained \
  --section signed_shifts --section uniform_images
python3 -B replay.py /tmp/akita-entropy-replay2 --section entropy_measure
```

```text
ok entropy_rank 00-entropy_rank
checked entropy_rank
ok certificate_frequency 00-certificate_frequency
checked certificate_frequency
ok event_test 00-event_test
checked event_test
ok retained 00-retained
checked retained
ok signed_shifts 00-shift_replay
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
ok entropy_measure 00-entropy_measure
checked entropy_measure
ok entropy_rank 00-entropy_rank
checked entropy_rank
Passed arithmetic and fixture checks. The response bound remains open.
ok entropy_measure 00-entropy_measure
checked entropy_measure
Passed arithmetic and fixture checks. The response bound remains open.
```

Seed 7142 inputs to the entropy comparison, selected lines from
the response profile output. The replay also checked the other seeds.

```text
seed 7142 selected 34361 of 262144 cutoff in eighths 5 rank zero saving down in millionths 52788
seed 7142 selected 24079 of 262144 cutoff in eighths 4 rank zero saving down in millionths 44374
seed 7142 selected 96462 of 1048576 cutoff in eighths 4 rank zero saving down in millionths 47221
```

The final entropy and physical replay outputs follow.

```text
credit 37/1000 net millionths 3721 4353 -3571 -2261577
credit 3/100 net millionths 696 -2356 -14516 -2461344
credit 51/2000 net millionths 7 -2968 -11561 -2792864
credit 101/4000 net millionths 1 -3086 -11823 -2802898
credit 1/20 net millionths 14399 23199 24499 -1837907
mask products 19683
centered products 1851
boundary ratio 2 3/2
boundary ratio 4 7/4
boundary ratio 16 31/16
boundary ratio 64 127/64
boundary ratio 1024 2047/1024
price comparisons 103041 credit comparisons 102720
history costs 612 strict uniform gaps 242
affine quantiles 921 boundary atoms 294
```

```text
3 rows, per column 6069456225/140737488355328 columns needed 23188
4 rows, per column 422059971877/281474976710656 columns needed 667
5 rows, per column 3369468808681/281474976710656 columns needed 84
suffix lower bound 70758844982301/70368744177664
projected rank 0 total 30720 event bits down 0
projected rank 1 total 30721 event bits down 28
projected rank 2 total 30722 event bits down 56
projected rank 3 total 30723 event bits down 84
projected rank 4 total 30724 event bits down 112
projected rank 5 total 30725 event bits down 140
projected rank 6 total 30726 event bits down 168
L0 range -1 2
L1 range -36 36
L2 range -162 160
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
shifted words [0, 0, 0, 0, 0] choices 759375 matched cells 420 third 18bf89bec2c8be26ecbb52bb8b4bcd34fd444ca13ca4e84fbb25d9d34a67edd8
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
shifted words [1792, 1792, 1792, 1792, 3584] choices 4096 matched cells 420 third 0e5b6e0ff69a389852c1d220eb56bee74f42964fbc68e013422c7d7acbddaf6e
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
shifted words [1792, 1792, 1792, 2816, 3584] choices 2048 matched cells 420 third 0100c05df1356f37f339a0be322b67e70302ed07a9fb06d3616ef32a8db8af5f
L0 range -1 2
L1 range -36 36
L2 range -162 160
clean columns 74 response bound 323
shifted words [0, 0, 0, 0, 1] choices 0 matched cells 419 third edad28989610d0b6d80f2ce9113f8cfb0ce84f2681c60be25bd2f50af9f717b4
```

## Lean verification

ArkLib's separate project validation ran from the fork root with
`./scripts/validate.sh --axioms`. It checks the library and excludes
the standalone research modules. Its final lines follow.

```text
axiomsweep: 28354 declarations across 1506 modules under #[ArkLib]
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: check passed (no sorry or non-standard axioms).

All requested validation checks passed.
```

The standalone check reused the previous pinned research build for
unchanged dependencies. This was an incremental run. It compared
the prepared sources of every module, rebuilt OverflowLaw and
EntropyLaw, executed the frozen target controls, compiled the
combined private scope and swept all research roots. The initial
comparison found only those two module inputs changed. The
later comparison with the updated cache found no differences.
The first sweep had 2,850 declarations. The mask entropy comparison
added four. The scope linked from check.py is a separate check,
outside the declaration count. Its final 13 reports each contain
only propext, Classical.choice and Quot.sound.

Selected lines from the earlier sweeps follow, with the long root
list omitted.

```text
changed local inputs ['OverflowLaw', 'EntropyLaw']
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2850 declarations
changed local inputs ['OverflowLaw', 'EntropyLaw']
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
changed local inputs []
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
```

Final output after adding the weighted and strict comparisons,
with the long root list omitted.

```text
61 matching moments, 32 intervals, inner fraction >= 0.650984185582
changed local inputs []
Built 2 modules
The target is open. Comparator controls passed.
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.exact_of_equation_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_four_of_exact_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.event_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_two_of_two_entropy_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Entropy.mask_entropy_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.eligible_of_quantile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.quantile_of_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_two_of_quantiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_four_iff_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_two_of_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.equation_one_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.EntropyScope.0.AkitaOriginal.Stock.Overflow.response_of_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AkitaOriginal.Stock.Overflow.challenge_of_response' depends on axioms: [propext, Classical.choice, Quot.sound]
axiomsweep: 2854 declarations across 125 modules
  sorryAx-tainted: 0
  non-standard-axiom-tainted: 0 (axioms: #[])
axiomsweep: wrote report to /private/tmp/akita-entropy.c6zg2ATp/last/final/original.json
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
entropy declarations 14
```

For an independent cold build with the pinned prerequisites in place,
run this from the original research directory.

```sh
python3 -I -B check.py /tmp/akita-entropy-audit/checked --all --jobs 6
```

That command already includes the private scope. To repeat the
additional zero-difference check, save the driver below beside
`checked` as `run.py`, then run
`python3 -I -B /tmp/akita-entropy-audit/run.py` from the same research
directory. Its output directories must be new.

```python
from pathlib import Path
import sys
import os
import subprocess
import json
import shutil

sys.path.insert(0, str(Path.cwd()))
import check

w = Path(__file__).resolve().parent
d = w / "checked/lean"
assert (w / "checked/original.json").is_file()
final = w / "final"
final.mkdir()
lean = Path(check.output(["elan", "which", "lean"], check.ARK))
pkgs = check.ARK / ".lake/packages"
env = dict(
    os.environ,
    LEAN_PATH=os.pathsep.join(
        map(str, [final, d, *pkgs.glob("*/.lake/build/lib/lean")])
    ),
    LEAN_NUM_THREADS="2",
    LEAN_SYSROOT=str(lean.parents[1]),
    PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
)
verify = w / "prepared"
verify.mkdir()
delta = []
for module in check.LOCAL:
    path = Path(check.source(module))
    check.prepare_local(module, verify)
    if (
        not (d / path).exists()
        or (verify / path).read_bytes() != (d / path).read_bytes()
    ):
        delta.append(module)
print("changed local inputs", delta, flush=True)
assert delta == [], delta
targets = ["OverflowLaw", "EntropyLaw"]
assert not any(
    set(targets).intersection(v) for k, v in check.LOCAL.items() if k not in targets
)
for t in targets:
    shutil.copyfile(verify / check.source(t), final / check.source(t))
check.build(lean, final, env, {"OverflowLaw": [], "EntropyLaw": ["OverflowLaw"]}, 1)
check.compare(lean, final, env, check.frozen(), None)
check._check_entropy_scope(lean, final, env)
report = final / "original.json"
sweep = check.ARK / ".lake/build/bin/axiomsweep"
subprocess.run(
    [
        sweep,
        *[s for target in check.LOCAL for s in ("--root", target)],
        "--check",
        "--out",
        report,
    ],
    cwd=final,
    env=env,
    check=True,
)
data = json.loads(report.read_text())
assert {r["module"] for r in data["declarations"]} == set(check.LOCAL)
assert any(
    r["module"] == "OverflowLaw" and "firstThree_predicted" in str(r)
    for r in data["declarations"]
)
print(len(check.LOCAL), "modules", data["declarationCount"], "declarations")
print(
    "entropy declarations",
    sum(r["module"] == "EntropyLaw" for r in data["declarations"]),
)
```

## Scope checks

Both read-only comment reviews passed. The first covered c03a49953
through 6b710be83 and the second through fe67bb9c3. The reviewers
identified the Lean axiom queries as audit commands and reported
no holds or suppressions. The following checks passed.

```sh
ruff check check.py replay.py diagnostics/entropy_{rank,measure}.py
ruff format --check check.py replay.py diagnostics/entropy_{rank,measure}.py
git diff --check c03a49953 fe67bb9c3 -- .
```
