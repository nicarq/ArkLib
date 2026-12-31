# Honest L3 breadth audit

Base `e9eb9f83e` on `akita-offset-completeness`. The
[decision trail](l3-breadth.tsv) indexes groups of experiments by their
entry point. The [guide](../research/akita-completeness/original/diagnostics/breadth/README.md)
includes the dependency versions, data sources, limits of the results
and test commands. Work stayed in the honest response research archive
and the audit folder. No production code or public API changed.

## Evidence by TSV line

All file names in the table are relative to the
[breadth directory](../research/akita-completeness/original/diagnostics/breadth).

| Line | Evidence and scope |
| --- | --- |
| 2 | design.md and overlap.tsv, comparison against six earlier ledgers |
| 3 | law.py and exact.py, synthetic sharing and exact first-success oracle |
| 4 | a–c scripts and notes, ledger.tsv a01–c22 |
| 5 | stock.md, stock.py, overlap.cpp and Slabs.lean, two hashed outputs rebuilt, stock support and sign scope stated per bound |
| 6 | d–f scripts and notes, ledger.tsv d01–f22 |
| 7 | g–i scripts and notes, ledger.tsv g01–i22, continuation is diagnostic |
| 8 | transfer.py, transfer.md, transfer.tsv and stock.py, one rerun per family a–e matched 22 rows each for 110 total |
| 9 | probes.md, probes.py, probes.tsv and Probes.lean, restriction on an estimator, no claim on earlier mass |
| 10 | j.py, j.md and ledger.tsv, two complete screen.py runs compared byte for byte |
| 11 | pairs.py, pairs.tsv, partitions.py, partitions.tsv and pairs.md, rational dual and integer primal checks, exact row-space tests |
| 12 | README.md, literature.tsv, overlap.tsv and stock.md, ranked IDs and three alternate split controls reproduced |
| 13 | Lean verification below |

Ledger SHA-256 is
`265db95377d508a13b37c24629328e62405ff8fe2e5c180cb67a8515052b7beb`.
The final full ledger runs are deterministic here. Solver tie breaking
may change some outputs elsewhere. A first pass of c on the second
benchmark failed to find a fit. Bounding its coefficients and repairing
the rational residual gave a successful replay. The claimed interval
for the binary test uses the checked value .00350318599… after correcting
a preliminary guess. Neither correction used a change in protocol.

## Lean verification

Lean 4.36.0, warnings as errors. Matched all six
[comparator hashes](../research/akita-completeness/original/comparator.json)
and regenerated the 125 local module inputs byte for byte against
the existing audited build. Used those cached dependencies. Recompiled
the two diagnostics in a temporary output directory and reran
`check.compare` against the pinned goal without a solution. The
comparator check concerns the unchanged statement. No proof of that
statement was supplied.

The five private theorem reports were width, projected, weighted,
common and probeFloor. Only propext, Classical.choice and Quot.sound
occurred. The sixth research declaration is the private probeMean
definition. The first sweep attempt picked up another Lean installation
from the environment. Setting LEAN_SYSROOT and PATH to the pinned
toolchain fixed the import failure. The repeated axiomsweep passed
for six declarations in the two diagnostics and 2854 declarations in
the 125 original modules, with zero sorry or nonstandard dependencies.

To reproduce with a fresh dependency build, start at the checkout root.
Use an unused output path for the original
[checker](../research/akita-completeness/original/check.py) and its
normal pinned sources. The following commands assume the Lake
dependencies and axiomsweep binary are available.

```sh
set -eu
root=$PWD
out=$(mktemp -d)
lean=$(elan which lean)
export LEAN_SYSROOT=$(dirname "$(dirname "$lean")")
export PATH=$(dirname "$lean"):$PATH
cd research/akita-completeness/original
python3 -B check.py "$out/base"
export LEAN_PATH="$out:$out/base/lean:$(printf '%s:' "$root"/.lake/packages/*/.lake/build/lib/lean)"
cp diagnostics/breadth/Slabs.lean diagnostics/breadth/Probes.lean "$out/"
cd "$out"
for name in Slabs Probes
do
    "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean"
done
"$root/.lake/build/bin/axiomsweep" --root Slabs --root Probes --check --out "$out/research.json"
```

[Original status](../research/akita-completeness/original/RESULTS.md)
retains all four statistical fields. The graph analysis still has
two L3 obligations. The per-output proof and the direct shortfall
proof each still need their unrestricted history estimate. The new
work neither changes the theorem nor concludes protocol failure.
