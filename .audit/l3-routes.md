# Three directions on honest L3 exhaustion

Base `b15b86cbb` on `akita-offset-completeness`. The [decision log](l3-routes.tsv)
records the steps leading to the [guide and reproduction commands](../research/akita-completeness/original/diagnostics/routes/README.md).
All file names in the following index are relative to that guide.
The scope is the original honest coefficient experiment. No production
or public API change was needed. No branch was pushed.

## Evidence by TSV line

| Line | Check and limitation |
| --- | --- |
| 2 | Previous breadth comparison and the ten assignments, [search IDs](../research/akita-completeness/original/diagnostics/routes/literature.tsv) for the lead and a through j |
| 3 | c.py, c.md. Same X₃ can give opposite L4 endpoints. The replay requires the installed Rust toolchain. |
| 4 | b.py, b.md. Suffix overflow sum, using the cited individual earlier comparisons. |
| 5 | a.py, a.cpp, a.md. One hashed dense replay and a weighted union with a written floating-point error allowance. |
| 6 | e.py, e.md. Angular inequalities, support moments and integer guides. The later guide lift preserves all four original outputs. |
| 7 | f.py, f.md. Conditional tangent and original individual allowances. No later field discharged. |
| 8 | d.cpp, d.py, d.md. Column relabeling example only. |
| 9 | sparse.py, sparse.md, Routes.lean. Exact pinned mass and conditional transfer. Rank-dependent lifts are written proofs with a reduced enumeration. |
| 10 | g.py, g.md. Ninth-moment bound on locally packed arrays and a separate upper bound on their honest mass. |
| 11 | h.py, h.md. Integer suffix tail check. This is not the combined response. |
| 12 | interface.py, interface.md, Routes.lean. Two orientations, 468 tilt evaluations and 256 draws on each of two earlier histories. |
| 13 | i.py, i.md. Hashed tape and output, L3 and L4 joint first draw on the dense history only. |
| 14 | j.py, j.md, literature.tsv. Local price obstruction without earlier equations. Four ranked lists per researcher and lead. |
| 15 | banks.py, banks.md. L1 projection estimates and modified local example. T₁[4] excludes both families cheaply. |
| 16 | paired.py, paired.md, Routes.lean. Realized low-square bound over the honest law. The last averaging implication is checked in Lean. |
| 17 | interface.py, interface.md. Exact low means on the two fixtures and a second local example with small low means. |
| 18 | Lean audit below, guide and original RESULTS.md. |
| 19 | The exploratory guide in e.py needed a constant lift for sparse.py. Rows 6 and 9 use the checked guides. |
| 20 | In banks.py a single exponential lost precision. A product of 128 factors passed at the same tilt. |
| 21 | In paired.py the 52 threshold at gap 2 failed for 2⁻¹²⁵. The verified endpoint is 54 at gap 7. The 38 bound is independent. |
| 22 | Fresh fixture rebuild and rerun of the numerical guide. The later lifts.py check ran separately. |
| 23 | lifts.py, lifts.md. The exact middle comparison reversed the initial ordering at a single site. |

## What passed in Lean

The original checker prepared 125 modules whose source bytes matched
the previously built imports. The pinned comparator controls passed
with the target still open. Routes.lean compiled with autoImplicit
disabled and warnings as errors. The eight private theorems report
only propext, Classical.choice and Quot.sound. The dependency sweep
passed for 17 declarations in Routes and 2854 declarations in 125
original modules. No sorry or nonstandard dependency was found.

* pinned_card and setup_mass prove the pinned event count and probability.
* transfer and baseline assume the .988 local fresh estimate on reached
  X₂ inside that event. They give the new ceiling on actual exhaustion
  and the standard reached bill.
* single_site and orientations check the local integer and scalar
  inequalities. pair_budget requires unit tests, the pointwise
  orientation inequality and the .27401 mean lower bound.
* paired_mass assumes the quadratic inequality and a mean bound on
  its error term. It does not prove the packed difference law.

The numerical and distributional proofs in the guide are outside
the Lean trusted calculation. In particular the original challenge
is not a consequence of these checks. Use the following for a clean
dependency build from the checkout root with the pinned Lake packages
and axiomsweep installed.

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
cp diagnostics/routes/Routes.lean "$out/"
cd "$out"
"$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o Routes.olean Routes.lean
"$root/.lake/build/bin/axiomsweep" --root Routes --check --out "$out/research.json"
```
