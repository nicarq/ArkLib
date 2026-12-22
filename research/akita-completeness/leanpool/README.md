# Search and verify a Lean proof pool

Each of [pooledcost](../pooledcost/README.md),
[fourword](../fourword/README.md) and [quartet](../quartet/README.md)
has its own statement, module namespace and index. Change to the
relevant directory before running the commands below. The two new
calculations use different physical objects. Their numeric targets
have different units.

For the [original expected response](../pooledcost/README.md), run these in `pooledcost`. The first two display the hypotheses of the unrestricted numerical implication and the sixth-moment price inequality. The third follows the proof dependencies of the cap calculation.

```sh
pool/search.sh --name QuotientWindows.universal
pool/search.sh --name HeightPrice.price
pool/search.sh --used-by PooledCost.PriceDual.bound --transitive
```

## Search without a build

Run these queries in `fourword`.

```sh
pool/search.sh --type 'Goal 2'
pool/search.sh --name actual --module ExactSplit
pool/search.sh --used-by FourWord.Energy.block --transitive
pool/search.sh --uses FourWord.Orbit.turn_mem --transitive
pool/search.sh --kind all --name direction --json
```

`--used-by X` lists the inputs to X. `--uses X` finds the declarations
that depend on X. Add `--transitive` for the full closure. A unique
suffix of a declaration name works. Graph queries follow constants
in elaborated signatures and proof or definition bodies, including
connections through private helpers. Unused imports add no edges.
The catalog only follows dependencies inside the statement and its
pool. It cannot show discussions or whether someone read a proof.

Plain search terms are case-insensitive and must all match the name,
type, module or admission note. Use `--name` and `--type` for case-insensitive
substrings. The `--module` filter matches a case-sensitive name or a
suffix starting after a dot. The default is theorems with source
locations. Use `--kind all` for other declarations and `--generated`
to include those without source locations. `--json` includes the
source hash, location, axiom list, note and both edge sets.

`pool/INDEX.tsv` records the admission time in UTC, module name,
source SHA-256 and a one-line note in dependency order.
`pool/THEOREMS.jsonl` starts with a digest covering the ordered
source inventory, notes and declaration rows. The remaining lines
are [generated from Lean](Inspect.lean). The reader checks the lock,
source files and catalog digest before answering. For an independent
check, rebuild the catalog and compare the bytes.

## Rebuild and verify

Use the checkout's Lean toolchain and built Mathlib packages, the
`axiomsweep` binary from the project build and Python 3.11 or later.
Replaying the physical cases also requires C++17. A fresh verification
does not need a pre-existing `pool/build`.

```sh
python3 -B controls.py
python3 -B judge.py --optimal --kernel
```

`bash check.sh --kernel` includes both commands and the corresponding
numeric and physical replays. The [judge](driver.py) reads the
statement lock compiled into the local judge, checks the source
hashes and rebuilds all modules in a new directory. It treats
warnings as errors and disables implicit variable introduction.
It also checks diagnostics for warnings emitted with a successful exit,
including deprecated imports. Changes to the judge invalidate the
compiled cache used for submissions.
Source filters exclude placeholders, axiom declarations, native
decision, syntax and elaborator extensions, unsafe declarations and
options other than positive heartbeat and recursion limits.
[The Lean inspector](Inspect.lean) checks direct imports and every
local declaration's transitive axiom dependencies. The only allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The judge compares the Lean expression of each required theorem type
with its independently elaborated target and prints the axiom reports.
It checks supported numerical claims named `bound_N` and
`impossible_N` under the project namespace too. `--optimal` requires
the final list of exact claims and the recorded best value.
`--kernel` invokes `leanchecker --fresh` on an aggregate module and
its dependencies. The judge normally compares the rebuilt catalog
with the checked-in one. `--partial` allows a pool under construction.

[The controls](controls.py) work in disposable pools. They cover
true and false statements, missing proofs, duplicate names, forbidden
options, a correct proof of the wrong target, primed and unsupported
claim names, broken hashes, damaged cache data, concurrent submissions
and search in both directions. The tooling checks proof artifacts
under the trusted Lean and library installation. The physical
correspondence still needs its own review.

## Submit one proved module

Initialize the optional local cache after a fresh checkout. Use the
same compiler and Mathlib packages as [the judge](driver.py).

```sh
python3 -B judge.py --prepare --optimal
pool/submit.sh /path/to/ResultName.lean 'Result and hypotheses by Project.Route.fact'
```

Use a unique file name beginning with an uppercase letter. Import
`Statement`, Mathlib or accepted modules such as `Pool.Orbit`. Put
your declarations in a distinct namespace and name at least one
actual theorem in the note. To compile in a private directory,
put the absolute `pool/build` first on `LEAN_PATH`, followed by the
package library directories. The judge's `environment` method
constructs these paths.

Admission takes an exclusive file lock. It can reuse a local build
only when the toolchain, dependency manifest, source bytes and all
cached object digests match. The candidate is checked with the full
pool. Acceptance installs the read-only source, build artifacts,
updated catalog and one index line. Ordinary search and verification
take a shared lock. A final report uses the clean source rebuild.
If a locked statement needs correction, preserve the old pool and
issue a separately reviewed statement with its own digest.
