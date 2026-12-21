# Exact quartet weights for the paired opening

The least integer ceiling for the [fourth-order allowance](Statement.lean)
is **2,908,398 parts per billion**. The [previous calculation](../pairedlanes/totals_mean.py#L43-L57)
bounded it by 3,855,149 ppb and used 4,000,000 ppb in the price.
Keeping the cubic allowance at 0.015 and changing just the fourth-order
input gives the following upper bounds.

| Quantity in ppb | Previous | Revised | Reduction |
|---|---:|---:|---:|
| Original response $10^9\mathbb E[1_{R_2}D]$ | 625,404 | 613,232 | 12,172 |
| Reaching L3 and exhausting all 4,096 proposals, $10^9\Pr[H_3]$ | 3,092,805 | 3,080,828 | 11,977 |

The second line includes the response. Both lines use the same
[73,231-byte schedule](../refs/schedule-catalog.tsv#L94). This is the
size listed for `fp32_dense`. The replay checks the entry and its
source digest. It does not serialize a new proof.

## Where the bounds apply

Fix an admitted table and an ordinary query before the
[honest shared ideal setup](../historymass/README.md#experiment).
Use the [paired opening argument](../pairedlanes/README.md) for
one nonzero digit row $V$ of length 2,560.

* With 1,024 copies of $V$, the digit period can be 1–10, 12, 14,
  16, 18, 20, 24, 28, 32, 36 or 40.
* With admitted rows $s_i V$ and signs satisfying $s_{i+16}=s_i$,
  the period can be 1–10, 12, 14, 16, 18, 20 or 32.

The [unit-in-the-span calculation](../pairedlanes/pricing.md#unit-in-the-span)
keeps its smaller bounds. Otherwise a nonzero pair with both lanes
nonzero supplies the paired comparison. Neither case requires a
lower bound on lane rank. For [varying rows](../pairedlanes/README.md#a-comparison-for-varying-rows)
the paired price still requires the earlier image and mask comparisons,
exception allocations and paired witnesses in both covered intervals
of every row.

Lean proves the finite sums and the arithmetic of the prices below.
Their application to the response and exhaustion events uses the
written [rank argument](../pairedlanes/readings.md),
[opening estimates](../pairedlanes/opening.md#paired-rows) and
[probability comparison](../pairedlanes/pricing.md#additional-opening-terms).
The proof leaves those hypotheses external. The bounds do not cover
every admitted input or a later nonce search.

## The four counts

Write a physical position as $16j+a$ with group $0\le a<16$ and
orientation $0\le j<8$. Its weight is one when $4$ divides $a$
and two otherwise. Each ordered quartet has the product of its
four weights. These are [monomial multiplicities](../fewlanes/moments.md#counting-the-incidence).
No independence of observed openings is needed to compute them.
The total weight is $T=224^4=2{,}517{,}630{,}976$.

| Event | Weight | Lean declaration in `PairedLanes` |
|---|---:|---|
| $E$ has a pair of groups eight apart in each orientation parity | 4,153,344 | [`exception_mass`](pool/modules/ExceptionalMass.lean) |
| $M$ repeats a position or has three or more entries in a group | 151,623,424 | [`ClimbB.marked_mass`](pool/modules/ClimbBMarked.lean) |
| $F$ uses at most two distinct positions | 1,226,560 | [`ClimbA.few_mass`](pool/modules/ClimbAFew.lean) |
| $S$ has two even and two odd orientations | 944,111,616 | [`split_mass`](pool/modules/SplitMass.lean) |

Each parity has weight 112. The six placements of the two even
positions give $S=6\cdot112^4$. Opposite pairs within a parity have
weight 832, so $E=6\cdot832^2$. For $F$, the four triple equalities
and three pair partitions overlap only on the all-equal quartet.
Subtract six copies of its weight, 1,568.

For $M$, first count [every quartet with a repeated position](pool/modules/ClimbARepeats.lean).
Among the remaining quartets, either all four positions are in one group
or exactly three are there. The latter case has four choices for the
outside position. This gives
$M=123{,}295{,}936+329{,}280+4\cdot6{,}999{,}552$.

## The integer threshold

Let $u=16^3/(2\cdot18{,}000{,}000)+1/469{,}000$ and
$v=86^2/18{,}000{,}000+2/6{,}100$. The [locked statement](Statement.lean)
uses the paired rates before taking a maximum over parity patterns.
It allows different events to charge the same quartet.

$$
A=\frac{E+0.015M+0.012F+u(T-S)+vS}{T}
 =\frac{8{,}219{,}454{,}142{,}397}{2{,}826{,}111{,}456{,}000{,}000}.
$$

[`Comparison.cover`](pool/modules/Comparison.lean) checks all sixteen
combinations of flags. A quartet in $E$ costs one. On the remaining
marked quartets the rate is $86/6100+1/78$ for $F$ and $87/6100$
otherwise. An unmarked quartet costs $v$ on a split and $u$ otherwise.
The additive expression dominates these case prices pointwise.

[`Counter.exact_allowance` and `Counter.impossible_2908397`](pool/modules/CounterThreshold.lean)
establish the fraction and the failed lower target.
[`Referee.threshold`](pool/modules/Ceilings.lean) proves
$\,\text{Goal}(n)\iff 2{,}908{,}398\le n\,$ for every natural number $n$.
The threshold is sharp for $A$ alone. The weighted case average
can be smaller because $A$ retains overlapping charges.

[`Pricing.old_quotes`](pool/modules/Tariff.lean) checks the original
ceilings. [`Referee.response_ceiling`, `Referee.direct_ceiling` and `Referee.rounded_input`](pool/modules/Ceilings.lean)
certify the new prices from the [eight digit rows](pool/modules/TariffInputs.lean).
Using $A$ or rounding it up to $0.002908398$ gives the same two ceilings.
The [price replay](tariff.log) also reports the intermediate bounds.

## Replay

Use Python 3.11 or later with NumPy, a C11 compiler, Bash and the
repository's Lean 4.36.0 toolchain installed through Elan. From the
ArkLib root with Mathlib built, run

```sh
lake build axiomsweep
cd research/akita-completeness/quartet
bash check.sh --kernel
```

The [script](check.sh) checks the source digests, reruns the previous
paired calculation and compares [generated rates](tariff.py) with
the accepted Lean input. [The independent replay](replay.py) enumerates
all $128^4$ ordered quartets in C. It checks the marked complement
by extracting the degree-four coefficient of
$\prod_a(1+8w_a z+28w_a^2z^2)$ and multiplying by $4!$.
The [Lean probe](checks/Probe.lean) checks 24,815 test cases,
5,668 representatives with multiplicities covering all ordered draws,
and 212 price cases against Python. See [replay.log](replay.log).

[The controls](controls.py) exercise both admission and verification
on isolated pools. The [judge](judge.py) checks the pinned statement,
rebuilds in [index order](pool/INDEX.tsv) in a new directory, compares
headline theorem types and checks transitive axioms for every declaration.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
`--kernel` additionally replays one combined import and its dependencies
from an empty environment with `leanchecker --fresh`.

## Using the pool

Run `python3 -B judge.py --prepare` after a fresh checkout to restore
the read-only sources and build the local `pool/build` cache. Put
that directory on `LEAN_PATH` alongside the built dependencies.
Use the module names in the index, for example `import Pool.Ceilings`.
Read the index again after each lemma. Work in a separate directory
and submit a new CamelCase file with a unique declaration namespace.

```sh
pool/submit.sh /path/to/NewLemma.lean 'Result proved by PairedLanes.MyRoute.newLemma.'
```

Each note names a theorem in that module. Only Mathlib, `Statement`
and accepted pool modules may be imported. The source filter checks
the entire file, including comments. It rejects proof placeholders,
new axioms, native evaluation, metaprogramming and options other than
positive heartbeat or recursion limits. Compilation treats warnings
as errors. These checks assume cooperative local contributors.

Admission holds an exclusive lock. It reuses compiled files only
when the source, toolchain, dependency manifest and object hashes
agree. A successful submission publishes the read-only source, build
and index entry. The independent judge always rebuilds from source.
Use `python3 -B judge.py --partial` for an unfinished pool or
`python3 -B judge.py --optimal` for all final certificates.
