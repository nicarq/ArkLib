# Comparisons when the prefix can still vary

The root ranks may be as small as **one**. With every row active, the equal-row example below gives **.001454909** for the joint probability of reaching L3 and exhausting 4,096 attempts. With up to 47 inactive rows the same test gives **.002379460**. The conditions concern which setup entries can still vary after the ordinary products. The unrestricted .004 target remains open.

Use the [shared ideal setup](../../historymass/README.md#experiment) for a fixed admitted root and ordinary query. Keep all repeated addresses, six radix-eight slots at L0, selection and retry rules, original guards and stops, and the [73,231-byte plan](../../refs/schedule-catalog.tsv#L94). Here $M$ is the 1,024 by 2,560 matrix of root digits over $F[X]/(X^{2048}+1)$, $F=\mathbb F_q$, $q=2^{32}-99$. A row is active if some entry in that row is nonzero. An early column is one with index in $[0,213)$.

## A test before the later masks

Take one raw L0 proposal, keeping passage. Write $T_0=MU$ on the shared setup U. At fixed $T_0$, consider the F-linear changes of U preserving $T_0$ and the [ordinary products](../strips/repair.md) A0, D0 and all eight B0 products, before the binary stages. The B0 multipliers are determined by $T_0$. The other maps are fixed by M, the query and the earlier coins. Retain a tape if the variations project onto every coordinate of the indicated entries together, with no restriction on those coordinates.

* **Joint** uses the first 640 big setup entries.
* **Marginal** tests each $[0,256)\cup[64a,64a+64)$, $0\le a<10$, separately. Require all ten projections to be onto.

For either test write p for the raw probability of L0 passage and **failure of that test**. Choose the test before drawing the setup. For each row of the table, add $(1000421/995000)p$ to the indicated upper bound on $\Pr[H_3]$. This coefficient includes both selections. It is enough to test the rank of a matrix over F with observations fixed by the raw prefix. There is no assumption of independence of other observations.

| Test | Early column activity | All 1,024 active | At least 977 active |
|---|---|---:|---:|
| Joint | Any | .001454909 | .002379460 |
| Joint | Some active early column | .001244145 | .002058545 |
| Marginal | Any | .001930799 | .003111404 |
| Marginal | Some active early column | .001682924 | .002751225 |

In particular $p=0$ suffices in each case. With at least 977 active and no column activity restriction, $p\le .00161$ is sufficient on the joint line. The proof can use different lifts on the different targets in the marginal test. The marginal argument uses only one output at a time.

## When no probability charge is needed

For each $j<640$ suppose the following hold.

1. Choose a companion $j'\in[640,1408)$. At each of its eight width-256 pieces the B0 multipliers agree with those of j **in each band** for every $T_0=MU$. Require the same agreement on D0. Equality of the responsible root rows and of the respective digit positions suffices.
2. $M[:,j]-M[:,j']$ lies in the F-span of the columns with indices 1,408 through 2,559, where each big entry is taken coefficientwise.

Then the joint test always succeeds. Make any change at j, its opposite at $j'$, and use the chosen scalar relation to correct the column sum on the remote entries. These changes preserve $T_0$. They preserve the ordinary A0 product as well. Indeed its other multipliers are the L0 ring response computed with the fixed masks. The same scalar column relation holds on that response in the ring, hence also coefficientwise in its degree-below-2,048 representative. The ordinary products with the changes therefore sum to zero before reduction. The B0 and D0 changes cancel by the first condition. Remote entries enter neither product. Changes can be added even when several j use the same companion.

For instance suppose $M[i+64,:]=M[i,:]$ whenever both labels exist. Choose $j'=j+704$. Each B0 reading moves ahead 64 labels within its band, with the same digit slice. Each D0 reading moves ahead 512 labels, retaining its digit. Root partials of equal rows are equal for the same opening query. [The placement check](prefix_layout.log) and [PairedPrefix.layout](../pool/modules/PairedPrefix.lean) cover every piece. Only the second condition remains. It holds if each early and companion column is in that scalar span or if the two are identical.

As a concrete family take any $1\le r\le64$. At label i place a single constant 1 at column $1408+((i\bmod64)\bmod r)$. All other entries are zero. These digits are admissible in the [five-column representation](../../maskrank/README.md). Every row is active and both ranks equal r. For an early active column one can also copy column 1,408 into column zero, giving a change of the same input family that satisfies the same test.

The joint test can fail even when every row is active. For example put a constant 1 in column zero of every row and zeros elsewhere. Then $T_0$ fixes the entire first big setup entry. Here p charges all L0 passes. The calculation gives no useful unrestricted guarantee for that example.

## Verification

[The first 29 blocks](prefix.md), [the last ten images](opening.md) and [the fee computation](fees.md) give the argument. Run `bash pooledcost/check.sh --kernel` in the [research directory](../../README.md). In addition to the layout checks, [PairedPrefix](../pool/modules/PairedPrefix.lean) checks the additive lift and the resulting finite uniform law. [OpeningTranslation](../pool/modules/OpeningTranslation.lean) checks cancellation on the retained fibers, the squared-bias arithmetic and the final fee implication for the first line through 47 inactive rows. The physical identifications, rank tests and numerical price calculations still need the written proof and finite checks.
