# Up to five deficits with four local tests

Use the [same fixed honest request, ordinary query and shared ideal setup](../deficit/README.md). Retain every label, setup address, mask and stopping rule, the six response slots at L0 and the [73,231-byte plan](../../refs/schedule-catalog.tsv#L94). Let $\Delta$ be the sum of the two row deficits of the root digit matrix from 1,024. In response block b let $\delta_b$ be the sum of the two deficits from 128 on the labels [touched by this block](../residues/shifts.md). Suppose
$$
 \delta_6,\delta_9\le3,\qquad\delta_7,\delta_8\le4 .
$$
Then the following bounds apply, with X and Y the [separated fees](../separate/README.md) on the reached subprobability.

| Global deficit at most | X | Y | Reaching L3 and exhausting all proposals |
|---:|---:|---:|---:|
| 4 | 0.001060207 | 0.002744458 | 0.003839121 |
| 5 | 0.001060207 | 0.002792692 | 0.003887597 |

There is no column deletion test. Up through three deficits [the earlier result](../deficit/README.md) already applies with no local tests. Neither argument gives the unrestricted bound.

## Improvements used

* [Shifting the ordinary equations](rotation.md) makes a full B0 substitution available in block 15. The calculation uses 256 shifts of a variation of the setup and holds through eight global deficits. Only the resulting dimensions enter the proof, without any requirement to draw shifted data.
* [Counting the occupied mask coordinates](prefixes.md) before pairing the two draws gives the bias estimate for block 29 through five deficits.
* Use the [same two-half comparison](../deficit/README.md#two-half-tests-on-a-single-image) where necessary in the twelve response blocks. The four local tests suffice for exponent 143 on all characters active on both components. The bound uses only the [local calculation](../residues/translation.md#counting-independent-adjacent-differences) with the indicated native deficit in each block.

## Prices

Use [the weight and error calculation](../deficit/README.md#weight-and-error-calculation) with the same 198 assignments, all 102 additional positions, $u=1$, $a=.600$ and the same polynomial P. [assignment.py](assignment.py) recomputes the upper count of required splits on the 24 possible omission patterns at each global cap. Limit each local deficit by its stated test. The count in a block may also be capped at the number of additional images there, four in blocks 0–5, 10 and 11, ten in the others. Padding the list of omissions and then capping each entry still gives an upper bound on every local deficit. There are at most 20 or 22 splits at the two caps.

Use the extra integer allowances $10^5(32,15,17,16,50)$. This yields denominators 814660356 and 818160356. Each unsplit response comparison costs the previous error at exponents 143 and 14. For a split the norm is at most $2^{120}$ on its two half terms together. The code adds the allowance $1.000421\cdot2^{120-143}$ to the earlier half price, leaving the old smaller positive allowance in place. For blocks 14, 15 and 29 use the respective exponents 96, 106 and 90 on all nonconstant characters. The 60 raw substitution losses are each below $2^{-160}$. On the last ten images pay also $2^{-26}+2^{-21}+2^{-120}$ per image in raw mass. Multiply these losses by 1.000421 before adding them to the other charges.

The [log](assignment.log) shows the split counts by block and the six prices in order. These are the prior groups, new groups, increase from splits, response Fourier error, later Fourier error and exclusions. The fee Y rounds up after summing the rational prices. Use [the estimate of X](../strips/README.md) and round up $10^{-9}+(200/199)(1/65536+X+Y)$.

[ChunkOrbit.injective](../pool/modules/ChunkOrbit.lean) verifies the finite-point argument under the nonroot and anti-periodicity conditions, and `rank` gives the dimension estimate for an injective list of maps on a linear observation kernel. The same module checks `extract` under the active and deleted counts and `budget` under the separated inequality and fee ceilings. The connection to the original probability experiment and the other rank, layout, bias and selection arguments are written proofs. Run `bash pooledcost/check.sh --kernel` from the research directory for the finite calculations and pool audit.
