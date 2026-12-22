# The low energy on all 512 columns

Use any admitted input and ordinary query fixed before the [honest shared setup](../../historymass/README.md#experiment), the original six radix-eight slots and the same **73,231-byte plan**. On reaching L2 draw one raw set of masks. Use the [low residue](../quotient/README.md) even on L2 failures. Earlier stops contribute zero. There is no division by reach.

For a side p write $L(p)$ for its weighted low-digit energy. Column j uses $L_j=L(p)+L(p+512)$ with $p=171j\bmod512$. The total $Z=\sum_j L_j$ satisfies the following estimates for **every fixed request**.

| Joint quantity on the reached law | Upper bound | Derivation |
|---|---:|---|
| $\int Z$ | **7,546,757** | [Group placements and earlier selection](assembly.md) |
| $\int (Z-13324544)_+$ | 0.172010321 | [Event estimates](events.md) |
| Mass with $Z\ge13496555$ | 0.000001 | [Aggregate calculation](aggregate.log) |
| Mass with $L_j\ge28193$ for any one specified j | 0.002161448 | [One pair](tail.md) |
| Mass with $\max_j L_j\ge28193$ | 0.016091616 | [All pairs](maximum.md) |

The first number lowers the [earlier bound](../quotient/assembly.log) of 8,388,219. Together with the [carried middle estimate](../carried/README.md), the reached integral of the sum of low and middle energies is at most **12,678,114**. These marginal energy estimates leave the joint probability of exhausting L3 open.

## The three-hit issue

The [ordinary-side proof](proof.md) uses support sampling followed by independent signs. A proposed three-hit inequality fails on magnitudes 1,1,2 with offset zero. [The enumerator](parity.log) finds 24 failures in 432 cases. Separate equal and mixed parities before averaging. This gives a lower bound of 3.834 on the mean count in both cases and retains the credit of 4,236 per side in a full group. [The consistency windows](consistency.md) supply a different credit.

[LowParity.cases_checked, witness and mixed](../pool/modules/LowParity.lean) check the sign formulas and the mixed-parity implication. [PackedLanes.lane and group](../pool/modules/PackedLanes.lean) convert the count and other assumed controls to a group bound. [VaryingDigit.consistency](../pool/modules/VaryingDigit.lean) gives the separate comparison under its digit hypotheses. [LowParity.selected](../pool/modules/LowParity.lean) uses the two earlier losses, conditional energy bound and first-success comparison. The physical identifications, placement arguments and probability estimates also use written proofs and integer calculations.

## Checks and source

Run `bash pooledcost/check.sh --kernel` from the [research root](../../README.md). The [driver](../../leanpool/experiment.py) checks both [the first placement scan](finalscan.log) and [the independent count](rescan.log), each with minimum credit 7,133,696. [The event table](aggregate.log) uses the conservative selected ceiling 7,546,758 in its mean constraints. Displayed floating point diagnostics are separate from the rational comparisons.

A local IACR Graphify search on conditioning and pairwise moments led to [Tight Constants in Talagrand's Boolean Convolution Inequality](https://eprint.iacr.org/2026/2032), page 39, Lemma 5.3. The frozen snapshot was `42e3510924888a4a21dbb5a8d8c09db639c15328f832146ea597e8d5511f19a2`. The useful step was exposing the component choices before averaging an independent selector. A union of congruence classes need not be an antichain. The bounds here use the actual support and sign counts.
