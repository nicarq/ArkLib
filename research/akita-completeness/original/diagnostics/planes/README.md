# Joint digits on one sign proposal

The ten [assignments](methods.tsv) start from `db1e4014f`. Each uses the actual [column placement](../../columns.md), with a common sign for all uses of a tap. They investigate the remaining M in [the preceding test](../movement.md). New allowances in individual proposals are alternatives. The prior remains unnormalized and the first-passing weights are unchanged.

| Batch | Method | Deduction and remaining gap |
|---|---|---|
| 1 | [01](01.md) | A common raw quadratic penalty requires only 19 even and 18 odd letters. It still permits incompatible signs. |
| 1 | [02](02.md) | The asymmetric range fixes the orientation of extreme letters. Many smaller magnitudes keep both orientations. |
| 1 | [03](03.md) | Conditional counts eliminate incompatible maxima. A bound on all surviving joint counts is still needed. |
| 2 | [04](04.md) | A zero projection leaves three independent signs for low residues. This pays a particular large excursion at a separate cost. |
| 2 | [05](05.md) | Clipping off passage reduces a movement bound. The backwards recursion has exponential size without compression. |
| 2 | [06](06.md) | Pairing taps can certify dependence bounds through fractional matching. A cover of all charged edges is missing. |
| 3 | [07](07.md) | A small step range makes lower digits determine high digits. Wide steps remain. |
| 3 | [08](08.md) | Positive minimum row cost requires groups of responders. Their shared probability remains. |
| 3 | [09](09.md) | Conditional covariance certifies one extreme joint threshold at extra cost. Smaller energies remain. |
| 4 | [10](10.md) | A stopping score can hand over to conditional counting. The exact dense local peak is 24949, while the earlier grid excludes the replay. |

## What entered the combined argument

The [five-basis estimate](../joint_tilt.md) prices low labels and the full signed sum on the same proposal. It uses the simultaneous digit charge in 01 and conditions on low information as in 04. The projection in the final section uses the full covariance of the signed sums. Only the two new test families in that note are included in its accounting. The numerical alternatives of 04 and 09 would spend additional amounts and are excluded.

The [exact one-site comparison](../joint_tilt.md#even-exact-one-site-distributions-leave-a-gap) shows why multiplying or rearranging these separate laws cannot justify a joint probability. The calculation that excludes the synchronized assignments is a signed sum over many sites. It still leaves cancellations and unknown frequencies on the actual earlier data.

The most useful continuation combines 08 and 10. At a prefix p, write Y = y₀ + C′ε′ using the remaining tap columns. Label rows can be chosen from these columns under the same five-basis check. Translate the required raw inequalities by y₀. Use the signed projection bound on C′ε′ after fixing the new labels. If for each label z the actual remaining charge forces some inequality in a finite list, sum the tail bounds over that list, clip at one, then average over all labels. This gives a valid c(p) for 10. The list may depend on p and z, never on the unexposed signs beyond z. With no certified list take c(p) = 1. The hard step is to cover actual responding groups from 08 at small total cost even when the aggregate signed displacement cancels. The alternatives in 10 avoid paying for every starting depth separately.

Run `python3 -I -B diagnostics/planes/replay.py` from original to check all ten numerical blocks. For the two complete fold replays run `python3 -B diagnostics/joint_tilt.py` with NumPy and a C++20 compiler. The [search log](discovery.tsv) records the Denseon and Graphify queries and IACR identifiers for discovery. No mathematical claim relies on a search result.
