# Which earlier rows supply randomness to L3?

The [argument](argument.md) removes the setup dependence from the **charges for 104 of the 240 L2 partial-opening cells** on the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94). It also explains when repeated root blocks supply all 1,024 low response cells. No change to the protocol, parameters or retry rules is needed.

These results use the ideal setup and fresh-label model for each honest root and ordinary opening request fixed independently of the setup. The statements are joint with reaching the relevant stages. They allow zero, dense and rank-deficient roots.

| New conclusion | Scope |
|---|---|
| Each of the 13 whole blocks of T1 inputs has opening charge 0 or 4,816 per cell outside a quantified exception. | All roots. The choice uses the root, opening query and first accepted L0 proposal. The actual partial-opening energies can fluctuate. |
| The earlier low-digit moment estimate covers all 1,024 cells if at least 929 of the 1,024 root blocks are nonzero. | Any placement and any supported coefficients, even when all blocks are identical. Smaller supports use the [individual row test](argument.md#activating-the-low-digit-test). |
| As few as eight nonzero blocks in one column suffice for that same low-digit estimate. | The specified positions in [the layout](layout.txt). A different placement can leave classes uncovered. |
| At least 231 of the 300 T2 images qualify in the full plan. | Root digit matrix of rank at most one in **both** large CRT factors. The [rank table](argument.md#counting-eligible-t2-rows-by-local-rank) improves coverage through rank 14. The unrestricted minimum remains 90. |

The new probability costs together are below $2^{-284}$ after setup and early selection. The combined additive term in the [L3 bound](argument.md#probability-accounting) still fits $8.96324\cdot10^{-7}$. **This is an additive term.** The probability that both remaining scores are large is open, as is the distribution entering L4 after the first accepted L3 proposal. We cannot yet conclude that the advertised parameters have rigorous completeness.

## Checks

The [replay](replay.log) reproduces all eleven earlier witnesses and two [additional cases](results.tsv). In the eight-block repeated-column case, the old low-digit test covers zero cells and the new one covers 1,024. The full plan offers 237 image replacements. The single-entry example puts the earlier T0 reading on the very same setup polynomial that multiplies its digits at T1. The [rank calculation](argument.md#the-boundary-row) treats that dependency explicitly.

Run `bash shifts/replay.sh` from the research directory with the ArkLib package cache. The script checks [nine Lean declarations](axioms.log), [rational comparisons](bounds.tsv), finite-field enumerations, physical layout, prior input hashes and the two new replays. The Lean lemmas cover parts of the argument. The geometric degree bound, protocol instantiation and end-to-end probability calculation remain outside Lean. The [source notes](argument.md#sources-and-reproduction) distinguish the literature from the new calculations.
