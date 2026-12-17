# Consecutive blocks with a fully occupied high row

**Historical calculations.** The earlier model encoded the root response with radix 128. The schedule uses radix 8. See the [correction and revised scope](../reference/README.md#correction-to-the-root-response) and [seven recomputed cases](../reference/recheck.tsv). Other affected numerical examples in this archive require separate verification.

[Projection proof](projection.md) · [Original control](../moving/argument.md#two-reasons-the-general-claim-remains-open) · [Verification](review.md)

The earlier certificate failed on consecutive blocks 29–34. The [same root, setup, points and first proposals](input.sha256) now pass both rank tests and the energy calculation. The conditional lower bound for full image rank and L3 and L4 nonce success on the original observation class is **99.9481%**. The [fp32 dense direct 30-variable schedule](../refs/schedule-catalog.tsv#L94) still specifies **73,231 bytes**. All changes are in private mathematical analysis and checking tools.

## Why this works

The first compression uses every setup position of one later matrix row. Freezing those entries had discarded 25 possible images. Instead keep the 511 coefficients of the earlier ordinary polynomial product fixed. Given any desired change to the later images, first realize that change, then cancel its effect on the earlier product using directions that leave the later images alone. The four directions found in the original case supply 128, 128, 128 and 127 independent adjustments through their shifts. An independent calculation checked the ordinary product and all 25 image directions. In a full prefix replay the change to one image was exactly 1, all 299 other images stayed fixed and all tested earlier observations matched.

The later low setup calculation also needed a different order. It can account for a compression output in group 5 before deciding the two groups occupied by earlier row 66. The [projection proof](projection.md) explains why this preserves both earlier products and shared observations.

## Two series of checks

For six consecutive blocks the B0 reads by themselves can cover a full high row only at the following eight starts. This address claim is [proved in Lean](Projection.lean). The first series holds the original signs, inner positions, setup and early coins fixed. The second uses one new independent seed per start after fixing the solver. All 16 examples passed. Each entry is a conditional probability bound for a passing observation class. None is a sample estimate of the chance that a random prefix passes.

| Block range | Images restored | Independent high images after correction | Original series | Fresh series |
|---|---:|---:|---:|---:|
| 29–34 | 25 | 125 | 99.9481% | 99.9488% |
| 157–162 | 26 | 130 | 99.9372% | 99.9368% |
| 285–290 | 26 | 130 | 99.9425% | 99.9400% |
| 413–418 | 26 | 130 | 99.9386% | 99.9438% |
| 541–546 | 26 | 130 | 99.9405% | 99.9422% |
| 669–674 | 26 | 130 | 99.9384% | 99.9429% |
| 797–802 | 27 | 135 | 99.9326% | 99.9364% |
| 925–930 | 26 | 130 | 99.9386% | 99.9457% |

Each of the 512 response positions received at least one fresh input. The frozen-source hashes and all per-case records are linked in the [verification notes](review.md).

## Scope of the guarantee

In the [earlier direct ideal experiment](../moving/energy.md), the sufficient conditions below give a common lower bound of **99.9037%**. Fix the early observations, with encodable initial proposals, nonzero tensor factor, the high correction and all low rank tests passing. Require full 512-position coverage, the affine tests, the stated energy envelope, the independent remaining tape and the same ideal L3 and filtered L4 sampler assumptions. This conditional result allows arbitrary signed inner placements in the six-block family that meet the conditions. There is no requirement to use any of the tested seeds.

No bound has been proved on the probability of satisfying all those earlier conditions. Testing every possible fully covered B0 window does not test every possible input, setup or challenge history. Other placements can block a row through a combination of A0, B0 and D0 reads. The previous [aligned example](../moving/controls/aligned.log) has a structurally missing witness row. It remains open, along with unrestricted dense witnesses and unconditional completeness at the published size.
