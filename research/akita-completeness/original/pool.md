# Admission with the published rounded mask sampler

**Hypotheses removed for every input.** [Stock.filtered_admission](PoolAdmission.lean) now derives the mask comparison and mean for the original pooled sampler at L4, L5 and terminal. [Incidence.annulus128](ShellAnnulus.lean) proves the single-frequency count with no hypotheses. [The two-circle calculation](incidence.md) provides a separate integer check.

## What is checked in Lean

All theorem names in this section are under `AkitaOriginal.Stock`. They refer to [the frozen coefficients and coins](Challenge.lean).

* [cosTable_error](RootTable.lean) bounds all 256 table entries to one unit at scale 2⁴⁸. [rounded_sandwich](StockRounded.lean) places the exact integer decision on signed, weight-31 rows between the strict inner spectral threshold 13−351/2⁴⁸ and the outer threshold 13. The proof includes the other 64 frequencies by conjugation.
* [stock_accepts](PoolMasks.lean) also handles rejection of out-of-range ranks among all 130-bit candidate words. [stockPool_selected](PoolMasks.lean) takes the first required passing rows in list order. [response_selected](PoolMasks.lean) identifies the whole response. A mask is represented by a function on natural indices, and the result makes no claim about unused positions beyond the block count or row width. The comparison applies to any event on the response at a fixed source.
* [pool_runout](PoolPrices.lean) bounds failure to fill one pool by 2⁻⁷⁹ at each of L4, L5 and terminal, without the thin-annulus estimate or any property of the source. [zero_exhaustion](Zero.lean) therefore gives at most 2^(−79·4096) per level for the zero table and every query, with no sampler premise.
* [raw_transfer](PoolTransfer.lean) applies [core_law](PoolBridge.lean) to `stockFilter` and `Incidence.annulus128`. The inner fraction is at least 99909/100000 among accepted candidates. For W = 8, 7 or 5 the chance of filling the pool with W inner rows is at least (1−2⁻⁷⁹)(99909/100000)ᵂ ≥ .9927. [inner_transfer](PoolTransfer.lean) therefore lower bounds the actual probability of a response event, including successful pool selection, by .9927 times its probability for independent uniform inner masks.
* [centered_mean](PoolEnergy.lean) proves expected energy exactly 31 times the fixed source energy on that inner product distribution. [The second moment calculation](PoolMean.lean) uses isotropy within each row and independent draws across rows. This assertion does not assume that the rounded accepted set itself is isotropic. It requires no distributional assumption on the witness and no annulus estimate.
* [fourth_range_unconditional](PoolFourth.lean) bounds the probability of **any** coefficient overflow by .000875 at every reached L4 source on the inner tuple. [fourth_range_cut](PoolFourth.lean) improves this to .000213 under the existing source-energy test. [fourth_admission](PoolFourth.lean) therefore removes the range hypothesis at L4. These range results need neither the annulus count nor a rank test.
* [terminal_range_loss](PoolAdmission.lean) removes the terminal range test for all reached witnesses. A balanced radix-64 digit has magnitude at most 32, a packed entry at most 64, and each of the five rows contributes at most 31·64 per output coefficient on the inner masks. The resulting 9,920 bound fits the signed range. [terminal_admits](StockPayload.lean) handles the payload from the existing cap.

The build reuses the standalone [Filter](../offset/lean-plan/Filter.lean) and [Annulus](../offset/lean-plan/Annulus.lean) finite counting results and the colex bijection extracted by [check.py](check.py). The original recursion, setup, proposal tables, acceptance predicate and first-passing rule are unchanged.

## L4 range calculation

[third_binary](EarlyCells.lean) identifies every raw entry from 227,840 onward as a negative bit or padding. The last of the eight rows starts at 229,376. [fourth_cells](PoolDigits.lean) proves that each cell in that row has squared norm at most 224. The other seven rows have at most 57,344 per cell. All physical coefficients have magnitude at most 32.

[core_mgf](PoolSupport.lean) sums the independent signs on each support and applies Maclaurin's inequality to the support average. [ShellBound.inner_mass](../offset/minimal/ShellBound.lean) costs at most 20/13 per row for the move to the inner distribution. This count uses the standalone [shell certificate](../offset/minimal/shell.py), imported against the published shell definitions. There are no offsets in the calculation.

At either tilt ±1/48 and cell energy e, [cell_mgf](PoolSecant.lean) gives the factor (20/13)·(1+.2306e/131072)³¹. Apply the arithmetic-geometric mean inequality to the first seven factors and a secant to the resulting 217th power. Use the 224 bound in the final row. For total source energy E, summing [the two tails](PoolTail.lean) at 2016 and −2081 over 128 positions in each column gives at most

    128 · (725 / 10²¹) · 32 · (256 + 1150000000 E / 401408).

[The final bound](PoolFourth.lean) uses E ≤ 25,033,103 for .000213, or E ≤ 28,000,000 for .000239. Even without an energy assumption the cell bounds alone give .000875. These are single-attempt overflow bounds under the independent inner masks. They do not imply a probability for the energy test.

## Remaining work

For a fixed actual source x, write Y for the response energy minus 31 times the source energy on the independent inner tuple. The remaining sufficient premises for admission at least 1/40 are

1. The source cap test 31·energy(x) ≤ cap.
2. E[Y⁴] ≤ 16.5 E[Y²]². [The uniform fourth-moment argument](uniform/uniform.md) is a written proof with arithmetic checks.
3. At L5 alone, inner mass of Y≤0 and a range failure at most .002937.


The first and third tests depend on the reached source. The [budget](assembly.md) requires estimates over actual selected histories. Admission on qualifying sources leaves the mass and retry cost of the remaining histories to be bounded.
