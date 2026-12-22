# Reached response and its multiplier

Use the [original response](../law.md). Paths to earlier results are relative to the [research directory](../../README.md).

For every admitted fixed request, under the sampler, placement and existing physical comparisons specified in [the proof](energy.md), the reached expectation satisfies
$$
  \mathbb E[1_{R_2}D]\le 11.832063256.
$$
The earlier bound in `pooledcost/coupled/README.md` is 11.893411201. This is a bound on a charge, which can exceed one. No assumption on root support, image rank, the query or the frequency of any input family was added. The new steps distinguish one versus both residues modulo eight in sparse cases, count the high input from E1 separately, and price each of 129 parity counts with degree-twelve moment certificates. An independent calculation checks all 224 new price classes.

[The multiplier proof](multiplier.md) uses the original centered prices. It bounds the reached integral of the multiplier by 1.052 if only the two image costs fit the diagnostic margin. More generally it gives a bound in terms of a quadratic statistic on the 124 unresolved images. For example, a reached squared energy deviation of at most 500,000 per plane suffices for a multiplier integral at most 3.769034171. A local affine comparison with pairwise independent words suffices for 1.974127020. Some parallel directions are allowed. A pure rank test with any nine unobserved words also suffices for a bound below four. [One 45-entry histogram](histogram.md) also suffices if its total variation from the stated reference is at most 0.00225. These conditions are unproved for general requests.

The shifted raw test uses the actual multiplier without a decorrelation assumption. For the 3,899,691 ppb reference, when the unresolved image costs vanish, it suffices that the raw mean above a normalized cutoff of 30,000 ppb be at most 1,814 ppb. See [the formula and other cutoffs](multiplier.md#the-shifted-tail) and [exact arithmetic](cut.log). The example in [obstruction.log](obstruction.log) shows why the average multiplier alone cannot be used on an arbitrary concentrated response cost. It is an array test only.

## Experiment throughout

Use `historymass/README.md` under Experiment, `pooledcost/law.md`, `residualrank/response.md`, the six radix-eight L0 response digits of `reference/model.py` and the unchanged 73,231-byte direct fp32 schedule. Fix the admitted input and ordinary query before the ideal paged setup, preserving all reuse, mask and fresh-label laws, original retry limits, full first-success values and stops. At a reached L2 history the inner expectation uses a single prospective L2 proposal before selection with the same masks across channels and the same opening point across columns. The outer integral is a subprobability with the original reached masses. No normalization by reaching or passing is used.

Let $S=512\cdot10^9$, $M=509958579976$, $\alpha=3/5$, $\beta=37/25000$, $d=\alpha+\beta$, $\gamma=200/199$, $g=S-\alpha M$. Here $\beta$ is $\beta_0$ in `residualrank/response.md`. Use $V=\sum_j W_j$ and $Y=\min(S,\sum_j C_j)$ on enabled passes and zero elsewhere. Then
$$
 P=(Y-\alpha V)_+,\qquad U=(\mathbb E_m P-\beta V)_+,\qquad
 D=\frac{\gamma}{g}m(x_D) U.
$$
The inner subscript $m$ denotes the raw proposal. The multiplier function $m$ vanishes at $x_D\ge .99$, equals five for $.8<x_D<.99$ and equals $1/(1-x_D)$ for $x_D\le .8$. Use the original centered sum for $x_D$, including the rules for structural zeros, whole groups, split prices and residuals.

## Checks

[The shared experiment](../../leanpool/experiment.py) runs `narrow(work)` with the regenerated tariff. It checks the integer polynomial certificates without a solver, recomputes the multi-residue bound, and runs the [independent price and layout calculation](independent.log). To regenerate the candidate coefficients separately, use `python3 -Bu sharp.py --build` from this directory with R set to the research root and TARIFF to the regenerated prices file. This step uses floating point only to propose polynomials. The verifier checks every inequality exactly.

[ProjectionMultiplier](../pool/modules/ProjectionMultiplier.lean) has the clipped image reserve and its weighted version. [ShiftedTail](../pool/modules/ShiftedTail.lean) checks the shifted raw estimate and both numerical implications. [ResidualProjection](../pool/modules/ResidualProjection.lean) checks the quadratic image reserve, multiplier reduction, and two numerical bounds from residual budgets. [NarrowEnergy](../pool/modules/NarrowEnergy.lean) checks the final price integration, including the unconditional and optional multiplier versions. [TwoDigitProjection](../pool/modules/TwoDigitProjection.lean) checks the two-digit reduction. Earlier exploratory module [RankedCharges](../pool/modules/RankedCharges.lean) uses a weaker price estimate and is superseded here. The proofs also use `PooledColumns.proposal_line`, `PhysicalCap.after_credit`, `RawCost.mult_limits`, `RawCost.factor_nonneg` and the supporting results cited in the proofs. The finite Lean results start from explicit numerical or pointwise hypotheses. The physical comparisons, counts, selection and finite arithmetic connecting those hypotheses to the sampler have written proofs and external checks.
