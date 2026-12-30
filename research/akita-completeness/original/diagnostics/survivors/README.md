# Surviving L3 edges on the original earlier law

The target is E[K] ≤ 4056/2¹⁵⁰ after the [score tests](../sign_score.md) and [repeated deletions](../explorations/core.md). Baseline `39b579a35`. The [assignments](methods.tsv) separate contributions by method. All entries retain the original shared setup, fresh proposal measure with failed paths priced at zero, first-passing law and later-stage accounting. Numbers for different approaches are alternatives unless explicitly combined.

## Decision and scope

1. **Use the actual masks in the earlier comparisons.** The [single and paired grids](../survivor_mean.md) and [integrated support calculation](../survivor_load.md) pay for large starting excesses on eligible positions and retain deterministic caps elsewhere. Notes 27 and 33 contribute different refinements. The exact histogram supersedes the coarser support calculation in 33. Note 49 is a tighter alternative to the single whole-grid cutoff. Notes 40 and 48 are combined only at the rates in the [joint accounting](../survivor_load.md#combining-actual-earlier-comparisons). The other payments are separate options. In particular 19 and 35 would make different analysis choices before computing the survivors.
2. **Keep the original common sign vector.** The [projection obstruction](../survivor_obstruction.md) demonstrates a budget-sized difference even with 155-column marginals fixed. The real letter test excludes both synthetic laws. This is a limitation of the relaxation. It does not set a minimum projection order for the actual folds.
3. **Price the remaining sign movements on the original good submeasure.** The goal is E[K·1_good] ≤ 4054/2¹⁵⁰, including sparse inputs and every residual rank. Note 44 separates a mixed price difference from an additive price tail. Start with the latter at residual rank zero. Dropping the common signed sums there loses exactly the kind of information illustrated by the obstruction. No numerical bound for the residual expectation is claimed.

Entries marked payment prove an upper bound on a specified part. A conditional or structural result supplies an implication, not a discharge of its premise. Counts and impossibility results refer to the models named in their notes. Each note records its own Denseon and Graphify discovery query or result. Search matches are not proof evidence.

## Reproduction

From the original directory with the existing Lean toolchain, mathlib packages and C++17 compiler, run the following. The first command runs code in the reviewed notes. Like the other checks, it requires a trusted checkout.

```sh
python3 -B diagnostics/survivors/replay.py
python3 -B diagnostics/sign_center.py
python3 -B diagnostics/survivor_mean.py
python3 -B diagnostics/survivor_load.py
python3 -B diagnostics/survivor_pairs.py
python3 -B diagnostics/survivor_odd.py
python3 -B diagnostics/survivor_obstruction.py
```

After the [original check](../../RESULTS.md#reproduce-the-checks) has populated its output directory, verify both standalone files. They contain private lemmas and nine axiom reports. The original comparator remains unchanged.

```sh
export LEAN_PATH="/tmp/akita-original-check/lean:$(printf '%s:' "$PWD"/../../../.lake/packages/*/.lake/build/lib/lean)"
lean -j2 -DautoImplicit=false -DwarningAsError=true diagnostics/SurvivorMean.lean
lean -j2 -DautoImplicit=false -DwarningAsError=true diagnostics/SurvivorAtom.lean
```

## Research ledger

| Batch | Note | Scope | Contribution and limit |
|---|---|---|---|
| 1 | [01](01.md) | Sharp count | At nine grids the large-mean pairs drop from 3243 to 3051. Sparse edges remain. |
| 1 | [02](02.md) | Conditional | A second moment needs only pairs differing on at least 29 supports. Their gated intersection remains. |
| 1 | [03](03.md) | Structure | A thin cell of survivors for one edge must be a flat. Bounding earlier cells admitting flats remains open. |
| 2 | [04](04.md) | Payment | Excessive low means can occur in at most ten cells per whole grid and seven per partial grid outside a paid event. |
| 2 | [05](05.md) | Conditional | A permutation-chain bound uses the compulsory omission to limit compatible image readings. |
| 2 | [06](06.md) | Sharp cost | A capped vertex cover rules out additional high-demand stars using one common support. |
| 3 | [07](07.md) | Payment | Repeated projections on an earlier grid admit a uniform forest bound after adaptive coordinate choice. |
| 3 | [08](08.md) | Structure | Counting absent donors before the L1 masks reduces high mean envelopes on sparse earlier data. |
| 3 | [09](09.md) | Payment | For qualifying earlier pairs the true joint low and middle words have a separation certificate. Forecast coverage still matters. |
| 4 | [10](10.md) | Payment | Adaptive ranks price unusually concentrated L1 choices. Corrected the initial 30-row count to all 110 actual words. |
| 4 | [11](11.md) | Payment | A trigonometric condition on five donors plus parity information controls the low mean before supports. |
| 4 | [12](12.md) | Payment | Simultaneous signed rotation coincidences within an earlier product are rare. Cross-product relations remain. |
| 5 | [13](13.md) | Conditional | Cover expensive offset cells with different independent pivots. Projection costs remain. |
| 5 | [14](14.md) | Demand | Sort letter multiplicities by sign prefix to bound the number of compatible hits. Joint alignment remains. |
| 5 | [15](15.md) | Conditional | Use elementary symmetric prices on sparse affine projections. The projected moments still need bounds. |
| 6 | [16](16.md) | Demand | Large stars force center excess after a matching charge. Low-demand edges remain. |
| 6 | [17](17.md) | Payment | Prune sparse sign and support rectangles for a separate charge. Frequent rectangles remain. |
| 6 | [18](18.md) | Demand | Missing groups reduce the high mean. Even the best relaxed maximum exceeds the threshold. |
| 7 | [19](19.md) | Alternative | A geometric tilt grid controls interpolation except for very small deficits at ties. It changes the analysis score. |
| 7 | [20](20.md) | Conditional | Predictable cap matching gives a convex bound. Overflow still needs a tail estimate. |
| 7 | [21](21.md) | Payment | All row pairs need many support choices after a paid restriction. Their joint charge remains open. |
| 8 | [22](22.md) | Conditional | Integrate penalized matchings without repeatedly spending the same endpoint budget. Deficits remain. |
| 8 | [23](23.md) | Payment | For small label groups remove charges without local sign alternatives at fixed row weights. Dense lists remain. |
| 8 | [24](24.md) | Payment | Gaussian minors bound new scalar packet relations. Native relations still persist. |
| 9 | [25](25.md) | Payment | Two opening variables give a sharp fiber count on spanning leaves. Other leaves and unlisted values remain. |
| 9 | [26](26.md) | Payment | Bound prescribed transverse intersections of determinant tests. Rank-deficient tangencies remain. |
| 9 | [27](27.md) | Sharper grid | Count parity pairs by shifts to reduce the single-grid caps. Sign deviations remain. |
| 10 | [28](28.md) | Conditional | One quadratic statistic accounts jointly for all edge counts. Its earlier moments remain. |
| 10 | [29](29.md) | Obstruction | Equal packed columns force zero donors. Poincaré differences miss constant fibers. |
| 10 | [30](30.md) | Sharp count | Assign each high price slack once to a feasible column. The resulting mean still needs control. |
| 11 | [31](31.md) | Conditional | A nine-completion incidence bound preserves one edge across two blocks. Its mixed moment is unknown. |
| 11 | [32](32.md) | Structure | Sixteen frequent triples are necessary in each distance class. Their joint probabilities remain. |
| 11 | [33](33.md) | Sharper grid | Residue loads independently check the route used in survivor_load.py. Count this saving only once. |
| 12 | [34](34.md) | Conditional | Compare two price factors under a common residual shift. The autocorrelations still need bounds. |
| 12 | [35](35.md) | Alternative | Route interchangeable hits before score deletion. This depends on the chosen minimizer. |
| 12 | [36](36.md) | Sharp obstruction | Conditional marginals alone give a sharp price comparison. Actual coupling can improve it. |
| 13 | [37](37.md) | Sharp count | Physical low positions restrict simultaneous high demands by group. Smaller demands remain. |
| 13 | [38](38.md) | Structure | Combine support parity and sign rank to exclude boxes with too few possible energy labels. |
| 13 | [39](39.md) | Structure | Real margins must allow one shared shattered set of sign positions. Its occurrence is unpriced. |
| 14 | [40](40.md) | Payment | Odd coefficients across mask rows force large sign movement at fixed earlier data. Sparse cells remain. |
| 14 | [41](41.md) | Structure | Count exact native packet overlap thresholds. Uncertified residues stay in the average. |
| 14 | [42](42.md) | Obstruction | Sparse setup bets must pay for extreme completions on the same coins. Their incidence is unknown. |
| 15 | [43](43.md) | Conditional | A large edge probability constrains word biases. The hit need not bias any one word. |
| 15 | [44](44.md) | Conditional | Price shifts separate the mixed second moment from two marginal terms. Their costs remain. |
| 15 | [45](45.md) | Structure | Overlapping label projections bound compatible sign counts. The earlier multiplicities remain. |
| 16 | [46](46.md) | Conditional | Count high cells required by minimum graph rows. Their occurrence remains unbounded. |
| 16 | [47](47.md) | Conditional | Reserve high energies for the charged endpoints before bounding the remaining price. |
| 16 | [48](48.md) | Payment | Joint product comparisons cover two full groups at once. Large movements remain admissible. |
| 17 | [49](49.md) | Sharper grid | Exact translations reduce the whole-grid budget to 6872. The remaining paths are unpriced. |
| 17 | [50](50.md) | Sharp count | Shift the graph within its actual energy threshold. Reweighting by inverse first-passing factors preserves the mean. |
