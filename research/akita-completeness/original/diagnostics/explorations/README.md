# Unrestricted L3 research ledger

**The unrestricted theorem remains open.** [The joint exclusion](core.md) pays for assignments that can be eliminated by sparse sign or support tests, including at rank zero. The new estimate covers every deletion round together. It still requires an upper bound on the mass of the surviving sets.

The [50 assignments](methods.tsv) start from `154b85ee3`. Each linked note includes an argument, its limitations, a reduced check and discovery queries. Denseon and Graphify results served as leads. The deductions use the original definitions and explicit calculations. Entries are alternative tests. Only the combined calculation below allocates their costs.

## What remains to prove

Start with the integer charge C of [(75)](../sign_carry.md), sufficient for [(45)](../mask_bands.md). All exclusions act on the unnormalized three-proposal law with one shared setup. Keep the actual passing indicators, coverage, q₀, both prices and the minimum ordered count. The separate [(33) payment](../band_fit.md), first-passing law and retained L4–L6 costs are unchanged.

1. Use the [starting means](../sign_center.md) and [sign score tests](../sign_score.md) at `9946ebb88`. First mark the edges of a deterministic minimizing graph on the original required assignment. Remove paid edges without reoptimizing the graph. This costs less than 0.047 in units of 2⁻¹⁵⁰.
2. For each ordered edge selected and counted by the actual minimizing graph, apply the [joint exclusion](core.md) to that edge's indicator after step one. This costs at most 4.938 in the same units. Apply this once. No further payment for 06, 12, 30 or 31 is used.
3. Write K for the number of surviving charged edges. The sufficient remaining hypothesis is **E K ≤ 4056/2¹⁵⁰**. The coefficients add to less than 4061. The original score note at `15e2bebf5` used aggregate levels. The edge refinement in `de4d597d0` allows each alternative to be tested for the specific charge that it must witness.

Every survivor requires costly continuations for **that edge**, with unchanged earlier observations. There must be many with common supports, many with common signs and many with arbitrarily specified observations of the original response digits. The [digit argument](core.md#requiring-common-digits-on-continuations-of-the-same-edge) specifies the limits. The alternatives themselves avoid the paid events.

**Recommendation.** Bound the earlier probability of admitting these sets by using the actual offset and carry constraints together. For each candidate edge test the existence of many distinct continuations agreeing on selected low and middle digits, subject to the sign scores. On the same support, maximize the required endpoint excess for each edge over those continuations. A [fractional matching](../sign_score.md#a-common-constraint-on-charged-edges-across-sign-completions) of these demands must fit the earlier excess budget. Different edges may use different sign witnesses, but the excess budget is shared only at fixed support. For the dense replay at the sampled support, 172 disjoint pairs with large starting means require 2048520 against a budget of 75600. This places that support in an already paid grid exception. The difficult case is a persistent charge on only a few edges. Many continuations of one edge still supply just one endpoint constraint. One needs a bound on the probability of such persistence or a proof forcing more distinct demands under the actual earlier law. The [packed array calculation](../affine_pressure.md) and the [survival comparison](core.md#what-the-result-cannot-do) rule out a shortcut through an unrestricted packed input with a uniform price bound. The true earlier law makes that entire constructed family rare. No lower bound on protocol failure follows.

## Which ideas survive comparison

* **Counting.** [06](06.md) covers local multiplicity. [12](12.md) controls distant alternatives. [30](30.md) introduces support variation under the original colex distribution. [31](31.md) supplies the triangular dimension argument. They form one iterative estimate. [Packing](packing.md) records the weaker one-round calculation.
* **Moments.** [04](04.md), [05](05.md) and [22](22.md) study different moment relaxations. [Exact quadrature](quadrature.md) gives a common quantitative test for degree-limited polynomial majorants, with matching lower and upper bounds on a point. [36](36.md) instead works on moments of the integer price itself.
* **Evaluation.** [03](03.md) and [15](15.md) study path width and tensor rank for raw convolution. [33](33.md) permits merging after fixing carry residues. [21](21.md) optimizes within-letter digit constraints. The [stock projection test](projection.md) limits even exact independent-letter supports. These results leave room for algorithms retaining correlations between letters.
* **Aggregation.** [20](20.md) removes degree dependence after fixing a sorted price list. [34](34.md) rounds a row program. The forest discount in [39](39.md) and [46](46.md) is counted once as an argument about overlaps, with distinct applications to minimal violations and geometric faces.

## Reproduction

Run from the original challenge directory. The replay driver executes the reviewed Python blocks in the numbered notes in separate processes. Inspect these blocks as source code before running a modified checkout. The stock projection test rebuilds the original trace.

```sh
python3 -B diagnostics/explorations/replay.py
python3 -B diagnostics/sign_core.py
python3 -B diagnostics/sign_quadrature.py
python3 -B diagnostics/sign_projection.py
```

[The audit record](../../../../../.audit/l3-fifty.md) distinguishes private Lean implications, exact finite checks and written stock arguments.

## Results

The last column records what the method eliminates or why it stops. Written deductions have no Lean status unless explicitly identified. Each check was replayed independently of its author.

| Batch | Note | Scope | Finding |
|---|---|---|---|
| 1 | [01](01.md) | Conditional | Reversal pairs isolate the asymmetric correction. The enlarged event still needs pricing. |
| 1 | [02](02.md) | Relaxation | Dual weights and low values lose carry alignment for unconstrained coefficient rows. |
| 1 | [03](03.md) | Complexity | Direct carry incidence has width 31a on the stated setup event. Compression remains open. |
| 2 | [04](04.md) | Limit | Even optimal single linear Cantelli pays at least 1/1025 on nonempty events. |
| 2 | [05](05.md) | Conditional | Walsh levels plus total variance control a price miss with a rigorous remainder. |
| 2 | [06](06.md) | Payment | List packing prices excess over the eighth nearby charge at less than 2⁻¹⁵⁰. The nearby charge remains. |
| 3 | [07](07.md) | Relaxation | Closing a cycle changes the price despite identical 155-column marginals for unconstrained coefficients. |
| 3 | [08](08.md) | Payment | Matched conditional increments cost at most 2044/2¹⁵⁰. Unmatched hits need a prior bound. |
| 3 | [09](09.md) | Payment | Vanishing minors pay for small rank with large local image dimensions, leaving the other ranks. |
| 4 | [10](10.md) | Limit | Free translation of paired middle digits gives a half-cost floor above the fixed-energy cutoff. |
| 4 | [11](11.md) | Duality | Marginal divergences give the exact optimum of the specified Finner product test. |
| 4 | [12](12.md) | Payment | Krawtchouk positivity prices two large distant lists, complementing the local lists in 06. |
| 5 | [13](13.md) | Identity | Quadratic polarization computes the exact average bias after lifting low energies one bit. |
| 5 | [14](14.md) | Payment | A cosine sum certifies small projected sets when five rows qualify per character. |
| 5 | [15](15.md) | Complexity | Raw response tensors retain a large identity submatrix at a balanced letter cut. |
| 6 | [16](16.md) | Payment | Predictable carry lists cost little when the low map loses enough signs. |
| 6 | [17](17.md) | Structural | The 128-word comparison rules out three isolated letters under the specified restriction except for a paid tail. |
| 6 | [18](18.md) | Payment | Quadratic elimination gives a finite projected drift test at any positive tilt. |
| 7 | [19](19.md) | Duality | Two label collisions give a sharp bound on low-rank mass if both moments are known. |
| 7 | [20](20.md) | Identity | Sorted degree tails suffice within an ordered price list. The cost of summing the lists remains. |
| 7 | [21](21.md) | Pruning | Joint digit hulls improve on separate digit maxima. The [stock lower bound](projection.md) still applies. |
| 8 | [22](22.md) | Limit | Orthogonal arrays give a floor for quadratic majorants within a parity fiber. |
| 8 | [23](23.md) | Payment | Occupancy moments limit the mass of short lists of grouped sign counts at fixed row activity. |
| 8 | [24](24.md) | Conditional | Removing the sign diagonal gives an indefinite quadratic with a cubic Gaussian comparison. |
| 9 | [25](25.md) | Limit | Omitting any nonzero terminal frequency in a low-pass truncation costs over 100 units per column with uniform correction. |
| 9 | [26](26.md) | Identity | A subspace ratio gives the sharp contraction for random row projections of a label. |
| 9 | [27](27.md) | Payment | Two traces price high-digit hits with a determinant bound valid at singular covariance. |
| 10 | [28](28.md) | Payment | Sequential ratios price hits when the product of shared-sign corrections is small. |
| 10 | [29](29.md) | Limit | A single unconstrained translation for all draws can already exceed the budget at fixed offsets. |
| 10 | [30](30.md) | Law | Pairing optional sites gives at least 1785 linear signs except for less than 2⁻¹⁵⁰ in charge. |
| 11 | [31](31.md) | Payment | Triangular independence pays sparse charges across adaptive affine subspaces. |
| 11 | [32](32.md) | Identity | Seventeen thresholds give the sharp factor two for the integer count using tails alone. |
| 11 | [33](33.md) | Algorithm | Affine suffix spans characterize minimal carry states at a fixed residue and row order. |
| 12 | [34](34.md) | Algorithm | A separating mixture certifies row costs zero and one and bounds larger costs within nine. |
| 12 | [35](35.md) | Payment | The tilted scalar cutoff matters on passing letters only when the maximum coefficient is at most four. |
| 12 | [36](36.md) | Conditional | Adjacent integer roots improve a polynomial bound on the price lattice given suitable moments. |
| 13 | [37](37.md) | Payment | Exchangeable flips allow overlapping sign neighborhoods by splitting incoming mass. |
| 13 | [38](38.md) | Payment | Two dependent energy forecasts have a sharp joint small-ball bound from their intersection dimension. |
| 13 | [39](39.md) | Conditional | A forest of intersections reduces repeated charges from overlapping illegal sets. |
| 14 | [40](40.md) | Payment | Two independent opening restrictions can be priced after excluding common factors and identities. |
| 14 | [41](41.md) | Structural | A common parity check annihilating arbitrary inputs across 22 rows is rare. Structured inputs can have extra checks. |
| 14 | [42](42.md) | Identity | Passage weights give a sharp blockwise bound on tails of conditional fresh costs. |
| 15 | [43](43.md) | Payment | Increasing functions of squared digits avoid a density penalty on independent field words. |
| 15 | [44](44.md) | Limit | Coupling four origins by their sum alone still admits expensive middle completions on the rank-zero lift. |
| 15 | [45](45.md) | Payment | Predictable tap scores can be stopped at any crossing for a single charge. |
| 16 | [46](46.md) | Payment | Summing exposed faces bounds the zonotope boundary when each normal fixes enough signs. |
| 16 | [47](47.md) | Pruning | Exact lookup curvature excludes large dispersion around the stated offset means. |
| 16 | [48](48.md) | Payment | Integer projection rank and Hölder control near equality of rotated response cells on 22 qualifying rows. |
| 17 | [49](49.md) | Pruning | Discrete transport gives a joint bound on high digits given the low and middle histograms and allowed carries. |
| 17 | [50](50.md) | Identity | Additive subcube covers with a free bit cost twice the maximum independent-set weight. |
