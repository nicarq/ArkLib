# T₂ incidence by column covers in the two-row proof

The half-coverage condition below can be replaced on a common uniform affine fiber by the [two-copy criterion](hblcheck.md), with one slope per whole tile. [Shear.affine_comparison](../Shear.lean) proves the required inequality. Either route still needs its stated hypotheses through the prior observations.

Use tworow.md at T=86 or 92, writing t=T/1000 for energies in millions. Keep its affine comparison through the two free rows and the binary suffix. Use the independent binary grid or any binary comparison independent of the T₂ readings below. Keep U+Δ≤1166000. The prospective x at L3 is fresh, with its selection factor charged separately. All extra exceptions are for bounded events before this factor.

Freeze X₂, the actual Z₂ and O₂, the comparison binary data and any additionally recorded T₂ products. The two free rows already contribute packed logical means in A. Besides those, designate up to 172 unrecorded T₂ products. The choices must be fixed before seeing these products or x. Group them by tile, with tile (30+i) mod 64 for product i. Each tile occupies eight whole columns in all affected rows. Assume a distribution on sets of tiles such that

* each tile occurs with probability at least 1/2,
* for each set of positive weight, its designated readings are jointly uniform field words conditional on the frozen data.

Only a marginal comparison on each set is needed. For example, it suffices that the affine rank of each projected set is full after recording the frozen products. The two free rows must still be free through **all** the designated readings as in tworow.md. Structural zeros or deterministic repetitions can be frozen, provided the projected laws hold on the resulting fiber. Do not condition on whether the designated readings yield passage. A uniform binary comparison obtained by eliminating V₂, then B₂, before the free rows is sufficient. An arbitrary binary function of the exterior in tworow.md need not give these conditional laws.

Write A₀ for A with each designated product replaced by its packed logical means, keeping any frozen products actual. Let G=A₀ᵀA₀/10⁶. Use the row shift, a, leading plane P of eigenvalue λ and remaining positive part H of fewplane.md. The following tests suffice:

    a≤615,    ‖H‖op≤3.05,    tr H≤130,    tr H²≤84,
    max Hᵢᵢ≤.16,    ∑ Hᵢᵢ²≤18,
    plane shape and pinned/absent lower bounds of fewangle.md.

Under these tests, the earlier moment of tworow.md costs at most the following, apart from the same grid density factor already budgeted there and two exceptions below exp(−108) each.

| T | λ≤22 | 22.5 | 23 | 23.5 | 24 |
|---:|---:|---:|---:|---:|---:|
| 86 | 12.833 | 13.413 | 14.193 | 15.233 | 16.613 |
| 92 | 16.734 | 18.364 | 20.334 | 22.534 | 24.844 |

The last column at 92 does not by itself suffice. For unbounded a and λ replace the entry at a chosen λ ceiling L by the entry plus

    y (a−615) + 51 y (λ−L)₊,

where y=.09232 or .09927 respectively. Integrate its exponential over the frozen data. No hard upper bound on a or λ is needed for this version. Either way the other tests remain. More generally the proof below replaces the entire earlier moment by a usual G moment at y without the shape tests or the second exception. It claims no probability for the rank and G hypotheses on all inputs. Run tileprice.py with the modules of fewangle.md.

## Prospective frequency cutoff

At a fixed odd frequency let S be one mask transform without normalization. For all u≥0,

    E exp(u Re(eⁱᶿ S)) ≤ 2⁻⁹⁸ [z³¹] ∏ⱼ (1+z cosh(u rⱼ)),
    rⱼ = |cos(πj/128)|/cos(π/256),     0≤j<128.

First include every support rather than just the colex prefix, then draw independent signs. The full sum is invariant under rotations by π/128 since the frequency is odd. The unit disk lies inside the polygon on those directions of radius 1/cos(π/256), so convexity gives the bound for all directions. Denote its right side by F(u). The checker uses outward rational bounds on rⱼ from cosine through order 16. Its cosh series through order 60 uses twice the first omitted term for the tail.

Gaussian linearization in two dimensions with a₀=1/8 bounds E exp(a₀ |S|²) by the integral of u Z(u)/(2a₀), with Z(u)=F(u) exp(−u²/(4a₀)). For each interval of width h=1/4 up to R=12 use the larger u in the prefactor. F is log convex, and the quadratic exponent exceeds its chord by at most h²/(16a₀). Thus the trapezoid bound on Z times exp(h²/(16a₀)) suffices. Beyond R use the exact unrounded coefficient function at the start, bounded by the rounded one. To justify the continuation, in each fixed angle use the original unscaled full support moment at R before polygon enlargement. Its growth over another v≥0 is at most exp(31v) by the mask length. The resulting tail of the original radial integral is bounded by 2R Z(R)/(2a₀), since 31−R/(2a₀)≤−1 and R≥1.

The moment upper bound has logarithm below 59.536. For each column, the two complete nonfree rows and one of rows 6 and 11 contain all its designated products. There are at most two triples of rows, each with independent masks, and 64 frequencies up to conjugation. Therefore, except on prospective mass below exp(−108), every triple on every frequency has sum of three squared transforms at most 2340.

## Averaging over the designated readings

Thin the cover independently to exact inclusion 1/2. The weighted output in each column is a translation from A₀x plus the linear function of the designated centered digits there. Apply Hölder to the column exponentials with weights given by the cover distribution. Each set sees the sum over its own columns at twice the tilt. Each individual expectation may now use independent radix-16 grids. The total density factor is η to the power 128 times **half** the number of designated products, within the unused allocation of tworow.md.

Write M for the map from centered digits in any covered column to its weighted output at fixed x. By e4.md, tr(MMᵀ)=12152 per participating cell. Since the squared packing and output norms are both at most two, the frequency test gives ‖MMᵀ‖≤4·2340. The independent centered digits are subgaussian with variance proxy 85/4 as in e4.md. Put h=85/(4·10⁶), D=9360, b=4thD. Gaussian integration at 2t gives an exponent on the translation's squared norm at most 2t/(1−b) in millions. For the determinant use monotonicity of −log(1−v)/v up to b. Recombining the cover weights and including any columns without designated products gives the log price

    −958t + t·1376·12152 h·(−log(1−b))/b + log Eₓ exp(y xᵀGx)

with y rounded up from t/(1−b). The indicator of the frequency test may now be dropped. All original T₂ costs, including their joint interactions with earlier actual responses, are accounted for under the specified marginal laws.

Finally retain ‖Pᵀx‖²≤51 at additional prospective cost below exp(−108) using fewangle.md. Apply its formula to the last expectation with the displayed residual bounds. Nothing in this step conditions on x passing. The mean-only matrix tests and rank selection are made before either prospective test.
