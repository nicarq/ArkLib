# Comparing a failure probability under a shared setup

[The finite transfer lemmas](../Replica.lean) separate two effects often conflated when comparing the original experiment with a uniform grid. The ideas are the collision comparison in [ePrint 2011/088, p. 9](https://eprint.iacr.org/2011/088.pdf#page=9) and the sharing in [ePrint 2026/269, p. 57](https://eprint.iacr.org/2026/269.pdf#page=57). The following statements have independent Lean proofs.

Use nonempty finite sets and uniform independent random variables X, X′, Z and Y. The real reading is g(X,Z) in a set of size N, while Y denotes the reference reading on this same set. For instance, Z can include already exposed independent coordinates of the tape, X the free coordinates and f a failure score between zero and one. Conditional on each Z the two completions use distinct, independent draws of X. They **share Z**. Neither the law of a selected nonce nor the law of a reused tape is replaced by fresh randomness.

Let β = E f(Y,Z), P = E f(g(X,Z),Z) and

    χ = N · Pr[g(X,Z) = g(X′,Z)] − 1.

Then

    (P−β)² ≤ χ · E_Z Var_Y[f(Y,Z)] ≤ χ · β.

In particular, β ≤ 2⁻¹⁵⁰ and χ ≤ 2⁻¹²⁴ would give P ≤ 2⁻¹⁵⁰+2⁻¹³⁷ < 2⁻¹³⁶. An additive total variation estimate at the same collision price loses the factor √β. This is a sufficient target for a small readout. It is **not** an estimate of χ for the whole Akita witness.

* `conditional_replica` gives E_Z(E_X h)² = E[h(X,Z)h(X′,Z)] for arbitrary real h. Independent Z in the second factor would erase the variance of conditional means.
* `test_transfer` uses a density r with mean one on every Z section and centers f separately there. `bounded_test_transfer` uses 0 ≤ f ≤ 1.
* `fiberDensity`, `pullback_density`, `density_mean` and `collision_excess` evaluate the density and its squared distance from one by counting preimages. `collision_transfer` proves the end-to-end squared inequality with χ and β for the given finite model.

## What to compare

On a fixed affine leaf, a uniform image of codimension d over F_q has collision excess qᵈ−1 relative to the whole space. Even one missing scalar direction can spoil a small χ claim. For a repeated row, deleting its copy from the reference reading and using the same value twice in f instead gives χ=0 whenever the remaining reading is uniform. For an affine family use a basis of the actual image. Any deterministic offsets, duplications, earlier decisions and auxiliary readings needed to evaluate the event must still be part of the reconstruction. The tail under that new reference must be computed with the reconstructed values.

One can use the inequality separately on different affine leaves with different dimensions, then average. The average of √(χ_z β_z) is at most √(Eχ_z Eβ_z) by Cauchy–Schwarz. A leaf determined by nonlinear observations, such as the first passing nonce, requires proving the claimed completion law or retaining the selection weight in the test. Conditional expectations of unbounded exponential tilts do not qualify for the last inequality. Apply it to the actual event or a clipped score. When dividing a selected-event weight by an admission floor, charge the division explicitly.

The [marginal calculation](marginal.md) uses a stronger exact alternative. It proves uniformity of each small projection on its own leaf, expands a polynomial of bounded degree and bounds the resulting event before subsequent selection. The [periodic example](repeated.md) exhibits a different comparison with fewer truly free variables than nominal products.
