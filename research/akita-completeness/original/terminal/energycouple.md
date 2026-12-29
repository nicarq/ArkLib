# Low energies and coupled Gram prices

Use the Full exterior law, hypotheses and exceptions of radial.md and tierprice.md, with actual Z₂, O₂, binary comparison cells and the fixed 2400 T₂ means. In particular retain the stated p₃, opening, image and grid hypotheses. Use the reference U+C₃≤705000 or the earlier-donor alternative where its prerequisites hold. Write E=E_Z+E_O, X₀=E−11155840. Neither argument in this note needs an earlier Z₂ grid. Run PYTHONPATH=../l3 python3 -B energycouple.py after the preceding scripts.

## A prefix subset without a moment test

If any row below holds, that part of the earlier subprobability can be omitted from all eight moment tests of tierprice.md at the single total cost exp(−96) on the target event. Make the decision on the stipulated exterior before varying any L3 masks or T₂ comparison digits. The operator is the **unshifted** positive semidefinite G in millions.

| E at most | Operator norm at most | Step |
|---:|---:|---:|
| 140000 | automatic | 58 |
| 500000 | 34 | 60 |
| 940000 | 32 | 62 |
| 1400000 | 30 | 64 |
| 2000000 | 28 | 68 |
| 2650000 | 26 | 72 |
| 3000000 | 25 | 74 |
| 3350000 | 24 | 76 |
| 3700000 | 23 | 78 |
| 4100000 | 22 | 80 |
| 4900000 | 20 | 84 |
| 5750000 | 18 | 88 |
| 6700000 | 16 | 96 |

Indeed tr G≤T=224(E+2400·56+192·224)/10⁶. Each eigenvalue occurs with even multiplicity by the quartet and conjugation rule of dualcert.md. Thus an operator upper bound L=T/2 is always valid. In particular the first row covers zero Z₂ and O₂ even if all binary cells are nonzero. The deterministic operator bound L of outside.md also applies when evaluated on the exterior with its actual binary cells.

Use rate(j,2)=(t,R) directly at the indicated step, without the upward rounding of t, or the no-smaller R of rate(j,1). The dualcert.md estimate on the later integral including the 40 price is exp(−R+t(xᵀGx−603)). Integrate the prospective mask x after dropping any remaining tests. The proxy β=.2625 of ../l3/shape.md by Gaussian linearization gives at most

    exp(−R−603t) det(I−2βtG)^(−1/2)
    ≤ exp(−R−603t−(T/(2L)) log(1−2βtL)).

The second inequality is the chord bound for −log(1−2βty) on [0,L]. The zero-operator case has determinant one. All displayed choices satisfy 2βtL<1 and have log bound below −96. One can also use the determinant criterion directly at any valid step of the same comparison. A fixed choice for each exterior suffices. The enclosing subprobability has mass at most one so there is no factor counting satisfying rows. In the earlier-donor version only the regular point integral uses the conditional bound on eligible prefixes. Keep its unconditional common exceptions charged once before this split.

This price is for E₄≥25033103, so it also covers the two admission events by uniform.md. The shape version of tierprice.md with the unchanged log ceiling 10.70 has room for the additional term. The checker verifies

    exp(−90.17)+exp(−94)+2⁻¹³⁸+exp(−96) < 2⁻¹³⁰,
    exp(−87.74)+exp(−94)+exp(−96) < 2⁻¹⁰⁸.

Any external comparison and rank charges remain external.

## Coupling J to the energy deficit

On the remaining exterior one may simultaneously weaken the eight tests. With m the actual count of additional planes in radial.md and c=2(20−1.4)² choose a single measurable H with 0≤H≤J−cm. In every moment substitute

    J′=J−H,     X₀′=X₀+977H

for J and X₀. In particular H=min(J−cm,(−X₀)₊/977) leaves positive energies unchanged. If only the exterior count bound m≤m* is available one can use (J−cm*)₊ for the first argument of the minimum. The same choice must work for every slope. This result preserves the joint dependence of all earlier terms.

For each step in radial.py let v=q/(4a)+b and s=224(q+2ab)/10⁶ as there. The script recovers b exactly from the saving returned by option(j). It verifies v≤977s for every step 40,42,…,102, with the largest ratio less than 976.30. In the finite radial estimate the unrelaxed terms depending on X₀ and J therefore obey

    sX₀+v(J−cm) ≤ sX₀′+v(J′−cm) ≤ sX₀′+V(J′−cm),

since J′≥cm. All constants, including the cost (V−v)192, are unchanged. This substitution is made before the replacement by V, and keeps the full saving proportional to m. The two trivial estimates in the tail use only J′≥cm. Hölder interpolation at fixed earlier slopes applies exactly as in radial.md. Finally 977·5.91·10⁻⁶≤.0058, so neither corner at s=0 or s=5.91·10⁻⁶ increases on any path.

The deficit can also be spent only against a particular nonnegative term by limiting H accordingly. The procedure does not permit changing the sampling law, removing a common exception, or treating a prospective bound as one conditional on passage.
