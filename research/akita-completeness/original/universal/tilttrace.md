# A linear L2 tilt on the unconditional trace

Use schurtrace.md at nonzero m≥2, with exactly its hypotheses and exceptional charge. For each X₂ let w be a real vector of 30 blocks of 128 coefficients. On D (rows 16 through 29) take the **same** block in every row with squared norm ≤.073, determined before setup after the root proposal. On C use only rows 12 through 15, with total squared norm ≤n·.073, 0≤n≤4 an integer. These C blocks can depend arbitrarily on the data before the fresh L2 masks. For the selected L2 masks c₂, on the original reached measure the following natural log ceiling applies:

    log E 1_good exp(96·10⁻⁹ (54.25 E_X−1090000000)+4.896 ⟨w,c₂⟩) ≤ L.

    n   0       1       2       3       4
    L   16.74   17.79   18.55   19.32   20.12

Run tilttrace.py with the directories for tiltcohort.py, signtier.py and ../l3 on PYTHONPATH. It calls tiltcohort.shifted. The price concerns this specific linear tilt. It has no conclusion for tilts on the Z₁ rows or for a setup-dependent D vector.

## Three additional marginal tails

Use bins k=1,…,100 of schurtrace.md. In each require E_C≤e_k and add the following ceilings, all increasing with k. Take the first bin meeting all of them. At k<100 each additional tail costs at most exp(−k); at k=100 use deterministic ceilings after the previous exclusions.

* Let o_k bound the energy of rows 12 through 15. Apply the opening(s) bound of earlytrace.py alone at its trial slopes, capping the opening at 50.47 million, then add 3.44 million for the further raw cells as in earlytrace.md.
* Let R be the raw T₁ digit cells in D, extended by zero elsewhere, with A_R their weighted response map. To bound its squared operator norm use twice the sum of the squared Fourier evaluations at any common odd frequency, as in highraw.md. On the 109 products use Jensen across products at that frequency before applying Chernoff. On the last 109 use Jensen separately on its eight aperture2.md groups. For n=128 or 16 define

      U_k(n)=min_t (k+4.2−n log(1−4760t)+tn·3200/(1−4760t))/t.

  Use t=i·10⁻⁶, i=5,10,…,180. Then 109 U_k(128) and 8 U_k(16) bound the respective sums, outside the two tails. The improved 3200 for the packed mean is checked directly in angular(). The offset 4.2 includes the 64 conjugate representatives and grid density. The auxiliary full first 109 products only increase the sum even though some of their cells belong to C. Accordingly use d_k=min(648000000,2(109 U_k(128)+8 U_k(16))) for the squared norm bound on A_R. The constant and last-bin value 648 million follows from the existing highraw and aperture2 exceptions in schurtrace.md.

For the suffix Y in D supported on row 29 use ‖A_Y‖²≤405 million. Use the quartet estimate [suffixcap.md](suffixcap.md) on 264 packed radix-16 cells and the single-frequency bound on 384 binary cells. Thus with D_k=d_k+405000000 we may use ‖A_D‖²≤D_k by applying that estimate together with the twice-maximum raw bound. The constant 648 million in the raw estimate also came from such a sum. No subadditivity of squared operator norms is asserted. The bin masses are bounded by min(1,5 exp(1−k)).

## Normalized tilt and low energies

Write κ=.2625, τ=4.896, and tilt the fresh mask measure at fixed X₂ by the product of row factors

    exp(τ ⟨w_b,c_b⟩−κτ²‖w_b‖²/2).

Each tilted measure has mass at most one, and its directional moment at v is bounded by exp(κτ⟨w_b,v⟩+κ‖v‖²/2), by the ordinary proxy. Pay the constant κτ²(14+n)·.073/2 once.

Under this subprobability the W argument of schurtrace.md continues to work with the shifted price. On D the masks have identical laws fixed before varying the T₁ grids. The conditional characteristic may now be complex; its squared modulus corresponds to a difference of two independent copies. Since m=2, in the majorant after the early-row Cauchy step every grid in the replica branch is acted on by a difference of two masks. This uses |φ₁φ₂|≤(|φ₁|²+|φ₂|²)/2 and the joint comparison for a single early row together with the interior rows, exactly as in boost.md. All unused subprobability masses are at most one.

Before tilting, the differences have precisely the sum law used in cohort.md. For any event on 2d prospective masks with ordinary probability ≤2⁻ᵏ the tilted mass is at most

    exp((p−1) d κτ²·.073) 2^(−k(1−1/p)),

by Hölder with p>1 and the directional proxy. Thus to ensure tilted mass ≤2⁻ʲ it suffices to use ordinary index k=ceil((√j+√c)²), c=dκτ²·.073/.693, optimizing over p. This is tiltcohort.index with upward rounding. Every individual quantile estimate in cohort.md therefore holds with this change, including the valuation thresholds for the low plane. The layer-cake bound is valid for the subprobability, by adding zero costs on any missing mass. The last index beyond the available list is charged at the deterministic ceiling for the entire remaining quantile tail.

## Shift of the conditional determinant

Use the proof of schurtrace.md with D_k in place of 1100000000. Apply the tilted directional proxy successively to D and C. It is the same Gaussian integral as before with an additional deterministic output translation

    y=κτ(A_D w_D+A_C w_C).

Its squared norm is at most

    B=(κτ)² (√(d_k·14·.073)+√(405000000·.073)+√(112 o_k n·.073))².

Here the suffix sees only one block, and the C translation uses the energy bound on rows 12 through 15. Put U=2κs D_k/h, V=2κs·112 e_k/a, using the previous notation. For b>U+V add

    s B/(b−U−V)

to M(e_k). Indeed the first resolvent contributes a factor at most 1/(1−U/b) on the remaining translated square. After the power h/a and the second Gaussian integral the translated square has a further resolvent at most 1/(1−V/(b−U)). This gives exactly the claimed price. The ordinary trace and determinant terms remain unchanged except for these revised ceilings. The outer image comparison drops the tilted masks using their mass bound one.

Sum over bins 1 through 10 with (w,h)=(.62,.30), bins 11 through 30 with (.53,.42) and bins 31 through 100 with (.53,.44). Here w in a pair is the low-energy Hölder weight, distinct from the vector defining the tilt. Each part pays the same linear normalization and full first-passage cost, then add their exponential bounds.
