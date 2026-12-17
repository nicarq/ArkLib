import Pair

open Finset
open scoped Classical

namespace AkitaPivots

variable {I Ω : Type} [Fintype I] [Nonempty I]

theorem localAveragePower (x : I → Ω → ℝ) (k : ℕ) :
    (fun ω => ((∑ i, x i ω) / Fintype.card I) ^ k) =
      ((Fintype.card I : ℝ)^k)⁻¹ •
        ∑ j : Fin k → I, (fun ω => ∏ r, x (j r) ω) := by
  funext ω
  rw [div_pow, div_eq_mul_inv, mul_comm, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have expansion := Fintype.prod_sum (κ := fun _ : Fin k => I)
    (fun _ i => x i ω)
  simpa using congrArg (fun t => ((Fintype.card I : ℝ)^k)⁻¹ * t) expansion

theorem momentComparison (x : I → Ω → ℝ) (k : ℕ)
    (diff : (Ω → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ)
    (compare : ∀ j : Fin k → I, |diff (fun ω => ∏ r, x (j r) ω)| ≤ ε) :
    |diff (fun ω => ((∑ i, x i ω) / Fintype.card I) ^ k)| ≤ ε := by
  rw [localAveragePower, map_smul, smul_eq_mul, map_sum, abs_mul,
    abs_of_pos (by positivity : 0 < ((Fintype.card I : ℝ)^k)⁻¹)]
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  apply le_trans (abs_sum_le_sum_abs _ _)
  have bound := sum_le_sum (s := univ) fun j _ => compare j
  simpa [nsmul_eq_mul] using bound

end AkitaPivots
