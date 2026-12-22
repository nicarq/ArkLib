import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

namespace PooledCost.ResidueRank

open Module

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem paired (G H : Submodule F V) (s : V ≃ₗ[F] V)
    (disjoint : Disjoint G (G.map s.toLinearMap)) :
    2 * finrank F ↥(G ⊓ H) ≤ finrank F ↥(H ⊔ H.map s.toLinearMap) := by
  have d : Disjoint (G ⊓ H) ((G ⊓ H).map s.toLinearMap) :=
    disjoint.mono inf_le_left (Submodule.map_mono inf_le_left)
  have le : (G ⊓ H) ⊔ (G ⊓ H).map s.toLinearMap ≤ H ⊔ H.map s.toLinearMap :=
    sup_le_sup inf_le_right (Submodule.map_mono inf_le_right)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (G ⊓ H) ((G ⊓ H).map s.toLinearMap)
  rw [d.eq_bot, finrank_bot, add_zero, s.finrank_map_eq] at eq
  rw [two_mul, ← eq]
  exact Submodule.finrank_mono le

theorem combine {k : ℕ} (E : Fin 8 → Submodule F V) (Z : Submodule F V)
    (f : (Fin k → (i : Fin 8) → E i) →ₗ[F] V) (into : LinearMap.range f ≤ Z) :
    k * (∑ i, finrank F (E i)) ≤ finrank F Z + finrank F (LinearMap.ker f) := by
  have eq := LinearMap.finrank_range_add_finrank_ker f
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at eq
  rw [← eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono into) _

theorem choose (e : Fin 8 → ℕ) (b : ℕ) (bound : (∑ r, e r) ≤ 8*b) :
    ∃ r, e r ≤ b := by
  by_contra! h
  have hh : (∑ _r : Fin 8, b) < ∑ r, e r :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  exact Nat.not_lt.mpr bound hh

theorem two (e : Fin 8 → ℕ) (z δ : ℕ)
    (scatter : 8*z ≤ 131072+1024*δ) (cap : (∑ i, e i) ≤ z+512) :
    ∃ i, e i ≤ 2112 + 16*δ := by
  apply choose
  linarith

theorem one (e : Fin 8 → ℕ) (z δ : ℕ)
    (scatter : 8*z ≤ 131072+1024*δ) (cap : 2*(∑ i, e i) ≤ z) :
    ∃ i, e i ≤ 1024 + 8*δ := by
  apply choose
  linarith

end PooledCost.ResidueRank
