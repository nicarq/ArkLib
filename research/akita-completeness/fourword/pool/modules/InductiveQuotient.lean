import Pool.OrbitPair
import Pool.PlanePair
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Algebra.BigOperators.Fin

namespace FourWord.Inductive

open RouteA

variable {F : Type} [Field F]

theorem side_bound (ns : ∀ a : F, a ^ 2 ≠ 2) (P : Submodule F (Side F))
    (stable : ∀ x ∈ P, J x ∈ P) (proper : P ≠ ⊤) : Module.finrank F P ≤ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ P := by
    by_contra! h
    exact proper (top_unique fun x _ => h x)
  have hi : LinearIndependent F ![P.mkQ v, P.mkQ (J v)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hm : g 0 • v + g 1 • J v ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, map_smul, map_smul]
      rw [Fin.sum_univ_two] at hg
      exact hg
    have he : J (g 0 • v + g 1 • J v) = g 0 • J v + g 1 • J (J v) := by
      funext j
      fin_cases j <;> simp [J] <;> ring
    have hd := P.sub_mem (P.smul_mem (g 0) hm) (P.smul_mem (g 1) (stable _ hm))
    rw [he, J_sq] at hd
    have hz : (g 0 ^ 2 - 2 * g 1 ^ 2) • v ∈ P := by
      convert hd using 1
      module
    have hn : g 0 ^ 2 - 2 * g 1 ^ 2 = 0 := by
      by_contra hn
      have hmem := P.smul_mem (g 0 ^ 2 - 2 * g 1 ^ 2)⁻¹ hz
      rw [inv_smul_smul₀ hn] at hmem
      exact hv hmem
    obtain ⟨ha, hb⟩ := Orbit.norm_zero ns hn
    fin_cases i
    · exact ha
    · exact hb
  have hu := hi.fintype_card_le_finrank
  have hd := P.finrank_quotient_add_finrank
  rw [Fintype.card_fin] at hu
  rw [show Module.finrank F (Side F) = 4 by simp [Side]] at hd
  omega

end FourWord.Inductive
