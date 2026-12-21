import Pool.OrbitBasis
import Pool.PlaneLabels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FourWord.Together
open RouteA

variable {F : Type} [Field F]

theorem projected_pair {P : Submodule F (Side F)} (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) {x : Side F} (hx : x ∉ P) :
    LinearIndependent F ![P.mkQ x, P.mkQ (J x)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  change g 0 • P.mkQ x + g 1 • P.mkQ (J x) = 0 at hg
  rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg
  have hm := P.sub_mem (P.smul_mem (g 0) hg) (P.smul_mem (g 1) (stable _ hg))
  have he : g 0 • (g 0 • x + g 1 • J x) - g 1 • J (g 0 • x + g 1 • J x) =
      (g 0 ^ 2 - 2 * g 1 ^ 2) • x := by
    have lin (y : Side F) : J (g 0 • x + g 1 • y) = g 0 • J x + g 1 • J y := by
      funext j
      fin_cases j <;> simp [J] <;> ring
    rw [lin, J_sq]
    module
  rw [he] at hm
  have hn : g 0 ^ 2 - 2 * g 1 ^ 2 = 0 := by
    by_contra nz
    have hxm := P.smul_mem (g 0 ^ 2 - 2 * g 1 ^ 2)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ nz, one_smul] at hxm
    exact hx hxm
  obtain ⟨h₀, h₁⟩ := Orbit.norm_zero ns hn
  fin_cases i
  · exact h₀
  · exact h₁

theorem proper_rank {P : Submodule F (Side F)} (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) (hp : P ≠ ⊤) : Module.finrank F P ≤ 2 := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr hp)
  have h := (projected_pair ns stable hx).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  have he := P.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at he
  omega

end FourWord.Together
