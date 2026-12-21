import Pool.OrbitPair
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Fin

namespace FourWord.Orbit

variable {F : Type} [Field F]

def pair (a b : F) : Slice F →ₗ[F] Slice F := a • LinearMap.id + b • J

theorem pair_apply (a b : F) (x : Slice F) : pair a b x = a • x + b • J x := rfl

theorem T_pair (a b : F) (x : Slice F) : T (pair a b x) = pair a b (T x) := by
  rw [pair_apply, map_add, map_smul, map_smul, T_J, pair_apply]

theorem pair_comm (a b c d : F) (x : Slice F) :
    pair a b (pair c d x) = pair c d (pair a b x) := by
  simp only [pair_apply, map_add, map_smul]
  module

theorem pair_sq (a b : F) (x : Slice F) :
    pair a b (pair a b x) = (a ^ 2 + 2 * b ^ 2) • x + (2 * a * b) • J x := by
  simp only [pair_apply, map_add, map_smul, J_sq]
  module

theorem orbit_relation (h2 : ∀ x : F, x ^ 2 ≠ 2) {x : Slice F} (hx : x ≠ 0)
    {a b c d : F} (h : pair a b x + pair c d (T x) = 0) :
    (a = 0 ∧ b = 0) ∧ (c = 0 ∧ d = 0) := by
  have hab := eq_neg_of_add_eq_zero_left h
  have hs : pair a b (pair a b x) = pair c d (pair c d (T (T x))) := by
    calc
      _ = -(pair a b (pair c d (T x))) := by rw [hab, map_neg]
      _ = -(pair c d (T (pair a b x))) := by rw [pair_comm, T_pair]
      _ = _ := by rw [hab, map_neg, T_pair, map_neg, neg_neg]
  rw [pair_sq, pair_sq, T_sq, map_add, map_smul, J_sq] at hs
  have hz : (a ^ 2 + 2 * b ^ 2 - (2 * (c ^ 2 + 2 * d ^ 2) + 2 * (2 * c * d))) • x +
      (2 * a * b - (c ^ 2 + 2 * d ^ 2 + 2 * (2 * c * d))) • J x = 0 := by
    rw [← sub_eq_zero] at hs
    convert hs using 1
    module
  obtain ⟨hA, hB⟩ := pair_zero h2 hx hz
  have hn : (a ^ 2 - 2 * b ^ 2) ^ 2 - 2 * (c ^ 2 - 2 * d ^ 2) ^ 2 = 0 := by
    apply sub_eq_zero.mpr
    calc
      _ = (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 := by ring
      _ = _ := by rw [sub_eq_zero.mp hA, sub_eq_zero.mp hB]; ring
  obtain ⟨ha, hc⟩ := norm_zero h2 hn
  exact ⟨norm_zero h2 ha, norm_zero h2 hc⟩

theorem orbit_independent (h2 : ∀ x : F, x ^ 2 ≠ 2) {x : Slice F} (hx : x ≠ 0) :
    LinearIndependent F ![x, J x, T x, J (T x)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_four, add_assoc (_ + _)] at hg
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := orbit_relation h2 hx (a := g 0) (b := g 1)
    (c := g 2) (d := g 3) hg
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem four_le_finrank (h2 : ∀ x : F, x ^ 2 ≠ 2) (s : Vertices F)
    (hne : space s ≠ ⊥) : 4 ≤ Module.finrank F (space s) := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : Fin 4 → space s := ![⟨x,hx⟩, ⟨J x,J_mem s hx⟩, ⟨T x,turn_mem s hx⟩,
    ⟨J (T x),J_mem s (turn_mem s hx)⟩]
  have hi : LinearIndependent F v := by
    apply LinearIndependent.of_comp (space s).subtype
    rw [show (space s).subtype ∘ v = ![x, J x, T x, J (T x)] by
      funext i; fin_cases i <;> rfl]
    exact orbit_independent h2 hne
  simpa using hi.fintype_card_le_finrank

end FourWord.Orbit
