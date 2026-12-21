import Pool.Orbit
import Mathlib.Tactic.Module

namespace FourWord.Orbit

variable {F : Type} [Field F]

def T : Slice F →ₗ[F] Slice F where
  toFun := turn
  map_add' := turn_add
  map_smul' := turn_smul

def J : Slice F →ₗ[F] Slice F := (T ∘ₗ T) - (2 : F) • LinearMap.id

theorem T_sq (x : Slice F) : T (T x) = (2 : F) • x + J x := by
  change T (T x) = (2 : F) • x + (T (T x) - (2 : F) • x)
  rw [add_comm, sub_add_cancel]

theorem T_J (x : Slice F) : T (J x) = J (T x) := by
  change T (T (T x) - (2 : F) • x) = T (T (T x)) - (2 : F) • T x
  rw [map_sub, map_smul]

theorem J_sq (x : Slice F) : J (J x) = (2 : F) • x := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [J, T, turn, left, right] <;> ring

theorem J_mem (s : Vertices F) {x : Slice F} (hx : x ∈ space s) : J x ∈ space s :=
  (space s).sub_mem (turn_mem s (turn_mem s hx)) ((space s).smul_mem 2 hx)

theorem norm_zero (h2 : ∀ x : F, x ^ 2 ≠ 2) {a b : F} (h : a ^ 2 - 2 * b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa using h
  · exact (h2 (a / b) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]; exact sub_eq_zero.mp h)).elim

theorem pair_zero (h2 : ∀ x : F, x ^ 2 ≠ 2) {x : Slice F} (hx : x ≠ 0) {a b : F}
    (h : a • x + b • J x = 0) : a = 0 ∧ b = 0 := by
  have he : (a ^ 2 - 2 * b ^ 2) • x = 0 := by
    calc
      _ = a • (a • x + b • J x) - b • J (a • x + b • J x) := by
        rw [map_add, map_smul, map_smul, J_sq]
        module
      _ = 0 := by rw [h, map_zero, smul_zero, smul_zero, sub_zero]
  exact norm_zero h2 ((smul_eq_zero.mp he).resolve_right hx)

end FourWord.Orbit
