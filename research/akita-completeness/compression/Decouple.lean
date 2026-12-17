import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace AkitaCompression

variable {U Y Z : Type*} [Fintype U] [DecidableEq Y]

theorem sliceMass
    (B : U → Y) (A : Y → U → Z) (f : Y → Z → ℝ)
    (y v : Y) (e : U ≃ U)
    (hb : ∀ u, B (e u) = v ↔ B u = y)
    (ha : ∀ u, A y (e u) = A y u) :
    (∑ u, if B u = v then f y (A y u) else 0) =
    ∑ u, if B u = y then f y (A y u) else 0 := by
  let g := fun u ↦ if B u = v then f y (A y u) else 0
  calc
    _ = ∑ u, g (e u) := (Equiv.sum_comp e g).symm
    _ = _ := by
      refine sum_congr rfl fun u _ ↦ ?_
      simp only [g, hb, ha]

variable [Fintype Y]

theorem adaptiveOutput
    (B : U → Y) (A : Y → U → Z) (f : Y → Z → ℝ)
    (ht : ∀ y v, ∃ e : U ≃ U,
      (∀ u, B (e u) = v ↔ B u = y) ∧ (∀ u, A y (e u) = A y u)) :
    (∑ y, ∑ u, f y (A y u)) =
    (Fintype.card Y : ℝ) * ∑ u, f (B u) (A (B u) u) := by
  have h (y : Y) : (∑ u, f y (A y u)) =
      (Fintype.card Y : ℝ) * ∑ u, if B u = y then f y (A y u) else 0 := by
    calc
      _ = ∑ v, ∑ u, if B u = v then f y (A y u) else 0 := by
        rw [sum_comm]
        simp
      _ = ∑ _v : Y, ∑ u, if B u = y then f y (A y u) else 0 := by
        refine sum_congr rfl fun v _ ↦ ?_
        obtain ⟨e, hb, ha⟩ := ht y v
        exact sliceMass B A f y v e hb ha
      _ = _ := by simp
  simp_rw [h]
  rw [← mul_sum, sum_comm]
  simp

theorem translatedOutput [AddCommGroup U] [AddCommGroup Y]
    (B : U → Y) (A : Y → U → Z) (f : Y → Z → ℝ)
    (hlift : ∀ y t, ∃ d : U, (∀ u, B (u+d) = B u+t) ∧
      (∀ u, A y (u+d) = A y u)) :
    (∑ y, ∑ u, f y (A y u)) =
    (Fintype.card Y : ℝ) * ∑ u, f (B u) (A (B u) u) := by
  apply adaptiveOutput
  intro y v
  obtain ⟨d, hb, ha⟩ := hlift y (v-y)
  let e : U ≃ U := ⟨fun u ↦ u+d, fun u ↦ u-d,
    fun u ↦ add_sub_cancel_right u d, fun u ↦ sub_add_cancel u d⟩
  refine ⟨e, ?_, ha⟩
  intro u
  change B (u+d) = v ↔ _
  rw [hb, add_sub_left_comm]
  simp [sub_eq_zero]

#print axioms sliceMass
#print axioms adaptiveOutput
#print axioms translatedOutput
end AkitaCompression
