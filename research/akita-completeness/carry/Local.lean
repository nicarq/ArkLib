import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace AkitaCarry

variable {U X Y P : Type*}

theorem pivotBudget [DecidableEq X] [Fintype P] (bad : Finset U) (obs : U → X)
    (code : X → P) (m : ℕ)
    (hinj : ∀ x ∈ bad, ∀ y ∈ bad, code (obs x) = code (obs y) → obs x = obs y)
    (hsize : ∀ x, #{u ∈ bad | obs u = x} ≤ m) [DecidableEq P] :
    bad.card ≤ Fintype.card P * m := by
  classical
  let f := fun u ↦ code (obs u)
  calc
    _ = ∑ p : P, #{u ∈ bad | f u = p} := by
      exact (card_eq_sum_card_fiberwise (s := bad) (t := univ) (f := f)
        (fun _ _ ↦ mem_univ _))
    _ ≤ ∑ _ : P, m := by
      refine sum_le_sum fun p _ ↦ ?_
      by_cases h : ∃ a ∈ bad, f a = p
      · obtain ⟨a,ha,hp⟩ := h
        refine le_trans (card_le_card ?_) (hsize (obs a))
        intro u hu
        obtain ⟨hb,hf⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hb,hinj u hb a ha (hf.trans hp.symm)⟩
      · have hz : {u ∈ bad | f u = p} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          exact h ⟨a,mem_filter.mp ha⟩
        simp [hz]
    _ = _ := by simp

variable [Fintype U] [Fintype X] [Fintype Y] [DecidableEq X] [AddCommGroup Y]

theorem localAverage (obs : U → X) (out : X → U → Y)
    (good : X → Prop) [DecidablePred good] (weight : X → Y → ℝ)
    (hshift : ∀ x, good x → ∀ t : Y, ∃ e : U ≃ U, ∀ u,
      obs (e u) = obs u ∧ out x (e u) = out x u + t) :
    (∑ u, if good (obs u) then ∑ y, weight (obs u) y else 0) =
    (Fintype.card Y : ℝ) * ∑ u, if good (obs u) then weight (obs u) (out (obs u) u) else 0 := by
  have slice (x : X) (hx : good x) (t : Y) :
      (∑ u, if obs u = x then weight x (out x u + t) else 0) =
      ∑ u, if obs u = x then weight x (out x u) else 0 := by
    obtain ⟨e,he⟩ := hshift x hx t
    let w := fun u ↦ if obs u = x then weight x (out x u) else 0
    refine Eq.trans ?_ (Equiv.sum_comp e w)
    exact sum_congr rfl fun u _ ↦ by simp only [w, (he u).1, (he u).2]
  have move (t : Y) :
      (∑ u, if good (obs u) then weight (obs u) (out (obs u) u + t) else 0) =
      ∑ u, if good (obs u) then weight (obs u) (out (obs u) u) else 0 := by
    have hp (x : X) :
        (∑ u, if obs u = x then (if good x then weight x (out x u + t) else 0) else 0) =
        ∑ u, if obs u = x then (if good x then weight x (out x u) else 0) else 0 := by
      by_cases hx : good x
      · simpa [hx] using slice x hx t
      · simp [hx]
    have h := sum_congr (s₁ := (univ : Finset X)) rfl (fun x _ ↦ hp x)
    rw [sum_comm, sum_comm (s := (univ : Finset X))] at h
    simpa using h
  calc
    _ = ∑ u, ∑ t : Y, if good (obs u) then weight (obs u) (out (obs u) u + t) else 0 := by
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases h : good (obs u)
      · simpa [h] using (Equiv.sum_comp (Equiv.addLeft (out (obs u) u)) (weight (obs u))).symm
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      simp_rw [move]
      simp

#print axioms pivotBudget
#print axioms localAverage
end AkitaCarry
