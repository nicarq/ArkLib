import Pool.FZeroWindow
import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith

namespace PooledCost.BitProjection

theorem exceptional {X Y A V : Type} [Fintype X] [Fintype Y] [Fintype A]
    (bad : Finset X) (pull : Y → X → V) (admissible : Y → V → Prop)
    (pivot : Y → V → A)
    (decode : ∀ y, Function.Injective (pull y))
    (test : ∀ x ∈ bad, ∃ y, admissible y (pull y x))
    (unique : ∀ y u v, admissible y u → admissible y v → pivot y u = pivot y v → u = v) :
    bad.card ≤ Fintype.card Y * Fintype.card A := by
  classical
  have choose (x : ↥bad) : ∃ y, admissible y (pull y x) := test x x.property
  let y := fun x => Classical.choose (choose x)
  let f : ↥bad → Y × A := fun x => (y x, pivot (y x) (pull (y x) x))
  have h : Function.Injective f := by
    intro x z hz
    have hy : y x = y z := congrArg Prod.fst hz
    have hp : pivot (y x) (pull (y x) x) = pivot (y z) (pull (y z) z) := congrArg Prod.snd hz
    have hx : admissible (y x) (pull (y x) x) := Classical.choose_spec (choose x)
    rw [hy] at hx hp
    exact Subtype.ext (decode (y z) (unique (y z) _ _ hx (Classical.choose_spec (choose z)) hp))
  simpa using Fintype.card_le_of_injective f h

theorem positive_weights {n : ℕ} {L : Type} [Fintype L] [Zero L] [DecidableEq L]
    (w : Raw n) (a : L → ℚ) (char : L → Fin n → ℚ) (e : ℚ)
    (mass : ∑ t, a t = 1) (pos : ∀ t, 0 ≤ a t)
    (bounded : ∀ t, mean w (char t) ≤ if t = 0 then 1 else e) :
    mean w (fun i => ∑ t, a t * char t i) ≤ e + (1-e) * a 0 := by
  have h : mean w (fun i => ∑ t, a t * char t i) = ∑ t, a t * mean w (char t) := by
    simp only [mean, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h]
  calc
    _ ≤ ∑ t, (a t * e + if t = 0 then (1-e) * a 0 else 0) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hh := mul_le_mul_of_nonneg_left (bounded t) (pos t)
      split <;> rename_i ht
      · subst t
        simp at hh
        linarith
      · simpa [ht] using hh
    _ = e + (1-e)*a 0 := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, mass]

end PooledCost.BitProjection
