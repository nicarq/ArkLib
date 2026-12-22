import Pool.PrefixPhase
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace PooledCost.OpenSeparate

open PooledCost.PrefixPhase Finset

variable {X Y L : Type} [Fintype X] [Fintype Y] [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem square (f : L → ℝ) : (∑ j, f j) ^ 2 ≤ Fintype.card L * ∑ j, f j ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset L) (fun _ => (1:ℝ)) f

theorem split (w : X → ℝ) (b : X → L) (g : X → ℂ) :
    power (avg w g) ≤ Fintype.card L *
      ∑ l, power (avg w (fun x => if b x = l then g x else 0)) := by
  let z := fun l => avg w (fun x => if b x = l then g x else 0)
  have r : ∑ l, (z l).re = (avg w g).re := by
    simp only [avg,z]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [apply_ite Complex.re]
  have i : ∑ l, (z l).im = (avg w g).im := by
    simp only [avg,z]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [apply_ite Complex.im]
  unfold power
  rw [← r,← i,sum_add_distrib,mul_add]
  exact add_le_add (square fun l => (z l).re) (square fun l => (z l).im)

omit [Fintype X] [Fintype L] in
theorem pair (l : L) (b : X → L) (g : X → ℂ) (x t : X) :
    paired (if b x = l then g x else 0) (if b t = l then g t else 0)
       = if b x = l ∧ b t = l then paired (g x) (g t) else 0 := by
  by_cases hx : b x = l <;> by_cases ht : b t = l <;> simp [paired,hx,ht]

theorem separated (p : Y → ℝ) (w : X → ℝ) (b : X → L) (f : Y → X → ℂ)
    (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1) (hw : ∀ x, 0 ≤ w x)
    (a : X → X → ℝ) (ha : ∀ x t, 0 ≤ a x t)
    (hit : ∀ x t, b x = b t → ∑ y, p y * paired (f y x) (f y t) ≤ a x t) :
    power (avg p fun y => avg w (f y)) ≤
      Fintype.card L * ∑ x, ∑ t, w x * w t * a x t := by
  have averaged : power (avg p fun y => avg w (f y)) ≤
      ∑ y, p y * power (avg w (f y)) := by
    simp only [power,avg,mul_add,sum_add_distrib]
    exact add_le_add (real_average p (fun y => (avg w (f y)).re) hp sp)
      (real_average p (fun y => (avg w (f y)).im) hp sp)
  let h := fun y l x => if b x = l then f y x else 0
  refine averaged.trans (le_trans (b := ∑ y, p y * (Fintype.card L * ∑ l, power (avg w (h y l)))) ?_ ?_)
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (split w b (f y)) (hp _)
  simp_rw [mul_left_comm (p _) (Fintype.card L : ℝ)]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [h,paired_average,pair]
  have collapse (y : Y) :
      (∑ l, ∑ x, ∑ t, w x * w t * (if b x = l ∧ b t = l then paired (f y x) (f y t) else 0))
      = ∑ x, ∑ t, w x * w t * (if b x = b t then paired (f y x) (f y t) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [ite_and,eq_comm]
  simp_rw [collapse,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  simp_rw [mul_left_comm (p _) (w x * w t)]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw _) (hw _))
  by_cases e : b x = b t
  · simpa [e] using hit x t e
  · simpa [e] using ha x t

end PooledCost.OpenSeparate
