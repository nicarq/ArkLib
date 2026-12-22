import Pool.AlignedEnergy
import Pool.SlotDeviation

namespace PooledCost.SharedError

open Independent EventPlanes AlignedEnergy

variable {n m d l : ℕ}

theorem threshold (x a : ℚ) (ha : 0 < a) :
    max (x-a) 0 ≤ x^2 / (4*a) := by
  rw [le_div_iff₀ (by positivity : 0 < 4*a)]
  rcases le_total (x-a) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    exact sq_nonneg _
  · rw [max_eq_left h]
    nlinarith only [sq_nonneg (x-2*a)]

def extra (x y : ℚ) := max (x-4) 0 + max (y-23273) 0 / 1700

theorem allowance (w : Raw n) (x y : Fin n → ℚ) (a b : ℚ)
    (hx : mean w (fun i => x i^2) ≤ a^2) (hy : mean w (fun i => y i^2) ≤ b^2) :
    mean w (fun i => extra (x i) (y i)) ≤ a^2/16 + b^2/158256400 := by
  have h (i : Fin n) : extra (x i) (y i) ≤
      (1/16) * x i^2 + (1/158256400) * y i^2 := by
    unfold extra
    linarith only [threshold (x i) 4 (by norm_num), threshold (y i) 23273 (by norm_num)]
  have h' := average_le w h
  rw [mean_add, mean_scale, mean_scale] at h'
  linarith only [h', hx, hy]

def comparison (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ)
    (y : Fin d → Fin m → ℚ) (e : Fin d → ℚ) : Prop :=
  ∀ u : Fin n → ℚ, (∀ i, u i = 0 ∨ u i = 1) →
    ∃ z : Fin m → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ mean v z = mean w u ∧
      ∀ a, mean w (fun i => u i * x a i) ≤ mean v (fun j => z j * y a j) + e a

theorem hinge (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → ℚ)
    (e : Fin d → ℚ) (h : comparison w v x y e) (c : ℚ) :
    mean w (fun i => max (c + ∑ a, x a i) 0) ≤
      mean v (fun j => max (c + ∑ a, y a j) 0) + ∑ a, e a := by
  let u : Fin n → ℚ := fun i => if 0 ≤ c + ∑ a, x a i then 1 else 0
  have hu : ∀ i, u i = 0 ∨ u i = 1 := by
    intro i
    unfold u
    split <;> simp
  obtain ⟨z,hz,total,masses⟩ := h u hu
  calc
    _ ≤ mean w (fun i => u i * (c + ∑ a, x a i)) := by
      apply average_le
      intro i
      dsimp [u]
      split
      · rename_i pos
        simp only [max_eq_left pos, one_mul, le_refl]
      · rename_i neg
        simp only [max_eq_right (le_of_not_ge neg), zero_mul, le_refl]
    _ ≤ mean v (fun j => z j * (c + ∑ a, y a j)) + ∑ a, e a := by
      rw [add_planes, add_planes, total, add_assoc, ← Finset.sum_add_distrib]
      exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => masses a)
    _ ≤ _ := by
      apply add_le_add_left
      apply average_le
      intro j
      rcases le_total (c + ∑ a, y a j) 0 with hlo | hhi
      · exact (mul_nonpos_of_nonneg_of_nonpos (hz j).1 hlo).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left hhi (hz j).2).trans (le_max_left _ _)

theorem price (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → ℚ)
    (e : Fin d → ℚ) (h : comparison w v x y e) (c : ℚ) (t q : Fin l → ℚ)
    (hq : ∀ k, 0 ≤ q k) :
    mean w (fun i => AlignedEnergy.bill (fun a => x a i) c t q) ≤
      mean v (fun j => AlignedEnergy.bill (fun a => y a j) c t q) + (∑ k, q k) * ∑ a, e a := by
  rw [mean_bill, mean_bill, add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hinge w v x y e h (t k)) (hq k)

end PooledCost.SharedError
