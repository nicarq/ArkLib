import Pool.EventPlanes
import Pool.PooledColumns

namespace PooledCost.AlignedEnergy

open Independent EventPlanes

variable {n m d l : ℕ}

def majorizes (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → ℚ) :
    Prop :=
  ∀ u : Fin n → ℚ, (∀ i, u i = 0 ∨ u i = 1) →
    ∃ z : Fin m → ℚ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ mean v z = mean w u ∧
      ∀ a, mean w (fun i => u i * x a i) ≤ mean v (fun j => z j * y a j)

theorem add_planes (w : Raw n) (x : Fin d → Fin n → ℚ) (c : ℚ) (u : Fin n → ℚ) :
    mean w (fun i => u i * (c + ∑ a, x a i)) =
      c * mean w u + ∑ a, mean w (fun i => u i * x a i) := by
  unfold mean
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i a => w.mass i * (u i * x a i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hinge (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → ℚ)
    (h : majorizes w v x y) (c : ℚ) :
    mean w (fun i => max (c + ∑ a, x a i) 0) ≤
      mean v (fun j => max (c + ∑ a, y a j) 0) := by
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
    _ ≤ mean v (fun j => z j * (c + ∑ a, y a j)) := by
      rw [add_planes, add_planes, total]
      exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => masses a)
    _ ≤ _ := by
      apply average_le
      intro j
      rcases le_total (c + ∑ a, y a j) 0 with hlo | hhi
      · exact (mul_nonpos_of_nonneg_of_nonpos (hz j).1 hlo).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left hhi (hz j).2).trans (le_max_left _ _)

def bill (x : Fin d → ℚ) (c : ℚ) (t q : Fin l → ℚ) :=
  c + ∑ k, q k * max (t k + ∑ a, x a) 0

theorem mean_bill (w : Raw n) (x : Fin d → Fin n → ℚ) (c : ℚ) (t q : Fin l → ℚ) :
    mean w (fun i => bill (fun a => x a i) c t q) =
      c + ∑ k, q k * mean w (fun i => max (t k + ∑ a, x a i) 0) := by
  unfold bill
  rw [mean_add,mean_const]
  congr 1
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem price (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ) (y : Fin d → Fin m → ℚ)
    (h : majorizes w v x y) (c : ℚ) (t q : Fin l → ℚ) (hq : ∀ k, 0 ≤ q k) :
    mean w (fun i => bill (fun a => x a i) c t q) ≤
      mean v (fun j => bill (fun a => y a j) c t q) := by
  rw [mean_bill, mean_bill]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hinge w v x y h (t k)) (hq k))

end PooledCost.AlignedEnergy
