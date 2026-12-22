import Pool.PrefixPhase

namespace PooledCost.MaskConditioning

open PrefixPhase

variable {I B M : Type} [Fintype I] [Fintype B] [Fintype M]

theorem squareMean (p : M → ℝ) (g : M → ℂ)
    (positive : ∀ m, 0 ≤ p m) (total : ∑ m, p m = 1) :
    power (avg p g) ≤ ∑ m, p m * power (g m) := by
  simp only [power, avg, mul_add, Finset.sum_add_distrib]
  exact add_le_add (real_average p (fun m => (g m).re) positive total)
    (real_average p (fun m => (g m).im) positive total)

theorem comparePairs (w : I → ℝ) (p : M → ℝ) (g : I → M → ℂ)
    (charge : M → M → ℝ) (positive : ∀ m, 0 ≤ p m)
    (compare : ∀ m n, (∑ i, w i * paired (g i m) (g i n)) ≤ charge m n) :
    (∑ i, w i * power (avg p (g i))) ≤ ∑ m, ∑ n, p m * p n * charge m n := by
  have each (m n : M) :
      (∑ i, w i * (p m * p n * paired (g i m) (g i n))) ≤
      p m * p n * charge m n := by
    have h := mul_le_mul_of_nonneg_left (compare m n) (mul_nonneg (positive m) (positive n))
    rw [Finset.mul_sum] at h
    simp_rw [mul_left_comm (w _) (p m * p n)]
    exact h
  simp_rw [paired_average, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun n _ => each m n)

theorem freeze (w : I → ℝ) (u : B → ℝ) (p : B → M → ℝ)
    (g : I → B → M → ℂ) (charge : B → M → M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ b, 0 ≤ u b) (total : ∑ b, u b = 1)
    (hp : ∀ b m, 0 ≤ p b m)
    (compare : ∀ b m n,
      (∑ i, w i * paired (g i b m) (g i b n)) ≤ charge b m n) :
    (∑ i, w i * power (avg u (fun b => avg (p b) (g i b)))) ≤
      ∑ b, u b * ∑ m, ∑ n, p b m * p b n * charge b m n := by
  calc
    _ ≤ ∑ i, w i * ∑ b, u b * power (avg (p b) (g i b)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (squareMean u (fun b => avg (p b) (g i b)) hu total) (hw i))
    _ = ∑ b, u b * ∑ i, w i * power (avg (p b) (g i b)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (w _) (u _)]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
      (comparePairs w (p b) (fun i => g i b) (charge b) (hp b) (compare b)) (hu b))

end PooledCost.MaskConditioning
