import Mathlib.Analysis.MeanInequalities

namespace PooledCost.RowMoment

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty I]

theorem normalized (w : A → ℝ) (f : I → A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : ∀ i a, 0 ≤ f i a)
    (moment : ∀ i, ∑ a, w a * f i a ^ (Fintype.card I) ≤ 1) :
    ∑ a, w a * ∏ i, f i a ≤ 1 := by
  let n := Fintype.card I
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ht : ∑ _i : I, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  have point (a : A) : ∏ i, f i a ≤ ∑ i, (n : ℝ)⁻¹ * f i a ^ n := by
    have z := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _i : I => (n : ℝ)⁻¹)
      (fun i => f i a ^ n) (fun _ _ => inv_nonneg.mpr hp.le) ht
      (fun i _ => pow_nonneg (hf i a) n)
    simpa only [Real.pow_rpow_inv_natCast (hf _ a) hn] using z
  calc
    _ ≤ ∑ a, w a * ∑ i, (n : ℝ)⁻¹ * f i a ^ n :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (point a) (hw a)
    _ = ∑ i, (n : ℝ)⁻¹ * ∑ a, w a * f i a ^ n := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (w _)]
    _ ≤ ∑ _i : I, (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (inv_nonneg.mpr hp.le) (moment i)
    _ = _ := ht

theorem holder (w : A → ℝ) (f : I → A → ℝ) (c : I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hf : ∀ i a, 0 ≤ f i a) (hc : ∀ i, 0 < c i)
    (moment : ∀ i, ∑ a, w a * f i a ^ (Fintype.card I) ≤ c i ^ (Fintype.card I)) :
    ∑ a, w a * ∏ i, f i a ≤ ∏ i, c i := by
  have cp : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have norm (i : I) : ∑ a, w a * (f i a / c i) ^ (Fintype.card I) ≤ 1 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← Finset.sum_div]
    exact (div_le_one (pow_pos (hc i) _)).mpr (moment i)
  have h := normalized w (fun i a => f i a / c i) hw
    (fun i a => div_nonneg (hf i a) (hc i).le) norm
  simp_rw [Finset.prod_div_distrib, ← mul_div_assoc] at h
  rw [← Finset.sum_div] at h
  exact (div_le_one cp).mp h

end PooledCost.RowMoment
