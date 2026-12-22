import Pool.AdaptiveSixth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PooledCost.CrossEnergy

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem weighted (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, a i * b i) ^ 3 ≤ (∑ i, a i) ^ 2 * ∑ i, a i * b i ^ 3 := by
  have pos : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  rcases eq_or_lt_of_le pos with zero | payer
  · have all : ∀ i, a i = 0 := by
      intro i
      apply le_antisymm _ (ha i)
      exact (Finset.single_le_sum (f := a) (fun j _ => ha j)
        (Finset.mem_univ i)).trans zero.ge
    simp [all]
  have divide (x : I → ℝ) (b : ℝ) : (∑ i, x i) / b = ∑ i, x i / b := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have sum : ∑ i, a i / ∑ j, a j = 1 := by
    rw [← divide, div_self payer.ne']
  have avg := PooledCost.AdaptiveSixth.cube (fun i => a i / ∑ j, a j) b
    (fun i => div_nonneg (ha i) payer.le) sum hb
  simp_rw [div_mul_eq_mul_div, ← divide, div_pow] at avg
  apply (div_le_div_iff_of_pos_right (pow_pos payer 3)).mp
  refine avg.trans_eq ?_
  field_simp

theorem conditional (w : I → ℝ) (p : I → J → ℝ) (a : I → K → ℝ)
    (b : I → J → K → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ p i j)
    (ha : ∀ i k, 0 ≤ a i k) (hb : ∀ i j k, 0 ≤ b i j k)
    (third : ∀ i k, ∑ j, p i j * b i j k ^ 3 ≤ c) :
    ∑ i, w i * ∑ j, p i j * (∑ k, a i k * b i j k) ^ 3 ≤
      c * ∑ i, w i * (∑ k, a i k) ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  calc
    _ ≤ ∑ j, p i j * ((∑ k, a i k)^2 * ∑ k, a i k * b i j k ^ 3) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (weighted _ _ (ha i) (hb i j)) (hp i j)
    _ = (∑ k, a i k)^2 * ∑ k, a i k * ∑ j, p i j * b i j k ^ 3 := by
      simp_rw [mul_left_comm (p i _) ((∑ k, a i k)^2), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        mul_left_comm _ _ _
    _ ≤ (∑ k, a i k)^2 * ∑ k, a i k * c :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (third i k) (ha i k)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

end PooledCost.CrossEnergy
