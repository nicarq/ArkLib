import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.RetryEntropy

open Finset
variable {ι : Type}

theorem tangent (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q) (n : ℕ) :
    ((n : ℝ) + 1) * q ^ n * r ≤ r ^ (n + 1) + n * q ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hr
    have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)
      (pow_nonneg hq n)) (sq_nonneg (r-q))
    push_cast
    simp only [pow_succ] at h₁ ⊢
    nlinarith only [h₁, h₂]

theorem retry (r q v : ℝ) (n : ℕ) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (hle : v ≤ q^n) :
    ((n : ℝ) + 1) * v * r ≤ r^(n+1) + n * (v*q) := by
  by_cases h : 0 ≤ ((n : ℝ)+1)*r - n*q
  · have h₁ := mul_le_mul_of_nonneg_right hle h
    have h₂ := tangent r q hr hq n
    rw [pow_succ q] at h₂
    nlinarith only [h₁, h₂]
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge h)
    nlinarith only [h₁, pow_nonneg hr (n+1)]

theorem weightedRetry (s : Finset ι) (m q v : ι → ℝ) (n : ℕ) (hn : 0 < n)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hle : ∀ i ∈ s, v i ≤ q i ^ n)
    (mass : ∑ i ∈ s, m i ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (root : r^n ≤ ∑ i ∈ s, m i * v i) :
    (∑ i ∈ s, m i * v i) * r ≤ ∑ i ∈ s, m i * (v i * q i) := by
  have h :
      ((n : ℝ)+1) * (∑ i ∈ s, m i * v i) * r ≤
      (∑ i ∈ s, m i) * r^(n+1) + n * (∑ i ∈ s, m i * (v i * q i)) := by
    rw [mul_sum, sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h₀ := mul_le_mul_of_nonneg_left (retry r (q i) (v i) n hr (hq i hi)
      (hv i hi) (hle i hi)) (hm i hi)
    linarith only [h₀]
  have h₁ := mul_le_mul_of_nonneg_right mass (pow_nonneg hr (n+1))
  have h₂ := mul_le_mul_of_nonneg_right root hr
  rw [← pow_succ] at h₂
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  linarith only [h, h₁, h₂]

theorem logTangent (p w T : ℝ) (hp : 0 ≤ p) (hw : 0 < w) (hT : 0 < T) :
    p * (-Real.log p) ≤ p * Real.log (T / w) + w / T - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using (div_pos hw hT).le
  have k := Real.log_le_sub_one_of_pos (show 0 < w/T/p by positivity)
  rw [Real.log_div (by positivity) h.ne', Real.log_div hw.ne' hT.ne'] at k
  have z := mul_le_mul_of_nonneg_left k h.le
  rw [mul_sub p (w/T/p), mul_div_cancel₀ _ h.ne'] at z
  rw [Real.log_div hT.ne' hw.ne']
  linarith only [z]

theorem weightedLog (s : Finset ι) (m p : ι → ℝ) (w T : ℝ)
    (hw : 0 < w) (hT : 0 < T)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (mass : ∑ i ∈ s, m i ≤ T) (floor : w ≤ ∑ i ∈ s, m i * p i) :
    ∑ i ∈ s, m i * (p i * (-Real.log (p i))) ≤
      (∑ i ∈ s, m i * p i) * Real.log (T / w) := by
  calc
    _ ≤ ∑ i ∈ s, (m i * p i * Real.log (T/w) + m i * (w/T) - m i * p i) := by
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_left (logTangent (p i) w T (hp i hi) hw hT) (hm i hi)
      linarith only [h]
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
      have z := mul_le_mul_of_nonneg_right mass (div_pos hw hT).le
      rw [mul_div_cancel₀ _ hT.ne'] at z
      linarith only [z, floor]

end PooledCost.RetryEntropy
