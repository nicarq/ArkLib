import First
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

namespace AkitaOriginal.Stock

theorem quartic (x : ℝ) :
    3 * x ^ 2 - x ^ 4 - 2 * x ≤ 4.849 * (if x ≤ 0 then 1 else 0) := by
  split
  · nlinarith only [sq_nonneg (x ^ 2 - 28 / 15), sq_nonneg (x + 15 / 11)]
  · have hx : 0 < x := by linarith
    nlinarith only [mul_nonneg (mul_nonneg hx.le (sq_nonneg (x - 1)))
      (show 0 ≤ x + 2 by linarith)]

private theorem optimize {K v : ℝ} (hk : 0 < K) (hv : 0 < v) :
    let c := Real.sqrt (3 / (2 * K * v))
    9 / (4 * 4.849 * K) * 4.849 = 3 * c ^ 2 * v - c ^ 4 * (K * v ^ 2) := by
  intro c
  have hc : c ^ 2 = 3 / (2 * K * v) := Real.sq_sqrt (by positivity)
  rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
  field_simp
  ring

theorem fourth_lower {α : Type} [Fintype α] (y : α → ℝ)
    (hy : mean y = 0) {v K : ℝ} (hv : 0 < v) (hk : 0 < K)
    (h₂ : mean (fun ω => y ω ^ 2) = v)
    (h₄ : mean (fun ω => y ω ^ 4) ≤ K * v ^ 2) :
    9 / (4 * 4.849 * K) ≤ mean (fun ω => if y ω ≤ 0 then 1 else 0) := by
  let c := Real.sqrt (3 / (2 * K * v))
  have hc : 0 < c := by unfold c; positivity
  have h : mean (fun ω => 3 * c ^ 2 * y ω ^ 2 - c ^ 4 * y ω ^ 4 - 2 * c * y ω)
      ≤ mean (fun ω => 4.849 * (if y ω ≤ 0 then 1 else 0)) := by
    apply mean_mono
    intro ω
    have h := quartic (c * y ω)
    have e : c * y ω ≤ 0 ↔ y ω ≤ 0 := by
      simpa using (mul_le_mul_iff_right₀ hc (b := y ω) (c := 0))
    rw [if_congr e rfl rfl] at h
    linarith only [h]
  rw [mean_sub, mean_sub, mean_scale, mean_scale, mean_scale, mean_scale, hy, h₂] at h
  apply (mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 4.849)).mp
  rw [optimize hk hv, mul_comm _ (4.849 : ℝ)]
  change 3 * c ^ 2 * v - c ^ 4 * (K * v ^ 2) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ c ^ 4)]

end AkitaOriginal.Stock
