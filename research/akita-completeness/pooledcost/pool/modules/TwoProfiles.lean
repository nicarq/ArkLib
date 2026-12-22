import Pool.GateTransfer
import Mathlib.Tactic.Positivity

namespace PooledCost.LocalPrice

def signed (x : ℚ) : ℚ := 31 * (x^4 + 4 * (27/25)^3 * x + 3 * (27/25)^4) +
  460 * (x + 27/25)^2

theorem positive_extension (x : ℚ) (h : -(27/25) ≤ x) :
    signed x ≤ signed (max x 0) := by
  rcases le_total 0 x with h0 | h0
  · rw [max_eq_left h0]
  rw [max_eq_right h0]
  have h1 := mul_nonneg (show 0 ≤ x + 27/25 by linarith) (show 0 ≤ -x by linarith)
  have h2 := mul_nonneg h1 (sq_nonneg x)
  have h3 := mul_nonneg h1 (show 0 ≤ -x by linarith)
  unfold signed
  linarith only [h1, h2, h3, h0]

theorem upper_quartic (x a t v : ℚ) (ht : 0 < t)
    (hprice : 31 + 17965692/15625 / (4*t^3) + 460 / (2*t^2) ≤ a)
    (hbudget : 259011513/390625 + 17965692/15625 * (3*t/4) + 230*t^2 + a*v ≤ 1030) :
    signed x + a*v ≤ 1030 + a*x^4 := by
  have l : x ≤ (3*t/4) + x^4 / (4*t^3) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*t^3)]
    have hs := mul_nonneg (sq_nonneg (x-t)) (add_nonneg (sq_nonneg (x+t))
      (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (sq_nonneg t)))
    linarith only [hs]
  have q : x^2 ≤ t^2/2 + x^4/(2*t^2) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*t^2)]
    linarith only [sq_nonneg (x^2 - t^2)]
  have h4 := mul_le_mul_of_nonneg_right hprice (show 0 ≤ x^4 by positivity)
  unfold signed
  have scaled := mul_le_mul_of_nonneg_left l (by norm_num : (0:ℚ) ≤ 17965692/15625)
  have scaled2 := mul_le_mul_of_nonneg_left q (by norm_num : (0:ℚ) ≤ 460)
  simp only [div_eq_mul_inv] at h4 scaled scaled2
  linarith only [scaled, scaled2, h4, hbudget]

theorem covered_profiles (x a v : ℚ) (hx : -(27/25) ≤ x)
    (lower : 8000 ≤ a) (upper : a ≤ 26000)
    (cases : v ≤ (241/1000)^4 ∨
      (9800 ≤ a ∧ v ≤ (256/1000)^4) ∨
      (10600 ≤ a ∧ v ≤ (2754/10000)^4)) :
    signed x + a*v ≤ 1030 + a*(max x 0)^4 := by
  refine le_trans (add_le_add (positive_extension x hx) le_rfl) ?_
  generalize max x 0 = y
  rcases le_total v (y^4) with hv | hv
  · have step (b t : ℚ) (hle : b ≤ a) (ht : 0 < t)
        (hprice : 31 + 17965692/15625 / (4*t^3) + 460 / (2*t^2) ≤ b)
        (hbudget : 259011513/390625 + 17965692/15625 * (3*t/4) + 230*t^2 + b*v ≤ 1030) :
        signed y + a*v ≤ 1030 + a*y^4 := by
      have h := upper_quartic y b t v ht hprice hbudget
      linarith only [h, mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv)]
    rcases cases with h | ⟨h,d⟩ | ⟨h,d⟩
    · exact step 8000 (3595/10000) lower (by norm_num) (by norm_num) (by linarith)
    · exact step 9800 (335/1000) h (by norm_num) (by norm_num) (by linarith)
    · exact step 10600 (325/1000) h (by norm_num) (by norm_num) (by linarith)
  · have hb : v ≤ (2754/10000)^4 := by
      rcases cases with h | ⟨h,d⟩ | ⟨h,d⟩ <;> linarith
    have h := upper_quartic y 26000 (2361/10000) v (by norm_num) (by norm_num) (by linarith)
    linarith only [h, mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr hv)]

end PooledCost.LocalPrice
