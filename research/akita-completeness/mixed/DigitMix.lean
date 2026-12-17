import MaskBits
import Residual

open Finset
namespace AkitaMixed

theorem twoMasks {ι : Type*} [Fintype ι] (a b w : ι → ℝ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∑ i, w i * (a i)^2 ≤ ε) (hb : ∑ i, w i * (b i)^2 ≤ ε) :
    ∑ i, w i * (a i * b i) ≤ ε := by
  have h : ∑ i, w i * (a i * b i) ≤ ∑ i, (w i * (a i)^2 + w i * (b i)^2)/2 := by
    apply sum_le_sum
    intro i _
    nlinarith [mul_nonneg (hw i) (sq_nonneg (a i - b i))]
  rw [← sum_div, sum_add_distrib] at h
  linarith

theorem spectrumCost {ι : Type*} [Fintype ι] (coef original smoothed : ι → ℂ)
    (ε limit : ℝ) (he : 0 ≤ ε)
    (modes : ∀ i, ‖original i - smoothed i‖ ≤ ε)
    (budget : ∑ i, ‖coef i‖ ≤ limit) :
    ‖(∑ i, coef i * original i) - ∑ i, coef i * smoothed i‖ ≤ limit * ε := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right budget he)
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (modes i) (norm_nonneg _)

theorem laneShift (a m : ℝ) (h : m ≤ 22) (w : ℝ) (hw : 0 ≤ w) :
    w * a^2 ≤ w * (a^2 - m) + 22*w := by nlinarith

theorem clippedPenalty (b z d x : ℝ) (hb : 0 ≤ b) (hd : d ≤ x) :
    AkitaExterior.penalty b z d ≤ 2*b*z*x + b*x^2 := by
  refine (AkitaExterior.penaltyMono hb z hd).trans ?_
  rcases le_total 0 (x+z) with h|h
  · exact (AkitaExterior.penaltyQuadratic h).le
  · rw [AkitaExterior.penalty, max_eq_left h]
    nlinarith [mul_nonneg hb (sq_nonneg (x+z))]

theorem pricePair (b z x y u v g r : ℝ) (hb : 0 ≤ b) (hx : x ≤ u) (hy : y ≤ v)
    (test : r ≤ g + 2 * AkitaExterior.penalty b z ((x+y)/2)) :
    r ≤ g + (2*b*z*u + b*u^2) + (2*b*z*v + b*v^2) := by
  have h := clippedPenalty b z ((x+y)/2) ((u+v)/2) hb (by linarith)
  nlinarith [mul_nonneg hb (sq_nonneg (u-v))]

theorem poweredTail {ι : Type*} [Fintype ι] (w x : ι → ℝ) (k : ℕ)
    (r limit : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (bound : ∑ i, w i * x i^(2*k) ≤ limit) :
    (∑ i, if r < x i then w i else 0) ≤ limit / r^(2*k) := by
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  rw [sum_mul]
  refine le_trans (sum_le_sum (s := univ) fun i _ => ?_) bound
  split
  next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h.le _) (hw i)
  next _ =>
    rw [zero_mul, pow_mul]
    exact mul_nonneg (hw i) (pow_nonneg (sq_nonneg _) _)

end AkitaMixed
