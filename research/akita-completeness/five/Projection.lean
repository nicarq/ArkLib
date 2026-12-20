import Mathlib

open scoped RealInnerProductSpace

namespace AkitaProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pair_residual (u v p t : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 3/5) :
    r * ⟪u, v⟫ - r^2 ≤
      (1-r^2) * ((‖u-p‖^2 + ‖v-t‖^2)/2 + 3/5 * |⟪p, t⟫|) := by
  have h₁ := mul_nonneg (show 0 ≤ 1-r by linarith)
    (sq_nonneg ‖u+v - (1+r) • (p+t)‖)
  have h₂ := mul_nonneg (show 0 ≤ 1+r by linarith)
    (sq_nonneg ‖u-v - (1-r) • (p-t)‖)
  have h₃ : r * ⟪p, t⟫ ≤ 3/5 * |⟪p, t⟫| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans
      (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 1-r^2 by nlinarith)
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_right, hu, hv] at h₁ h₂ ⊢
  linear_combination h₁/4 + h₂/4 + h₄

theorem optimize (z x : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (bound : ∀ r : ℝ, 0 ≤ r → r ≤ 3/5 → r*z - r^2 ≤ (1-r^2)*x) :
    z^2 ≤ 1/4 + 2*x := by
  by_cases large : 15/17 ≤ z
  · have aux := bound (3/5) (by norm_num) le_rfl
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*z-7 by linarith)
      (show z-1 ≤ 0 by linarith)]
  let s := Real.sqrt (1-z^2)
  have hpos : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = 1-z^2 := Real.sq_sqrt (by nlinarith)
  have slow : 8/17 ≤ s := by nlinarith
  have d : 0 < 1+s := by positivity
  let r := z/(1+s)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 3/5 := (div_le_iff₀ d).mpr (by linarith)
  have h : r*(1+s) = z := div_mul_cancel₀ _ d.ne'
  have a : r*z = 1-s := by
    apply mul_right_cancel₀ d.ne'
    linear_combination z * h + hsq
  have b : r^2 * (1+s) = 1-s := by linear_combination r * h + a
  have key : (1-s)/2 ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-r^2 by nlinarith)
    linarith only [bound r hr hr', a, b]
  nlinarith [sq_nonneg (s-1/2)]

theorem geometry (u v p t : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : 0 ≤ ⟪u, v⟫) :
    ⟪u, v⟫^2 ≤ 1/4 + 2*((‖u-p‖^2 + ‖v-t‖^2)/2 + 3/5 * |⟪p, t⟫|) := by
  have h := sq_nonneg ‖u-v‖
  rw [norm_sub_sq_real, hu, hv] at h
  exact optimize _ _ hz (by linarith) (pair_residual u v p t hu hv)

theorem alias_loss (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |(1-x)*(1-y)-1| ≤ x+y := by
  rw [abs_le]
  constructor <;> nlinarith

theorem scalar_cost (e k : ℝ) (he : e ≤ 22172/10^5) (hk : k ≤ 37232/10^6) :
    1/4 + 2*(e+3/5*k) < 739/1000 := by linarith

end AkitaProjection
