import Reuse

open scoped BigOperators
open Finset

namespace AkitaShrink

variable {A : Type*} [Fintype A] [Nonempty A]

theorem triangle (f : A → ℂ) : ‖𝔼 a, f a‖ ≤ 𝔼 a, ‖f a‖ := by
  simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

noncomputable def rms (f : A → ℂ) := Real.sqrt (𝔼 x, ‖f x‖ ^ 2)

theorem shrink_two (f g p r z : A → ℂ)
    (hg : ∀ x, ‖g x‖ = 1) (hz : ∀ x, ‖z x‖ = 1) :
    ‖𝔼 x, f x * g x * z x‖ ≤
      ‖𝔼 x, p x * r x * z x‖ + rms (f-p) + rms p * rms (g-r) := by
  have point (x : A) :
      f x * g x * z x = p x * r x * z x +
      (f-p) x * g x * z x + p x * (g-r) x * z x := by
    simp only [Pi.sub_apply]
    ring
  have first : ‖𝔼 x, (f-p) x * g x * z x‖ ≤ rms (f-p) := by
    refine (triangle _).trans ?_
    simp only [norm_mul, hg, hz, mul_one]
    simpa [rms] using AkitaReuse.root_cs (fun x => ‖(f-p) x‖) (fun _ => 1)
  have second : ‖𝔼 x, p x * (g-r) x * z x‖ ≤ rms p * rms (g-r) := by
    refine (triangle _).trans ?_
    simp only [norm_mul, hz, mul_one]
    exact AkitaReuse.root_cs _ _
  simp only [point, expect_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl first)) second)

theorem scalar_bound (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ 3) :
    (434 : ℝ) ^ m / (2^32-99) < 1 / 50 := by
  interval_cases m <;> norm_num

theorem fourth_bound (x y b : ℝ) (hx : x ≤ 193/1000) (hy : y ≤ 193/1000)
    (hb : b ≤ 68^2 * 434^2 / (2^32-99)) :
    b + x + (1 + 1/5000) * y < 3/5 := by
  linarith

theorem no_short_relation (q j k : ℤ) (bound : j^2 + k^2 < q)
    (divides : q ∣ j^2 + k^2) : j = 0 ∧ k = 0 := by
  have hn : 0 ≤ j^2 + k^2 := by positivity
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides (by omega)
  constructor <;> nlinarith [sq_nonneg j, sq_nonneg k]

theorem filter_width (j k : ℤ) (hj : |j| < 32768) (hk : |k| < 32768) :
    j^2 + k^2 < 2^32-99 := by
  have a : |j|^2 < 32768^2 := pow_lt_pow_left₀ hj (abs_nonneg _) (by decide)
  have b : |k|^2 < 32768^2 := pow_lt_pow_left₀ hk (abs_nonneg _) (by decide)
  rw [sq_abs] at a b
  linarith

theorem square_root_relation {q : ℕ} (s : ZMod q) (hs : s^2 = -1) (j k : ℤ)
    (eq : (j : ZMod q) + s*k = 0) : (q : ℤ) ∣ j^2 + k^2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination (↑j - s * ↑k) * eq + (↑k : ZMod q)^2 * hs

end AkitaShrink
