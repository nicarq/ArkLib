import RetainedLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Retained

theorem anti {p a : ℝ} (h : p ≤ a) (ha : a ≤ 1) :
    density a ≤ density p := by
  unfold density retryWeight
  exact sum_le_sum fun i _ =>
    pow_le_pow_left₀ (sub_nonneg.mpr ha) (sub_le_sub_left h 1) i

theorem above {a k p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ha : a ≤ 1)
    (hk : k * a = 1) :
    miss p + lost k p ≤ deficit k p + miss a := by
  rw [joint]
  have hn : 0 ≤ miss a := pow_nonneg (sub_nonneg.mpr ha) _
  apply max_le
  · rcases le_total p a with h | h
    · have hq : density a * a ≤ k * a := by
        rw [hk,density_mul]
        exact sub_le_self _ hn
      have ha₀ : 0 < a := lt_of_le_of_ne (hp.trans h) (fun hz => by
        rw [←hz,mul_zero] at hk; norm_num at hk)
      have hs := mul_le_mul_of_nonneg_right (anti h ha) hp
      have ht := mul_le_mul_of_nonneg_left h
        (sub_nonneg.mpr (le_of_mul_le_mul_right hq ha₀))
      linarith only [hs,ht,hk,density_mul p,density_mul a,
        show 1 - k*p ≤ deficit k p from le_max_right _ _]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left h 1) 4096).trans
      (le_add_of_nonneg_left (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right hn)

theorem forty {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    miss p + lost 40 p ≤ deficit 40 p + 1 / 2 ^ 149 :=
  (above (a := 1/40) hp hu (by norm_num) (by norm_num)).trans
    (add_le_add le_rfl (by unfold miss; rw [show (1:ℝ) - 1/40 = 39/40 by norm_num]; exact retry_price))

end AkitaOriginal.Stock.Retained
