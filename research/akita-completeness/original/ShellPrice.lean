import ShellTruth
import ShellRadius

open Finset AkitaFilter
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

theorem ceil_price (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (b:ℝ) * ((a/b + 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem min_radius {i : ℕ} (hi : i < 8990) : 0.019 ≤ ‖z i‖ := by
  obtain ⟨h,_,hx,_⟩ := radius_bounds (valid hi)
  have hr : (1900001:ℝ) ≤ radius i := by exact_mod_cast h
  norm_num [G] at hx
  linarith

private theorem price_algebra {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 6 * 27^3 * (10^8)^6 * (b^6+a^6) * 10^5 ≤ a^6 * b^6 * f) :
    6 * 27^3 * (1/(a/10^8)^6 + 1/(b/10^8)^6) ≤ f/10^5 := by
  field_simp
  linarith

theorem fr_upper {i : ℕ} (hi : i < 8990) : radialWeight ‖z i‖ ≤ (fr i:ℝ)/T := by
  obtain ⟨_,hr,_,hu,_⟩ := radius_bounds (valid hi)
  norm_num [G] at hr hu
  have ha : 0 < 1299990000 - (radius i + 2) := by omega
  have hc : (↑(1299990000 - (radius i + 2) : ℕ) : ℝ) / 10^8 ≤ 12.9999 - ‖z i‖ := by
    rw [Nat.cast_sub (by omega : radius i+2 ≤ 1299990000)]
    push_cast
    linarith
  have hq := ceil_price (numRad i * T) (denRad i) (by unfold denRad; positivity)
  change (↑(numRad i * T) : ℝ) ≤ (denRad i : ℝ) * (fr i : ℝ) at hq
  simp only [numRad,denRad,G,T,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at hq
  have h := price_algebra (a:=↑(1299990000 - (radius i + 2) : ℕ)) (b:=1230000000)
    (f:=fr i) (by positivity) (by norm_num) hq
  rw [show (1230000000:ℝ)/10^8=12.3 by norm_num] at h
  unfold radialWeight
  rw [show (T:ℝ) = 10^5 by norm_num [T]]
  refine le_trans ?_ h
  gcongr

theorem gr_upper {i : ℕ} (hi : i < 8990) : radialWeight ‖z i‖ / ‖z i‖ ≤ (gr i:ℝ)/T := by
  obtain ⟨hr,_,hl,_⟩ := radius_bounds (valid hi)
  have hq := ceil_price (fr i * G) (radius i - 1) (by omega)
  change (↑(fr i * G) : ℝ) ≤ (↑(radius i - 1 : ℕ) : ℝ) * (gr i : ℝ) at hq
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ radius i),Nat.cast_one] at hq
  have ht : (0:ℝ) < T := by norm_num [T]
  have hg : (0:ℝ) < G := by norm_num [G]
  have hp := (by norm_num : (0:ℝ)<0.019).trans_le (min_radius hi)
  refine le_trans (div_le_div_of_nonneg_right (fr_upper hi) hp.le) ?_
  rw [div_div, div_le_div_iff₀ (by positivity) ht]
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_left (hq.trans
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))) ht.le]

end
end AkitaOriginal.Stock.Incidence.Cert
