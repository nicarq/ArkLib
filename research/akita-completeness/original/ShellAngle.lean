import ShellChord
open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

private theorem two_rays (u : ℂ) (hu : ‖u‖ = 1) (r s : ℝ) :
    ‖1-u‖ * ((r+s)/2) ≤ ‖(r:ℂ)-u*(s:ℂ)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hs : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu]; norm_num
  have hp : 0 ≤ 1 + u.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm u)).1]
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im]
  linear_combination (((r+s)/2)^2 - s^2) * hs + (1/2) * mul_nonneg (sq_nonneg (r-s)) hp

theorem angle_dist {i j : ℕ} (hi : i < 8990) (hj : j < 8990) (k : ℕ) :
    (‖1-η^k‖-0.102) * ((‖z i‖+‖z j‖)/2) ≤ ‖z i - η^k*z j‖ := by
  have hx := (radius_bounds (valid hi)).2.2.2.2
  have hy := (radius_bounds (valid hj)).2.2.2.2
  have h := two_rays (η^k) (by simp) ‖z i‖ ‖z j‖
  have hp : ‖(‖z i‖:ℂ)-η^k*(‖z j‖:ℂ)‖ ≤
      ‖z i-(‖z i‖:ℂ)‖ + ‖z i - η^k*z j‖ + ‖z j-(‖z j‖:ℂ)‖ := by
    rw [show (‖z i‖:ℂ)-η^k*(‖z j‖:ℂ) = ((‖z i‖:ℂ)-z i+(z i-η^k*z j))+
      η^k*(z j-(‖z j‖:ℂ)) by ring]
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) ?_) ?_)
    · rw [norm_sub_rev (‖z i‖:ℂ)]
    · simp
  linarith

private theorem mean_lower {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hs : 0 < s) : min a b ≤ ((a/r+b/s)/2)*((r+s)/2) := by
  have h : 0 ≤ min a b := le_min ha hb
  refine le_trans (b:=((min a b/r+min a b/s)/2)*((r+s)/2)) ?_ ?_
  · field_simp
    nlinarith only [mul_nonneg h (sq_nonneg (r-s))]
  · gcongr
    · exact min_le_left _ _
    · exact min_le_right _ _

def gp (i : ℕ) : ℝ := (gr i:ℝ)/T
def ap (k : ℕ) : ℝ := (angular k:ℝ)/T

theorem far_pair {i j k : ℕ} (hi : i < 8990) (hj : j < 8990) (hk : far k) :
    0.000007 ≤ ‖z i - η^k*z j‖ ∧
    pairWeight (z i) (η^k*z j) ≤ ((gp i+gp j)/2) * ap k := by
  have hr := min_radius hi
  have hs := min_radius hj
  have hm : 0.019 ≤ (‖z i‖+‖z j‖)/2 := by linarith
  obtain ⟨hp,hq⟩ := far_bound hk
  have hd := angle_dist hi hj k
  have hd' : 0.000007 ≤ ‖z i - η^k*z j‖ := by
    refine le_trans ?_ hd
    exact le_trans (by norm_num : (0.000007:ℝ) ≤ 0.09*0.019)
      (mul_le_mul hp hm (by norm_num) (by linarith))
  refine ⟨hd',?_⟩
  simp only [pairWeight,norm_mul,norm_pow,norm_eta,one_pow,one_mul]
  let c := (gp i + gp j)/2
  have hc : 0 ≤ c := by unfold c gp;positivity
  have hu : min (radialWeight ‖z i‖) (radialWeight ‖z j‖) ≤ c*((‖z i‖+‖z j‖)/2) := by
    refine (mean_lower (r:=‖z i‖) (s:=‖z j‖) (radial_nonneg _) (radial_nonneg _) (by linarith) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add (gr_upper hi) (gr_upper hj)) (by norm_num))
      (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hc)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) (by linarith)]
  exact le_trans (mul_le_mul_of_nonneg_right hu (by linarith))
    (by rw [mul_assoc,mul_comm _ (‖1-η^k‖-0.102)]; exact mul_le_mul_of_nonneg_left hd hc)

end
end AkitaOriginal.Stock.Incidence.Cert
