import ShellPoint

open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

theorem norm_approx {x y e D : ℝ} {w : ℂ} (h₁ : |x - w.re| ≤ e)
    (h₂ : |y - w.im| ≤ e) (he : 2 * e ^ 2 ≤ D ^ 2) (hD : 0 ≤ D) :
    |Real.sqrt (x^2 + y^2) - ‖w‖| ≤ D := by
  let u : ℂ := ⟨x,y⟩
  have hu : Real.sqrt (x^2+y^2) = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u),Complex.sq_norm,Complex.normSq_apply]
    simp [u,sq]
  rw [hu]
  refine (abs_norm_sub_norm_le u w).trans (le_of_sq_le_sq ?_ hD)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  change (x-w.re)*(x-w.re)+(y-w.im)*(y-w.im) ≤ _
  have hx := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hx hy
  linarith

theorem norm_plane (i : ℕ) :
    |Real.sqrt (((plane i 0 : ℝ)-4*S)^2 + ((plane i 48 : ℝ)-4*S)^2) - S * ‖z i‖| ≤ 6 := by
  have h₁ := plane_error i 0
  have h₂ := plane_im i 0
  have h := norm_approx (x := (plane i 0 : ℝ)-4*S) (y := (plane i 48 : ℝ)-4*S)
    (e:=4) (D:=6) (w:=(S : ℂ)*z i) (by simpa [Complex.mul_re] using h₁)
    (by simpa [Complex.mul_im] using h₂) (by norm_num) (by norm_num)
  simpa [norm_mul] using h

theorem norm_of_sector {w : ℂ} (hw : 0 < w.re) (hs : |w.im| ≤ 0.05 * w.re) :
    ‖w - (‖w‖ : ℂ)‖ ≤ 0.051 * ‖w‖ := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsq
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];ring
  have h' : ‖w‖ ≤ 1.00125 * w.re := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg w.re]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_le_mul_of_nonneg_right h' (norm_nonneg w),sq_nonneg ‖w‖]

end
end AkitaOriginal.Stock.Incidence.Cert
