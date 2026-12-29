import ShellGeom

open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

theorem radius_bounds {i : ℕ} (hi : good i = true) :
    1900000 < radius i ∧ radius i ≤ 4*G ∧
    (radius i : ℝ) - 1 ≤ G * ‖z i‖ ∧ G * ‖z i‖ ≤ (radius i : ℝ) + 2 ∧
    ‖z i - (‖z i‖ : ℂ)‖ ≤ 0.051 * ‖z i‖ := by
  unfold good at hi
  obtain ⟨hr,hr',hx,hy,hlo,hhi,_⟩ := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).1
  refine ⟨hr,hr',?_⟩
  have hs : 0 < (S : ℝ) := by norm_num [S]
  have hg : 0 < (G : ℝ) := by norm_num [G]
  have h₁ := plane_error i 0
  have h₂ := plane_im i 0
  simp only [pow_zero,one_mul,zero_add,abs_le] at h₁ h₂
  have hx' : (4:ℝ)*S+4 < plane i 0 := by exact_mod_cast hx
  have hy' : (1000:ℝ) * (Nat.dist (plane i 48) (4*S) + (4:ℝ)) ≤
      50 * (((plane i 0 - 4*S - 4 : ℕ) : ℝ)) := by exact_mod_cast hy
  rw [natDist,Nat.cast_sub (by omega : 4 ≤ plane i 0 - 4*S),
    Nat.cast_sub (by omega : 4*S ≤ plane i 0)] at hy'
  push_cast at hy'
  have hsector : ‖z i - (‖z i‖ : ℂ)‖ ≤ 0.051 * ‖z i‖ := by
    apply norm_of_sector
    · apply pos_of_mul_pos_right _ hs.le
      linarith only [h₁,hx']
    rw [abs_le]
    have ha := abs_le.mp (show |(plane i 48:ℝ) - 4*S| ≤ |(plane i 48:ℝ) - 4*S| from le_rfl)
    constructor <;> apply le_of_mul_le_mul_left _ hs <;> linarith only [h₁,h₂,hy',ha]
  have hh : 6*G ≤ S*(radius i+2) := by
    have h := Nat.mul_le_mul_left S (show 1900000 ≤ radius i+2 by omega)
    exact (by decide : 6*G ≤ S*1900000).trans h
  have hl := Nat.cast_le (α:=ℝ) |>.mpr hlo
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hhi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (show 1 ≤ radius i by omega),
    Nat.cast_sub (show 4*S ≤ plane i 0 by omega),Nat.cast_sub hh,natDist,Nat.cast_ofNat,
    Nat.cast_one,sq_abs] at hl hu
  let v := Real.sqrt (((plane i 0:ℝ)-4*S)^2 + ((plane i 48:ℝ)-4*S)^2)
  have hv : v ^ 2 = ((plane i 0:ℝ)-4*S)^2 + ((plane i 48:ℝ)-4*S)^2 :=
    Real.sq_sqrt (by positivity)
  have hvl : (S:ℝ)*(radius i-1)+6*G ≤ v*G := by
    apply le_of_sq_le_sq _ (by unfold v; positivity)
    rw [mul_pow,hv]
    exact hl
  have hvu : v*G ≤ (S:ℝ)*(radius i+2)-6*G := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr (by exact_mod_cast hh))
    rw [mul_pow,hv]
    exact hu
  have hd : |v-(S:ℝ)*‖z i‖| ≤ 6 := norm_plane i
  have h := abs_le.mp hd
  refine ⟨?_,?_,hsector⟩
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hvl,mul_le_mul_of_nonneg_right h.2 hg.le]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hvu,mul_le_mul_of_nonneg_right h.1 hg.le]

end
end AkitaOriginal.Stock.Incidence.Cert
