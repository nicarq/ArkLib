import ShellAngle
open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

private theorem dist_est {a b x y d : ℝ} (ha : |a - 4*S - S*x| ≤ 4)
    (hb : |b - 4*S - S*y| ≤ 4) (hd : |x-y| ≤ d) : |a-b| ≤ S*d + 8 := by
  have hp := (abs_le.mp hd)
  have hs := Nat.cast_nonneg (α:=ℝ) S
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,mul_le_mul_of_nonneg_left hp.1 hs,
    mul_le_mul_of_nonneg_left hp.2 hs]

theorem direct_dist (i j k : ℕ) :
    (direct i j k:ℝ) ≤ S * ‖z i-η^k*z j‖ + 8 := by
  have hx := plane_error i 0
  have hy := plane_im i 0
  simp only [pow_zero,one_mul,zero_add] at hx hy
  unfold direct
  rw [Nat.cast_max,max_le_iff,natDist,natDist]
  exact ⟨dist_est hx (plane_error j k) (Complex.abs_re_le_norm _),
    dist_est hy (plane_im j k) (Complex.abs_im_le_norm _)⟩

private theorem close_dist {i j k : ℕ} (hk : k = 0 ∨ k = 1 ∨ k = 63) (h : 700 ≤ gap i j)
    (hj : j < 4) :
    (gap i j:ℝ) ≤ G * ‖z i - η^k*z (i+j)‖ := by
  let m := min (direct i (i+j) 0) (min (direct i (i+j) 1) (direct i (i+j) 63))
  have hm : m ≤ direct i (i+j) k := by
    rcases hk with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hq : gap i j = m*G/S-1 := ite_eq_left hj
  rw [hq] at h ⊢
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (m*G) S)
  rw [Nat.cast_mul,Nat.cast_mul] at h₁
  rw [Nat.cast_sub (by omega : 1 ≤ m*G/S),Nat.cast_one]
  have h₂ : (m:ℝ) ≤ S*‖z i - η^k*z (i+j)‖+8 :=
    (Nat.cast_le.mpr hm).trans (direct_dist _ _ _)
  apply le_of_mul_le_mul_left _ (by norm_num [S] : 0 < (S:ℝ))
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) G),
    (by norm_num [G,S] : (8:ℝ)*G ≤ S)]

theorem bin_gap {i j k a b : ℕ} (hj : j < 8990) (hk : k = 0 ∨ k = 1 ∨ k = 63)
    (hp : (a,b) ∈ steps) (ha : i+a ≤ j) (hb : j < i+b) :
    700 ≤ gap i a ∧ (gap i a:ℝ) ≤ G * ‖z i - η^k*z j‖ := by
  have hh := valid_gap (ha.trans_lt hj) hp
  refine ⟨hh,?_⟩
  by_cases hs : a < 4
  · have hu : j = i+a := by
      simp only [steps,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hp
      omega
    rw [hu]
    exact close_dist hk hh hs
  have hq : gap i a = radius (i+a)-radius i-3 := ite_eq_right hs
  rw [hq] at hh ⊢
  rw [Nat.cast_sub (by omega : 3 ≤ radius (i+a)-radius i),
    Nat.cast_sub (by omega : radius i ≤ radius (i+a)), Nat.cast_ofNat]
  have h₁ := (radius_bounds (valid hj)).2.2.1
  have h₂ := (radius_bounds (valid (i:=i) (by omega))).2.2.2.1
  have h₃ : (radius (i+a):ℝ) ≤ radius j := Nat.cast_le.mpr (radius_inc ha hj)
  have hd := norm_sub_norm_le (η^k*z j) (z i)
  rw [norm_sub_rev] at hd
  simp only [norm_mul,norm_pow,norm_eta,one_pow,one_mul] at hd
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) G)]

end
end AkitaOriginal.Stock.Incidence.Cert
