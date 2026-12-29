import ShellBins
open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

private theorem flip_dist {k l : ℕ} (h : η^k * η^l = 1) (x y : ℂ) :
    ‖x-η^k*y‖ = ‖y-η^l*x‖ := by
  rw [← one_mul ‖y-η^l*x‖,← show ‖η^k‖ = 1 by simp,← norm_mul,mul_sub,← mul_assoc,h,one_mul,
    norm_sub_rev]

theorem near_total {i j k : ℕ} (hi : i < 8990) (hj : j < 8990)
    (hk : k = 0 ∨ k = 1 ∨ k = 63) :
    ((i ≠ j ∨ k ≠ 0) → 0.000007 ≤ ‖z i-η^k*z j‖) ∧
    pairWeight (z i) (η^k*z j) ≤ cp i j + cp j i + 12*gp i := by
  have hc : 0 ≤ cp i j := by unfold cp;positivity
  have hc' : 0 ≤ cp j i := by unfold cp;positivity
  have hg : 0 ≤ gp i := by unfold gp;positivity
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨hs,hp⟩ := near_pair hj h hk
    exact ⟨fun _ => hs,by linarith⟩
  · by_cases h0 : k = 0
    · subst k
      simp only [pow_zero,one_mul,ne_eq,not_true_eq_false,or_self,false_implies,true_and,
        pairWeight,sub_self,norm_zero,div_zero]
      positivity
    have he : ‖z i - η^k*z i‖ = ‖1-η^k‖ * ‖z i‖ := by
      rw [← norm_mul,sub_mul,one_mul]
    have hq := chord_pos (by omega : k < 64) h0
    have hz := min_radius hi
    have hd : 0.000007 ≤ ‖z i - η^k*z i‖ := by rw [he];nlinarith
    refine ⟨fun _ => hd,?_⟩
    simp only [pairWeight,norm_mul,norm_pow,norm_eta,one_pow,one_mul,min_self]
    have hl : radialWeight ‖z i‖ ≤ gp i * ‖z i‖ :=
      (div_le_iff₀ (by linarith)).mp (gr_upper hi)
    rw [div_le_iff₀ (by linarith),he]
    have hm : 0 ≤ gp i * ‖z i‖ := by positivity
    rw [← he]
    calc
      _ ≤ 12 * gp i * ‖z i-η^k*z i‖ := by
        rw [he]
        linarith only [hl,hm,mul_le_mul_of_nonneg_left hq hm]
      _ ≤ _ := by gcongr; linarith
  · have hx : ∃ l : ℕ, (l = 0 ∨ l = 1 ∨ l = 63) ∧ η^k*η^l=1 := by
      have he : η ^ 64 = 1 := (eta_mod 64).symm.trans (by norm_num)
      rcases hk with rfl|rfl|rfl
      · exact ⟨0,by simp,by simp⟩
      · exact ⟨63,by simp,by rw [← pow_add];exact he⟩
      · exact ⟨1,by simp,by rw [← pow_add];exact he⟩
    obtain ⟨l,hl,he⟩ := hx
    obtain ⟨hs,hp⟩ := near_pair hi h hl
    have hu : pairWeight (z i) (η^k*z j) = pairWeight (z j) (η^l*z i) := by
      simp only [pairWeight,norm_mul,norm_pow,norm_eta,one_pow,one_mul,flip_dist he]
      rw [min_comm]
    rw [hu,flip_dist he]
    exact ⟨fun _ => hs,by linarith⟩

def budget (i j : ℕ) := ((gp i+gp j)/2) * (64*1.39) + (cp i j + cp j i + 12*gp i) * 3
def nearFlag (k : ℕ) : ℕ := if far k then 0 else 1

theorem angle_sum {i j : ℕ} (hi : i < 8990) (hj : j < 8990) :
    (∑ k : Fin 64, pairWeight (z i) (η^k.val*z j)) ≤ budget i j := by
  have hm : 0 ≤ (gp i + gp j)/2 := by unfold gp;positivity
  have hf : (∑ k : Fin 64, (nearFlag k.val : ℝ)) = 3 := by
    have hn : sumTo 64 nearFlag = 3 := by decide +kernel
    rw [sumTo_eq,← Fin.sum_univ_eq_sum_range] at hn
    rw [← Nat.cast_sum,hn,Nat.cast_ofNat]
  refine le_trans (b:=∑ k : Fin 64, (((gp i+gp j)/2)*ap k.val+
    (cp i j+cp j i+12*gp i)*(nearFlag k.val:ℝ))) (sum_le_sum ?_) ?_
  · intro k _
    by_cases hk : far k.val
    · rw [nearFlag,ite_eq_left hk,Nat.cast_zero,mul_zero,add_zero]
      exact (far_pair hi hj hk).2
    · have hn : k.val = 0 ∨ k.val = 1 ∨ k.val = 63 := by unfold far at hk;omega
      rw [nearFlag,ite_eq_right hk,Nat.cast_one,mul_one]
      exact (near_total hi hj hn).2.trans
        (le_add_of_nonneg_left (mul_nonneg hm (by unfold ap;positivity)))
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hf]
    exact add_le_add_left (mul_le_mul_of_nonneg_left angular_total hm) _

end
end AkitaOriginal.Stock.Incidence.Cert
