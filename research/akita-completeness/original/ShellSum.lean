import ShellPairs

open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert
noncomputable section

abbrev Index := Fin 8990 × Fin 64
def point (x : Index) := η^x.2.val*z x.1.val

theorem total_cp : (∑ i : Fin 8990, ∑ j : Fin 8990, cp i.val j.val) ≤
    4814988089232 / 100000 := by
  have h := sum_le_sum (s:=range 8990) (fun i _ => charge_bill i)
  rw [totals.2.2,← Fin.sum_univ_eq_sum_range] at h
  simp_rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [cp,← sum_div,← Nat.cast_sum]
  rw [show (T:ℝ) = 100000 by norm_num [T]]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem total_gp : (∑ i : Fin 8990, gp i.val) = 62934587 / 100000 := by
  have h := totals.2.1
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [gp,← sum_div,← Nat.cast_sum,h]
  norm_num [T]

theorem total_budget : (64:ℝ) * ∑ i : Fin 8990, ∑ j : Fin 8990, budget i.val j.val ≤
    575360^2 * 0.20 := by
  have he : (∑ i : Fin 8990, ∑ j : Fin 8990, cp j.val i.val) =
      ∑ i : Fin 8990, ∑ j : Fin 8990, cp i.val j.val := sum_comm
  simp only [budget,sum_add_distrib,← sum_mul,← sum_div,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,he,total_gp,Nat.cast_ofNat]
  linarith only [total_cp]

theorem total_radial : (∑ x : Index, radialWeight ‖point x‖) ≤ 575360*0.103 := by
  rw [Fintype.sum_prod_type]
  simp only [point,norm_mul,norm_pow,norm_eta,one_pow,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have h := sum_le_sum (s:=univ) (fun i : Fin 8990 => fun _ => fr_upper i.isLt)
  have hf := totals.1
  rw [← Fin.sum_univ_eq_sum_range] at hf
  rw [← sum_div,← Nat.cast_sum,hf,show (T:ℝ)=100000 by norm_num [T]] at h
  push_cast at h ⊢
  linarith only [h]

theorem shifted (i j : Fin 8990) (a k : Fin 64) :
    ‖point (i,a) - point (j,a+k)‖ = ‖z i.val - η^k.val*z j.val‖ := by
  simp only [point,Fin.val_add,eta_mod,pow_add,mul_assoc,←mul_sub,norm_mul,norm_pow,norm_eta,
    one_pow,one_mul]

theorem separation (x y : Index) (h : x ≠ y) : 0.000007 ≤ ‖point x - point y‖ := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain ⟨k,rfl⟩ := (Equiv.addLeft a).surjective b
  change 0.000007 ≤ ‖point (i,a)-point (j,a+k)‖
  rw [shifted]
  by_cases hk : far k.val
  · exact (far_pair i.isLt j.isLt hk).1
  have hn : k.val = 0 ∨ k.val = 1 ∨ k.val = 63 := by unfold far at hk;omega
  apply (near_total i.isLt j.isLt hn).1
  by_contra! ht
  apply h
  rw [Fin.ext ht.1,show k = 0 from Fin.ext ht.2]
  change (j,a) = (j,a+0)
  rw [add_zero]

theorem point_inj : Function.Injective point := by
  intro x y he
  by_contra hn
  have h := separation x y hn
  rw [he,sub_self,norm_zero] at h
  norm_num at h

private theorem each_sum (i j : Fin 8990) (a : Fin 64) :
    (∑ b : Fin 64, pairWeight (point (i,a)) (point (j,b))) ≤ budget i.val j.val := by
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (angle_sum i.isLt j.isLt)
  intro k _
  change pairWeight (point (i,a)) (point (j,a+k)) = _
  rw [pairWeight,pairWeight,shifted]
  simp [point]

theorem total_inverse :
    (∑ x : Index, ∑ y : Index, pairWeight (point x) (point y)) ≤ 575360 ^ 2 * 0.20 := by
  simp only [Fintype.sum_prod_type]
  refine le_trans ?_ total_budget
  rw [show (64:ℝ)*(∑ i : Fin 8990,∑ j : Fin 8990,budget i.val j.val) =
    ∑ i : Fin 8990,∑ _a : Fin 64,∑ j : Fin 8990, budget i.val j.val by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]]
  exact sum_le_sum fun i _ => sum_le_sum fun a _ => sum_le_sum fun j _ => each_sum i j a

end
end AkitaOriginal.Stock.Incidence.Cert
