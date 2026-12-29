import ShellGap
open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert

def term (i j a b : ℕ) := if i+a ≤ j ∧ j < i+b then G / gap i a + 1 else 0

def charge (i j : ℕ) := fr i * ∑ p ∈ steps.toFinset, term i j p.1 p.2

theorem charge_bill (i : ℕ) : ∑ j ∈ range 8990, charge i j ≤ bill i := by
  simp only [charge,bill,← mul_sum]
  apply Nat.mul_le_mul_left
  rw [sum_comm,← List.sum_toFinset _ (by decide : steps.Nodup)]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  simp only [term,segment,← sum_filter,sum_const,smul_eq_mul]
  split_ifs with h
  · apply Nat.mul_le_mul_right
    have hsub : {j ∈ range 8990 | i+a ≤ j ∧ j < i+b} ⊆ Ico (i+a) (i+b) :=
      fun j hj => mem_Ico.mpr (mem_filter.mp hj).2
    simpa [Nat.card_Ico,Nat.add_sub_add_left] using card_le_card hsub
  · have he : {j ∈ range 8990 | i+a ≤ j ∧ j < i+b} = ∅ := by
      ext j
      simp only [mem_filter,mem_range,notMem_empty,iff_false]
      omega
    rw [he,card_empty,zero_mul]

private theorem covers {i j : ℕ} (hj : j < 8990) (h : i < j) :
    ∃ a b : ℕ, (a,b) ∈ steps ∧ i+a ≤ j ∧ j < i+b := by
  have hm : j-i ∈ Ico 1 8990 := mem_Ico.mpr ⟨by omega,by omega⟩
  have hc : ∀ d : ℕ, d ∈ Ico 1 8990 → ∃ a b : ℕ, (a,b) ∈ steps ∧ a ≤ d ∧ d < b := by
    intro d hd
    have hh := mem_Ico.mp hd
    by_cases h2 : d < 2
    · exact ⟨1,2,by decide,by omega,h2⟩
    by_cases h3 : d < 3
    · exact ⟨2,3,by decide,by omega,h3⟩
    by_cases h4 : d < 4
    · exact ⟨3,4,by decide,by omega,h4⟩
    by_cases h16 : d < 16
    · exact ⟨4,16,by decide,by omega,h16⟩
    by_cases h64 : d < 64
    · exact ⟨16,64,by decide,by omega,h64⟩
    by_cases h256 : d < 256
    · exact ⟨64,256,by decide,by omega,h256⟩
    by_cases h1024 : d < 1024
    · exact ⟨256,1024,by decide,by omega,h1024⟩
    by_cases h4096 : d < 4096
    · exact ⟨1024,4096,by decide,by omega,h4096⟩
    exact ⟨4096,8990,by decide,by omega,by omega⟩
  obtain ⟨a,b,hp,ha,hb⟩ := hc _ hm
  exact ⟨a,b,hp,by omega,by omega⟩

noncomputable def cp (i j : ℕ) : ℝ := (charge i j:ℝ)/T

theorem near_pair {i j k : ℕ} (hj : j < 8990) (h : i < j)
    (hk : k = 0 ∨ k = 1 ∨ k = 63) :
    0.000007 ≤ ‖z i - η^k*z j‖ ∧ pairWeight (z i) (η^k*z j) ≤ cp i j := by
  obtain ⟨a,b,hp,ha,hb⟩ := covers hj h
  obtain ⟨hg,hd⟩ := bin_gap hj hk hp ha hb
  have hs : 0.000007 ≤ ‖z i - η^k*z j‖ := by
    have h' : (700:ℝ) ≤ gap i a := by exact_mod_cast hg
    rw [show (G:ℝ)=10^8 by norm_num [G]] at hd
    linarith
  have hc : fr i * (G / gap i a + 1) ≤ charge i j := by
    apply Nat.mul_le_mul_left
    have hx := single_le_sum (f:=fun p : ℕ × ℕ => term i j p.1 p.2) (s:=steps.toFinset)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hp)
    simpa only [term,ha,hb,and_self,↓reduceIte] using hx
  refine ⟨hs,?_⟩
  have ht : (0:ℝ) < T := by norm_num [T]
  have hG : 0 < (G:ℝ) := by norm_num [G]
  have hq := ceil_price G (gap i a) (by omega)
  have hm : (1:ℝ) ≤ ‖z i - η^k*z j‖ * (↑(G / gap i a + 1 : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hG
    rw [mul_one,←mul_assoc]
    exact hq.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  unfold pairWeight cp
  rw [div_le_div_iff₀ (by linarith) ht]
  have hu := mul_le_mul_of_nonneg_right ((min_le_left _ (radialWeight ‖η^k*z j‖)).trans
    (fr_upper (h.trans hj))) ht.le
  rw [div_mul_cancel₀ _ ht.ne'] at hu
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hc'
  linarith only [hu,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (fr i)),
    mul_le_mul_of_nonneg_right hc' (norm_nonneg (z i-η^k*z j))]

end AkitaOriginal.Stock.Incidence.Cert
