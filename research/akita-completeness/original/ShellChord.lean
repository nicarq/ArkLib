import ShellPrice
open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert

def far (k : ℕ) := 2 ≤ k ∧ k ≤ 62
instance (k : ℕ) : Decidable (far k) := by unfold far;infer_instance

def chord (k : ℕ) := Nat.sqrt ((Nat.dist (raw k) (2*S))^2+(Nat.dist (raw (k+48)) S)^2) - 2
def adj (k : ℕ) := 1000 * chord k - 102 * S
def angular (k : ℕ) := if far k then T * 1000 * S / adj k + 1 else 0

private theorem chord_test : (∀ k : Fin 64, k.val ≠ 0 → 90 * S ≤ 1000 * chord k.val ∧
    (far k.val → 90 * S ≤ adj k.val)) ∧ sumTo 64 angular ≤ 64 * 139000 := by
  decide +kernel

theorem angular_total : (∑ k : Fin 64, (angular k.val:ℝ)/T) ≤ 64*1.39 := by
  have h := chord_test.2
  rw [sumTo_eq,← Fin.sum_univ_eq_sum_range] at h
  rw [← sum_div, ← Nat.cast_sum,div_le_iff₀ (by norm_num [T])]
  rw [show (64:ℝ)*1.39*T = (8896000:ℝ) by norm_num [T]]
  exact_mod_cast h

theorem chord_le (k : ℕ) : (chord k:ℝ) ≤ S * ‖1-η^k‖ := by
  have hr := raw_error k
  have hi := raw_im k
  have hs := norm_approx (x:=(raw k:ℝ)-2*S) (y:=(raw (k+48):ℝ)-S)
    (w:=(S:ℂ)*(η^k-1)) (e:=1) (D:=2)
    (by simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.sub_re,Complex.one_re]
        convert hr using 2;ring)
    (by simpa [Complex.mul_im] using hi) (by norm_num) (by norm_num)
  rw [norm_mul,Complex.norm_natCast,norm_sub_rev] at hs
  unfold chord
  generalize he : (Nat.dist (raw k) (2*S))^2+(Nat.dist (raw (k+48)) S)^2 = m
  have hm : (m.sqrt:ℝ) ≤ Real.sqrt (m:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le m
  rw [← he] at hm
  simp only [Nat.cast_add,Nat.cast_pow,natDist,Nat.cast_mul,Nat.cast_ofNat,sq_abs] at hm
  rw [he] at hm
  rcases le_total 2 m.sqrt with h | h
  · rw [Nat.cast_sub h,Nat.cast_ofNat]
    linarith [(abs_le.mp hs).2]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    positivity

theorem chord_pos {k : ℕ} (hk : k < 64) (hn : k ≠ 0) : 0.09 ≤ ‖1-η^k‖ := by
  have h : (90:ℝ)*S ≤ 1000 * (chord k:ℝ) := by exact_mod_cast (chord_test.1 ⟨k,hk⟩ hn).1
  apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ) by norm_num [S])
  linarith [chord_le k]

theorem far_bound {k : ℕ} (hk : far k) :
    0.09 ≤ ‖1-η^k‖ - 0.102 ∧ 1 / (‖1-η^k‖ - 0.102) ≤ (angular k:ℝ)/T := by
  have h := (chord_test.1 ⟨k,by unfold far at hk;omega⟩ (by change k ≠ 0;unfold far at hk;omega)).2 hk
  change 90*S ≤ adj k at h
  have hs : (0:ℝ) < S := by norm_num [S]
  have ht : (0:ℝ) < T := by norm_num [T]
  have ha : (90:ℝ)*S ≤ adj k := by exact_mod_cast h
  have h' : (adj k:ℝ) ≤ 1000*S*(‖1-η^k‖-0.102) := by
    unfold adj at h ⊢
    have hpos : 0 < 90*S := by decide
    rw [Nat.cast_sub (by omega : 102*S ≤ 1000*chord k)]
    push_cast
    linarith [chord_le k]
  have hb : 0.09 ≤ ‖1-η^k‖ - 0.102 := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  refine ⟨hb,?_⟩
  have hq := ceil_price (T*1000*S) (adj k) ((by decide : 0 < 90*S).trans_le h)
  rw [show T*1000*S/adj k+1=angular k by simp [angular,hk]] at hq
  push_cast at hq
  rw [div_le_div_iff₀ (by linarith) ht]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hq, mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) (angular k))]

end AkitaOriginal.Stock.Incidence.Cert
