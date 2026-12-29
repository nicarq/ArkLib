import ShellRows

open Finset AkitaFilter

namespace AkitaOriginal.Stock.Incidence
noncomputable section

private theorem numeric : checkRow0 tableA 720 3 = true ∧
    checkB tableB 32 720 32 3 = true ∧ checkTable tableA tableB 720 32 3 = true ∧
    (∀ w : Fin 33, ∀ k : Fin 4,
      (2 * k.val).factorial * ((tableA.getD w.val []).getD k.val 0) ≤
        ((Nat.choose 32 w.val * 2 ^ w.val) * (k.val.factorial * w.val ^ k.val)) *
        720 * (2 * k.val).choose k.val) := by
  decide +kernel

theorem moments32 (w k : ℕ) (hw : w ≤ 32) (hk : k ≤ 3) :
    momentSum 32 w k ≤ (#(shell 32 w) : ℝ) * (k.factorial * (w : ℝ) ^ k) := by
  obtain ⟨hz,hb,ht,hm⟩ := numeric
  have h := table_spec tableA tableB 720 32 3 (by decide) (by decide : 3 < 32)
    hz hb ht w hw k hk
  have hp := sum_shell_proj_pow w (by omega : k < 32)
  rw [sum_shell_pow] at hp
  have hu : ((2*k).factorial : ℝ) * (((tableA.getD w []).getD k 0 : ℕ) : ℝ) ≤
      ((#(shell 32 w) : ℝ) * (k.factorial * (w : ℝ) ^ k)) * 720 * ((2*k).choose k : ℝ) := by
    rw [card_shell]
    exact_mod_cast hm ⟨w, by omega⟩ ⟨k, by omega⟩
  have hc : (0 : ℝ) < (2*k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast at h
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 720) hc)
  linear_combination -720 * hp - ((2*k).factorial : ℝ) * h + hu

def value (a : Fin 32 → ℤ) := eval a (oddRoot 32 0)

private theorem power_pair (x : ℂ) (k : ℕ) :
    x ^ k * (starRingEnd ℂ) x ^ k = (((‖x‖ ^ 2) ^ k : ℝ) : ℂ) := by
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private theorem pair_sum (w i j : ℕ) (hi : i < 64) (hj : j < 64) (r : ℂ) (hr : ‖r‖ = 1) :
    ∑ a ∈ shell 32 w, (r * value a) ^ i * (starRingEnd ℂ) (r * value a) ^ j =
      if j = i then (momentSum 32 w i : ℂ) else 0 := by
  by_cases h : j = i
  · subst j
    simp only [power_pair, norm_mul, hr, one_mul, ↓reduceIte, momentSum, value, Complex.ofReal_sum]
  · rw [ite_eq_right h]
    simp_rw [map_mul, mul_pow, mul_mul_mul_comm (r ^ i) _ ((starRingEnd ℂ) r ^ j)]
    rw [← mul_sum, show ∑ a ∈ shell 32 w, value a ^ i * (starRingEnd ℂ) (value a) ^ j = 0 from
      sum_shell_eval_pow_conj w hi hj (Ne.symm h), mul_zero]

theorem shifted_moment (w k : ℕ) (hk : k ≤ 3) (r z : ℂ) (hr : ‖r‖ = 1) :
    ∑ a ∈ shell 32 w, (‖r * value a + z‖ ^ 2) ^ k =
    ∑ i ∈ range (k+1), momentSum 32 w i * (k.choose i : ℝ) ^ 2 * (‖z‖ ^ 2) ^ (k-i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [← power_pair, map_add, add_pow, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have hterm (j : ℕ) (hj : j ∈ range (k+1)) :
      ∑ a ∈ shell 32 w,
        ((r * value a) ^ i * z ^ (k-i) * (k.choose i : ℂ)) *
        ((starRingEnd ℂ) (r * value a) ^ j * (starRingEnd ℂ) z ^ (k-j) * (k.choose j : ℂ)) =
      (if j = i then (momentSum 32 w i : ℂ) else 0) *
        (z ^ (k-i) * (starRingEnd ℂ) z ^ (k-j) * (k.choose i : ℂ) * (k.choose j : ℂ)) := by
    rw [← pair_sum w i j (by have := mem_range.mp hi; omega) (by have := mem_range.mp hj; omega)
      r hr, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hterm]
  simp only [ite_mul, zero_mul, sum_ite_eq', hi, ↓reduceIte, power_pair]
  push_cast
  ring

def MomentBound {ι : Type} (S : Finset ι) (Z : ι → ℂ) (n : ℕ) : Prop :=
  ∀ k ≤ 3, ∑ a ∈ S, (‖Z a‖ ^ 2) ^ k ≤ S.card * (k.factorial * (n : ℝ) ^ k)

private theorem binomial_identity (w n k : ℕ) (hk : k ≤ 3) :
    ∑ i ∈ range (k+1), (i.factorial * (w : ℝ) ^ i) * (k.choose i : ℝ) ^ 2 *
        ((k-i).factorial * (n : ℝ) ^ (k-i)) = k.factorial * ((w : ℝ) + n) ^ k := by
  interval_cases k <;> norm_num [sum_range_succ, Nat.factorial, Nat.choose] <;> ring

theorem moment_add {ι : Type} {S : Finset ι} {Z : ι → ℂ} {n : ℕ}
    (hz : MomentBound S Z n) (w : ℕ) (hw : w ≤ 32) (r : ℂ) (hr : ‖r‖ = 1) :
    MomentBound (S ×ˢ shell 32 w) (fun p => r * value p.2 + Z p.1) (w+n) := by
  intro k hk
  rw [sum_product]
  simp_rw [shifted_moment w k hk r _ hr]
  rw [sum_comm, card_product, Nat.cast_mul, Nat.cast_add, ← binomial_identity w n k hk, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [← mul_sum]
  have hm := moments32 w i hw (by omega)
  have hn := hz (k-i) (by omega)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hn
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

theorem moment_empty : MomentBound ({()} : Finset Unit) (fun _ => 0) 0 := by
  intro k hk
  interval_cases k <;> norm_num

end
end AkitaOriginal.Stock.Incidence
