namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb L4

/-- The logical energy of a cell, `Σ_k w_k c_k²`. -/
def cellE (c : Fin 128 → ℤ) : ℤ := ∑ k : Fin 128, wLog k.val * c k ^ 2

theorem energy_eq (n : ℕ) (cl : ℕ → Fin 128 → ℤ) :
    energy n cl = ((∑ m ∈ range n, cellE (cl m) : ℤ) : ℝ) := by
  unfold energy cellE
  simp only [pack_sq]

theorem wLog_nonneg (j : ℕ) : 0 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem sum_wLog : ∑ k : Fin 128, wLog k.val = 224 := by decide +kernel

theorem sum_wLog_sq : ∑ k : Fin 128, wLog k.val ^ 2 = 416 := by decide +kernel

theorem cellE_le (c : Fin 128 → ℤ) (h : ∀ k, c k ^ 2 ≤ 1) : cellE c ≤ 224 := by
  rw [← sum_wLog]
  refine sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (h k) (wLog_nonneg k.val)
  linarith

/-! ### The binary cells: every digit of the 32-digit negative-binary form is `−1` or `0` -/

theorem lowDigit2_sq (y : ℤ) : lowDigit 2 y ^ 2 ≤ 1 := by
  have h : lowDigit 2 y = (y + 1) % 2 - 1 := rfl
  rcases Int.emod_two_eq_zero_or_one (y + 1) with h1 | h1 <;> rw [h, h1] <;> norm_num

theorem top2_bounds {N y : ℤ} (hlo : -(2 * N - 1) ≤ y) (hhi : y ≤ 0) :
    -(N - 1) ≤ top 2 y ∧ top 2 y ≤ 0 := by
  have h : top 2 y = (y + 1) / 2 := top_eq (by norm_num) y
  rw [h]
  constructor <;> omega

theorem top2_iter (k : ℕ) : ∀ {N y : ℤ}, -(2 ^ k * N - 1) ≤ y → y ≤ 0 →
    -(N - 1) ≤ (top 2)^[k] y ∧ (top 2)^[k] y ≤ 0 := by
  induction k with
  | zero =>
    intro N y h1 h2
    simp only [pow_zero, one_mul] at h1
    exact ⟨h1, h2⟩
  | succ k ih =>
    intro N y h1 h2
    rw [Function.iterate_succ_apply]
    have h := top2_bounds (N := 2 ^ k * N) (y := y) (by rw [pow_succ] at h1; linarith) h2
    exact ih h.1 h.2

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ 31 * 2 - 1) ≤ fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq2 : ((q / 2 : ℕ) : ℤ) = 2147483598 := rfl
  have hs : ∑ i ∈ range 32, (half 2 - 1) * ((2 : ℕ) : ℤ) ^ i = 0 := by
    have h0 : half 2 - 1 = 0 := rfl
    simp [h0]
  unfold fieldRep
  rw [hs, hq2]
  split_ifs with h
  · have := min_le_left (0 : ℤ) 2147483598
    constructor <;> omega
  · constructor <;> omega

theorem bin_digit_sq (v : Zq) (i : ℕ) : digit 2 32 (fieldRep 2 32 v) i ^ 2 ≤ 1 := by
  unfold digit
  split_ifs
  · exact lowDigit2_sq _
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 (N := 2) h.1 h.2
    show ((top 2)^[31] (fieldRep 2 32 v)) ^ 2 ≤ 1
    nlinarith [h2.1, h2.2]

/-! ### The cells of `S_4` (layout L8) -/

section Cells4

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))

theorem cells4_resp (p : Fin 512) (d : ℕ) (hd : d < 2) (k : Fin 128) :
    cells lay4 bl S (p.val * 2 + d) k = digit 32 2 (S.y p k) d := by
  have hp := p.isLt
  have h0 : p.val * 2 + d < 512 * 2 := by omega
  have h1 : (p.val * 2 + d) / 2 = p.val := by omega
  have h2 : (p.val * 2 + d) % 2 = d := by omega
  simp only [cells, lay4, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_field (f : Fin (12 + 96)) (d : ℕ) (hd : d < 7) (k : Fin 128) :
    cells lay4 bl S (512 * 2 + (f.val * 7 + d)) k
      = digit 32 7 (fieldRep 32 7 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 512 * 2 + (f.val * 7 + d) < 512 * 2 := by omega
  have h0' : 512 * 2 + (f.val * 7 + d) - 512 * 2 < (12 + 96) * 7 := by omega
  have h1 : (512 * 2 + (f.val * 7 + d) - 512 * 2) / 7 = f.val := by omega
  have h2 : (512 * 2 + (f.val * 7 + d) - 512 * 2) % 7 = d := by omega
  simp only [cells, lay4, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_bin_sq (n : ℕ) (hn : 1780 ≤ n) (k : Fin 128) : cells lay4 bl S n k ^ 2 ≤ 1 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact bin_digit_sq _ _
  · norm_num

theorem cells4_zero (n : ℕ) (hn : 1972 ≤ n) (k : Fin 128) : cells lay4 bl S n k = 0 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact absurd c (by simp only [lay4]; omega)
  · rfl

theorem sum_range_mul' (f : ℕ → ℤ) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n * k), f m = ∑ p ∈ range n, ∑ d ∈ range k, f (p * k + d)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_range_mul' f k n]

/-- Step 1: `E(S_4) = U + H + Φ_4 + Bin_4` with `Bin_4 ≤ 192 · 224 = 43,008`, in integers. -/
theorem energy4_le :
    ∑ m ∈ range 2048, cellE (cells lay4 bl S m)
      ≤ ∑ p : Fin 512, (cellE (fun k => lowDigit 32 (S.y p k)) + cellE (fun k => top 32 (S.y p k)))
        + ∑ f : Fin (12 + 96), ∑ d ∈ range 7,
            cellE (fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d)
        + 43008 := by
  rw [show (2048 : ℕ) = 512 * 2 + 108 * 7 + 192 + 76 from rfl, sum_range_add, sum_range_add,
    sum_range_add]
  have e1 : ∑ m ∈ range (512 * 2), cellE (cells lay4 bl S m)
      = ∑ p : Fin 512,
          (cellE (fun k => lowDigit 32 (S.y p k)) + cellE (fun k => top 32 (S.y p k))) := by
    rw [sum_range_mul',
      Finset.sum_range (fun p => ∑ d ∈ range 2, cellE (cells lay4 bl S (p * 2 + d)))]
    refine sum_congr rfl fun p _ => ?_
    have h0 : cells lay4 bl S (p.val * 2 + 0) = fun k => lowDigit 32 (S.y p k) :=
      funext fun k => by
        rw [cells4_resp bl S p 0 (by norm_num) k]
        simp [digit]
    have h1 : cells lay4 bl S (p.val * 2 + 1) = fun k => top 32 (S.y p k) :=
      funext fun k => by
        rw [cells4_resp bl S p 1 (by norm_num) k]
        simp [digit]
    rw [sum_range_succ, sum_range_one, h0, h1]
  have e2 : ∑ x ∈ range (108 * 7), cellE (cells lay4 bl S (512 * 2 + x))
      = ∑ f : Fin (12 + 96), ∑ d ∈ range 7,
          cellE (fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d) := by
    rw [sum_range_mul' (fun x => cellE (cells lay4 bl S (512 * 2 + x))) 7 108,
      Finset.sum_range (fun p => ∑ d ∈ range 7, cellE (cells lay4 bl S (512 * 2 + (p * 7 + d))))]
    refine sum_congr rfl fun f _ => sum_congr rfl fun d hd => ?_
    rw [show cells lay4 bl S (512 * 2 + (f.val * 7 + d))
      = fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d from
      funext fun k => cells4_field bl S f d (mem_range.1 hd) k]
  have e3 : ∑ x ∈ range 192, cellE (cells lay4 bl S (512 * 2 + 108 * 7 + x)) ≤ 43008 := by
    refine (sum_le_sum fun x _ => cellE_le _ fun k =>
      cells4_bin_sq bl S _ (by omega) k).trans ?_
    simp
  have e4 : ∑ x ∈ range 76, cellE (cells lay4 bl S (512 * 2 + 108 * 7 + 192 + x)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    unfold cellE
    refine sum_eq_zero fun k _ => ?_
    rw [cells4_zero bl S _ (by omega) k]
    ring
  rw [e1, e2, e4]
  linarith

end Cells4

end C1

end AkitaOffset

