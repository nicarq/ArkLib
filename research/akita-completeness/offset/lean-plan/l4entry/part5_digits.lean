/-! ## Steps 2 and 3 of Lemma 5.4: the two base-32 digits of `y_3 = z_3 + u^(3)`

`u^(3)` is uniform on `[−16, 15]`, coded as `d − 16` with `d : Fin 32` as in `C1.y3`. -/

namespace AkitaOffset

namespace L4

open OffsetDigit Chain Chain.FinProb

/-- The squared low digit of `x + (d − 16)`. -/
def lowSq (x : ℤ) (d : Fin 32) : ℝ := ((lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ^ 2

/-- The squared top digit of `x + (d − 16)`. -/
def topSq (x : ℤ) (d : Fin 32) : ℝ := ((top 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ^ 2

theorem even32 : Even 32 := ⟨16, rfl⟩

theorem half32 : half 32 = 16 := rfl

theorem mem_offsets (d : Fin 32) : (d.val : ℤ) - 16 ∈ offsets 32 := by
  have h := d.isLt
  simp only [offsets, half32, mem_Ico]
  omega

theorem sum_fin32 (F : ℤ → ℝ) : ∑ d : Fin 32, F ((d.val : ℤ) - 16) = ∑ u ∈ offsets 32, F u := by
  refine sum_nbij (fun d => (d.val : ℤ) - 16) (fun d _ => mem_offsets d) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    simp only at h
    exact Fin.ext (by omega)
  · intro u hu
    simp only [offsets, half32, coe_Ico, Set.mem_Ico] at hu
    refine ⟨⟨(u + 16).toNat, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    simp only
    omega

/-- D1: the low digit of `x + u` is uniform on `[−16, 15]` for every `x`. -/
theorem sum_low (g : ℤ → ℝ) (x : ℤ) :
    ∑ d : Fin 32, g (lowDigit 32 (x + ((d.val : ℤ) - 16))) = ∑ d : Fin 32, g ((d.val : ℤ) - 16) := by
  rw [sum_fin32 (fun u => g (lowDigit 32 (x + u))), sum_lowDigit even32 (by norm_num) x g,
    ← sum_fin32 g]

theorem lowSq_mean (x : ℤ) : (uniform (Fin 32)).E (lowSq x) = 171 / 2 := by
  rw [uniform_E]
  have h := sum_low (fun l => (l : ℝ) ^ 2) x
  have e : ∑ d : Fin 32, (((d.val : ℤ) - 16 : ℤ) : ℝ) ^ 2 = 2736 := by
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) - 16) ^ 2) 32]
    norm_num [Finset.sum_range_succ]
  rw [e] at h
  unfold lowSq
  rw [h]
  norm_num

theorem lowSq_sq_mean (x : ℤ) : (uniform (Fin 32)).E (fun d => lowSq x d ^ 2) = 26385 / 2 := by
  rw [uniform_E]
  have h := sum_low (fun l => ((l : ℝ) ^ 2) ^ 2) x
  have e : ∑ d : Fin 32, ((((d.val : ℤ) - 16 : ℤ) : ℝ) ^ 2) ^ 2 = 422160 := by
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun n => (((n : ℝ) - 16) ^ 2) ^ 2) 32]
    norm_num [Finset.sum_range_succ]
  rw [e] at h
  unfold lowSq
  rw [h]
  norm_num

/-- `Var(l²) = 23529/4` for a uniform low digit. -/
theorem lowSq_var (x : ℤ) : (uniform (Fin 32)).Var (lowSq x) = 23529 / 4 := by
  rw [Var_eq, lowSq_mean, lowSq_sq_mean]
  norm_num

theorem lowSq_nonneg (x : ℤ) (d : Fin 32) : 0 ≤ lowSq x d := sq_nonneg _

theorem lowSq_le (x : ℤ) (d : Fin 32) : lowSq x d ≤ 256 := by
  have h := lowDigit_mem even32 (by norm_num) (x + ((d.val : ℤ) - 16))
  simp only [offsets, half32, mem_Ico] at h
  have h1 : (-16 : ℝ) ≤ (lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) := by exact_mod_cast h.1
  have h2 : ((lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ≤ 16 := by exact_mod_cast h.2.le
  unfold lowSq
  nlinarith

/-- D2: `E t² ≤ x²/1024 + 1/4`. -/
theorem topSq_mean_le (x : ℤ) :
    (uniform (Fin 32)).E (topSq x) ≤ (x : ℝ) ^ 2 / 1024 + 1 / 4 := by
  rw [uniform_E]
  have h := sum_fin32 (fun u => ((top 32 (x + u) : ℤ) : ℝ) ^ 2)
  have h2 := sum_top_sq_le even32 (by norm_num) x
  have h3 : (4 * ((32 : ℕ) : ℝ) ^ 2 * ∑ u ∈ offsets 32, ((top 32 (x + u) : ℤ) : ℝ) ^ 2)
      ≤ ((32 : ℕ) : ℝ) * (4 * (x : ℝ) ^ 2 + ((32 : ℕ) : ℝ) ^ 2) := by exact_mod_cast h2
  unfold topSq
  rw [h]
  simp only [Fintype.card_fin]
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h3 ⊢
  linarith

/-- D3: the top digit of `x + u` is `⌊x/32⌋` or `⌊x/32⌋ + 1`. -/
theorem topSq_cases (x : ℤ) (d : Fin 32) :
    topSq x d = ((x / 32 : ℤ) : ℝ) ^ 2 ∨ topSq x d = (((x / 32 : ℤ) : ℝ) + 1) ^ 2 := by
  have h := top_add_offset_cases even32 (by norm_num) (x := x) (m := x / 32) (r := x % 32)
    (by have := Int.mul_ediv_add_emod x 32; push_cast; omega) (Int.emod_nonneg _ (by norm_num))
    (Int.emod_lt_of_pos _ (by norm_num)) (mem_offsets d)
  unfold topSq
  rcases h with h | h
  · left
    rw [h]
  · right
    rw [h]
    push_cast
    ring

/-- Lemma 5.1, consequence of D3: `Var(t² | x) ≤ (|x|/32 + 1/2)²`. -/
theorem topSq_var_le (x : ℤ) :
    (uniform (Fin 32)).Var (topSq x) ≤ (|(x : ℝ)| / 32 + 1 / 2) ^ 2 := by
  set m : ℝ := ((x / 32 : ℤ) : ℝ) with hm
  have hlo : 32 * m ≤ (x : ℝ) := by
    have h : 32 * (x / 32) ≤ x := by
      have := Int.emod_nonneg x (show (32 : ℤ) ≠ 0 by norm_num)
      have := Int.mul_ediv_add_emod x 32
      omega
    rw [hm]
    exact_mod_cast h
  have hhi : (x : ℝ) < 32 * m + 32 := by
    have h : x < 32 * (x / 32) + 32 := by
      have := Int.emod_lt_of_pos x (show (0 : ℤ) < 32 by norm_num)
      have := Int.mul_ediv_add_emod x 32
      omega
    rw [hm]
    exact_mod_cast h
  have habs : |m + 1 / 2| ≤ |(x : ℝ)| / 32 + 1 / 2 := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (x : ℝ)
      linarith
    · have := le_abs_self (x : ℝ)
      linarith
  refine ((uniform (Fin 32)).Var_le_E_sq_sub (topSq x) ((m ^ 2 + (m + 1) ^ 2) / 2)).trans ?_
  refine (E_le_of_le _ fun d => ?_)
  have hc : (topSq x d - (m ^ 2 + (m + 1) ^ 2) / 2) ^ 2 = (m + 1 / 2) ^ 2 := by
    rcases topSq_cases x d with h | h <;> rw [h] <;> ring
  rw [hc]
  exact sq_le_sq' (by linarith [(abs_le.1 habs).1, abs_nonneg (m + 1 / 2), neg_abs_le (m + 1 / 2)])
    ((le_abs_self _).trans habs)

end L4

end AkitaOffset

