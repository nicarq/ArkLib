import EarlyRows

open Finset EarlyRows
open scoped Classical

noncomputable section
namespace AkitaOriginal.Stock

private def coord_bound (θ : ℚ) (cut : ℕ) : ℚ :=
  rowQ (coshU (16 * θ)) ^ 30 * (1 / expLo (θ * cut))

private theorem early_tail_certificate :
    131072 * (coord_bound (9 / 500) 1912 + coord_bound (103 / 5000) 2185) ≤ 47198061 / 10 ^ 10 := by
  decide +kernel


open AkitaOffset AkitaOffset.C1

private theorem coord_price (s : S2) (p : Fin 1024) (k : Fin 128)
    (θ : ℚ) (h0 : 0 ≤ θ) (h1 : 16 * θ ≤ 64) (cut : ℕ)
    (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    uPr (Fin 30 → Fin (2 ^ 129)) (fun m => (cut : ℝ) ≤ σ * zm s p k m) ≤
      (coord_bound θ cut : ℝ) := by
  let K := Real.exp (-((θ * cut : ℚ) : ℝ))
  have hk : 0 ≤ K := (Real.exp_pos _).le
  refine (uPr_le_uE (f := fun m => K * Real.exp ((θ * σ) * zm s p k m))
    (fun m => mul_nonneg hk (Real.exp_pos _).le) ?_).trans ?_
  · intro m hm
    unfold K
    rw [← Real.exp_add]
    apply Real.one_le_exp
    push_cast
    have hθ : (0 : ℝ) ≤ θ := by exact_mod_cast h0
    linarith only [mul_le_mul_of_nonneg_left hm hθ]
  rw [uE_const_mul]
  have hx := zm_mgf s p k ((θ : ℝ) * σ)
  have hy : Real.cosh (16 * ((θ : ℝ) * σ)) = Real.cosh (16 * (θ : ℝ)) := by
    rcases hs with rfl | rfl <;> simp
  rw [hy] at hx
  refine (mul_le_mul_of_nonneg_left hx hk).trans ?_
  have hr := rowM_le h0 h1
  have hr0 := rowM_nonneg (Real.one_le_cosh (16 * (θ : ℝ)))
  have he := exp_neg_le (x := θ * cut) (mul_nonneg h0 (Nat.cast_nonneg _))
  rw [mul_comm, coord_bound, Rat.cast_mul, Rat.cast_pow]
  exact mul_le_mul (pow_le_pow_left₀ hr0 hr 30) he hk (pow_nonneg (hr0.trans hr) 30)

def rawSecond (s : S2) (m : Fin 30 → Fin (2 ^ 129)) (p : Fin 1024) :=
  foldZ (fun r => mask31 (m r).val) (cells2 s) p

theorem second_failure (s : S2) :
    uPr (Fin 30 → Fin (2 ^ 129))
      (fun m => ¬ InRange (-2184) 1911 (rawSecond s m)) ≤ 47198061 / 10 ^ 10 := by
  let outside (pk : Fin 1024 × Fin 128) (m : Fin 30 → Fin (2 ^ 129)) :=
    (1912 : ℝ) ≤ 1 * zm s pk.1 pk.2 m ∨ (2185 : ℝ) ≤ (-1) * zm s pk.1 pk.2 m
  have hcov : ∀ m, ¬ InRange (-2184) 1911 (rawSecond s m) → ∃ pk, outside pk m := by
    intro m hm
    simp only [InRange, not_forall] at hm
    obtain ⟨p,k,h⟩ := hm
    refine ⟨(p,k), ?_⟩
    change (1912 : ℝ) ≤ 1 * (rawSecond s m p k : ℝ) ∨
      (2185 : ℝ) ≤ -1 * (rawSecond s m p k : ℝ)
    push Not at h
    by_cases hp : -2184 ≤ rawSecond s m p k
    · left
      rw [one_mul]
      exact_mod_cast (show 1912 ≤ rawSecond s m p k by omega)
    · right
      rw [neg_one_mul]
      exact_mod_cast (show 2185 ≤ -rawSecond s m p k by omega)
  refine (EarlyRows.uPr_mono hcov).trans ((EarlyRows.uPr_exists_le outside).trans ?_)
  have term : ∀ pk, uPr _ (outside pk) ≤
      (coord_bound (9/500) 1912 : ℝ) + (coord_bound (103/5000) 2185 : ℝ) := fun pk =>
    (EarlyRows.uPr_or_le _ _).trans (add_le_add
      (coord_price s pk.1 pk.2 _ (by norm_num) (by norm_num) _ _ (.inl rfl))
      (coord_price s pk.1 pk.2 _ (by norm_num) (by norm_num) _ _ (.inr rfl)))
  refine (sum_le_sum fun pk _ => term pk).trans ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have h := Rat.cast_le (K := ℝ) |>.mpr early_tail_certificate
  push_cast at h ⊢
  norm_num at h ⊢
  exact h

end AkitaOriginal.Stock
