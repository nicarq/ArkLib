import Moments

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

theorem retry_price : ((39 : ℝ) / 40) ^ 4096 ≤ 1 / 2 ^ 149 := by
  have h : ((39 : ℝ) / 40) ^ 128 ≤ 3914 / 100000 := by norm_num
  rw [show 4096 = 128 * 32 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 32).trans (by norm_num)

def exceptional (f : Coefficients) (r : Query) (h : Fin 7) : ℝ :=
  mean (fun ω => if score f r h ω < 1 / 40 then 1 else 0)

theorem price_exceptional (f : Coefficients) (r : Query) (h : Fin 7) :
    exhaustion f r h ≤ exceptional f r h + 1 / 2 ^ 149 := by
  rw [exhaustion, exceptional, ← mean_const (α := Coins) (1 / 2 ^ 149), ← mean_add]
  apply mean_mono
  intro ω
  obtain ⟨hl, hu⟩ := score_bounds f r h ω
  split
  · exact (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [zero_add]
    apply le_trans _ retry_price
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) _

theorem exceptional_tail (f : Coefficients) (r : Query) (h : Fin 7)
    (Y : Coins → ℝ) {n : ℕ} (he : Even n) {t : ℝ} (ht : 0 < t) {u : ℝ}
    (hu : |moment Y n| ≤ u)
    (link : ∀ ω, score f r h ω < 1 / 40 → t ≤ Y ω) :
    exceptional f r h ≤ u / t ^ n := by
  apply le_trans _ (even_tail Y he ht hu)
  apply mean_mono
  intro ω
  by_cases hs : score f r h ω < 1 / 40
  · simp only [hs, link ω hs, ↓reduceIte, le_refl]
  · simp only [hs, ↓reduceIte]
    split <;> simp

theorem sufficient (b : Fin 7 → ℝ)
    (bound : ∀ f r h, exceptional f r h ≤ b h)
    (budget : ∑ h, b h ≤ 1 / 2 ^ 128 - 7 / 2 ^ 149) : Challenge := by
  refine ⟨fun h => b h + 1 / 2 ^ 149, fun f r h =>
    (price_exceptional f r h).trans (add_le_add (bound f r h) le_rfl), ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num at budget ⊢
  linarith only [budget]

end AkitaOriginal.Stock
