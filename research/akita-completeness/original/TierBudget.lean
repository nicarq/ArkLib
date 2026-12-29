import StockBudget

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

variable {f : Coefficients} {r : Query} {A : Coins → Prop}

def lowerFourth (f : Coefficients) (r : Query) (A : Coins → Prop) (ω : Coins) : Prop :=
  beforeFourth f r A ω ∧ 1 / 200 ≤ score f r 4 ω

private theorem lower_price : ((199 : ℝ) / 200) ^ 4096 ≤ 1 / 2 ^ 29 := by
  have h : ((199 : ℝ) / 200) ^ 128 ≤ 527 / 1000 := by norm_num
  rw [show 4096 = 128 * 32 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 32).trans (by norm_num)

private theorem tier_step {x : ℝ} {B D : Prop} (hx : x ≤ 1) (hb : B → 1 / 200 ≤ x)
    (hd : D ↔ B ∧ x < 1 / 40) :
    (if B then (1 - x) ^ 4096 else 0) ≤
      1 / 2 ^ 29 * (if D then 1 else 0) + 1 / 2 ^ 149 := by
  simp only [hd]
  have hn := sub_nonneg.mpr hx
  by_cases h : B
  · by_cases u : x < 1 / 40
    · simp only [h, u, and_self, ↓reduceIte, mul_one]
      have h' : 1 - x ≤ 199 / 200 := by linarith only [hb h]
      exact le_trans ((pow_le_pow_left₀ hn h' _).trans lower_price)
        (le_add_of_nonneg_right (by positivity))
    · simp only [h, u, and_false, ↓reduceIte, mul_zero, zero_add]
      exact (pow_le_pow_left₀ hn (by linarith only [u]) _).trans retry_price
  · simp only [h, false_and, ↓reduceIte, mul_zero, zero_add]
    positivity

theorem retry_fourth :
    retryCost f r 4 (lowerFourth f r A) ≤
      1 / 2 ^ 29 * mass (fun ω => lowerFourth f r A ω ∧ score f r 4 ω < 1 / 40) +
        1 / 2 ^ 149 := by
  unfold retryCost mass
  rw [← mean_scale, ← mean_const (α := Coins) (1 / 2 ^ 149), ← mean_add]
  refine mean_mono fun ω => ?_
  exact tier_step (B := lowerFourth f r A ω) (x := score f r 4 ω)
    (D := lowerFourth f r A ω ∧ score f r 4 ω < 1 / 40)
    (score_bounds f r 4 ω).2 (fun h => h.2) Iff.rfl

/-- Joint bounds for the unchanged first-success process in Challenge.lean.
The later estimates use the weaker L4 floor throughout their comparisons. -/
structure TierEstimates (f : Coefficients) (r : Query) (A : Coins → Prop) : Prop where
  third : exceptional f r 3 ≤ 1 / 2 ^ 136
  setup : mass (fun ω => ¬ A ω) ≤ 1 / 2 ^ 133
  rare : mass (fun ω => beforeFourth f r A ω ∧ score f r 4 ω < 1 / 200) ≤ 1 / 2 ^ 130
  moderate : mass (fun ω => lowerFourth f r A ω ∧ score f r 4 ω < 1 / 40) ≤ 1 / 2 ^ 108
  fifth : retryCost f r 5 (lowerFourth f r A) ≤ 1 / 2 ^ 133
  terminal : mass (fun ω => lowerFourth f r A ω ∧ score f r 6 ω < 1 / 40) ≤ 5 / 2 ^ 134

/-- Charge the full fourth-fold retry probability above the 1/200 admission floor. -/
structure RetryEstimates (f : Coefficients) (r : Query) (A : Coins → Prop) : Prop where
  third : exceptional f r 3 ≤ 1 / 2 ^ 136
  setup : mass (fun ω => ¬ A ω) ≤ 1 / 2 ^ 133
  rare : mass (fun ω => beforeFourth f r A ω ∧ score f r 4 ω < 1 / 200) ≤ 1 / 2 ^ 130
  fourth : retryCost f r 4 (lowerFourth f r A) ≤ 1 / 2 ^ 137 + 1 / 2 ^ 149
  fifth : retryCost f r 5 (lowerFourth f r A) ≤ 1 / 2 ^ 133
  terminal : mass (fun ω => lowerFourth f r A ω ∧ score f r 6 ω < 1 / 40) ≤ 5 / 2 ^ 134

theorem TierEstimates.toRetry (e : TierEstimates f r A) : RetryEstimates f r A := by
  refine ⟨e.third, e.setup, e.rare, ?_, e.fifth, e.terminal⟩
  have m := mul_le_mul_of_nonneg_left e.moderate (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 29)
  exact (retry_fourth (f := f) (r := r) (A := A)).trans
    ((add_le_add m le_rfl).trans (by norm_num))

private theorem lost_lower (e : RetryEstimates f r A) :
    mass (fun ω => ¬ lowerFourth f r A ω) ≤
      1 / 2 ^ 133 + 1 / 2 ^ 136 + 1 / 2 ^ 130 := by
  have h : mass (fun ω => ¬ beforeFourth f r A ω) ≤ 1 / 2 ^ 133 + 1 / 2 ^ 136 := by
    refine (complement_step (f := f) (r := r) (A := A) 3).trans (add_le_add e.setup ?_)
    refine le_trans ?_ e.third
    unfold mass exceptional
    refine mean_mono fun ω => ?_
    by_cases ha : A ω <;> simp [ha]
    split <;> simp
  refine le_trans ?_ (add_le_add h e.rare)
  unfold mass
  rw [← mean_add]
  refine mean_mono fun ω => ?_
  by_cases hb : beforeFourth f r A ω <;> simp [lowerFourth, hb]

def tierAllowance (h : Fin 7) : ℝ :=
  if h.val ≤ 3 then 1 / 2 ^ 136 + 1 / 2 ^ 149
  else 1 / 2 ^ 133 + 1 / 2 ^ 136 + 1 / 2 ^ 130 +
    (if h.val = 4 then 1 / 2 ^ 137 else if h.val = 5 then 1 / 2 ^ 133 else 5 / 2 ^ 134)
      + 1 / 2 ^ 149

theorem RetryEstimates.bound (e : RetryEstimates f r A) (h : Fin 7) :
    exhaustion f r h ≤ tierAllowance h := by
  by_cases he : h.val ≤ 3
  · simp only [tierAllowance, he, ↓reduceIte]
    exact (price_exceptional f r h).trans (add_le_add (through_third e.third h he) le_rfl)
  have hl : h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases hl with rfl | rfl | rfl
  · exact (split_exhaustion 4).trans ((add_le_add (lost_lower e) e.fourth).trans
      (by norm_num [tierAllowance]))
  · exact (split_exhaustion 5).trans ((add_le_add (lost_lower e) e.fifth).trans
      (by norm_num [tierAllowance]))
  · have b := (step_exceptional 6).trans (add_le_add (lost_lower e) e.terminal)
    exact (price_exceptional f r 6).trans ((add_le_add b le_rfl).trans
      (by norm_num [tierAllowance]))

theorem TierEstimates.bound (e : TierEstimates f r A) (h : Fin 7) :
    exhaustion f r h ≤ tierAllowance h :=
  e.toRetry.bound h

theorem challenge_of_tier_estimates
    (complete : ∀ f r, ∃ A, TierEstimates f r A) : Challenge := by
  refine ⟨tierAllowance, fun f r h => ?_, ?_⟩
  · obtain ⟨_, e⟩ := complete f r
    exact e.bound h
  · norm_num [Fin.sum_univ_succ, tierAllowance]

/-- Joint estimates with a single cutoff at 1/40, including at the fourth fold. -/
structure CommonEstimates (f : Coefficients) (r : Query) (A : Coins → Prop) : Prop where
  third : exceptional f r 3 ≤ 1 / 2 ^ 136
  setup : mass (fun ω => ¬ A ω) ≤ 1 / 2 ^ 133
  fourth : mass (fun ω => beforeFourth f r A ω ∧ score f r 4 ω < 1 / 40) ≤ 1 / 2 ^ 130
  fifth : retryCost f r 5 (afterFourth f r A) ≤ 1 / 2 ^ 133
  terminal : mass (fun ω => afterFourth f r A ω ∧ score f r 6 ω < 1 / 40) ≤ 5 / 2 ^ 134

theorem CommonEstimates.bound (e : CommonEstimates f r A) (h : Fin 7) :
    exhaustion f r h ≤ tierAllowance h := by
  by_cases he : h.val ≤ 3
  · simp only [tierAllowance, he, ↓reduceIte]
    exact (price_exceptional f r h).trans (add_le_add (through_third e.third h he) le_rfl)
  have h3 : mass (fun ω => ¬ beforeFourth f r A ω) ≤ 1 / 2 ^ 133 + 1 / 2 ^ 136 := by
    apply le_trans (complement_step (f := f) (r := r) (A := A) 3)
    refine add_le_add e.setup (le_trans ?_ e.third)
    unfold exceptional mass
    refine mean_mono fun ω => ?_
    by_cases ha : A ω <;> simp [ha]
    split <;> simp
  have h4 := (complement_step 4).trans (add_le_add h3 e.fourth)
  have hl : h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases hl with rfl | rfl | rfl
  · have b := (step_exceptional 4).trans (add_le_add h3 e.fourth)
    exact (price_exceptional f r 4).trans ((add_le_add b le_rfl).trans
      (by norm_num [tierAllowance]))
  · exact (split_exhaustion 5).trans ((add_le_add h4 e.fifth).trans
      (by norm_num [tierAllowance]))
  · have b := (step_exceptional 6).trans (add_le_add h4 e.terminal)
    exact (price_exceptional f r 6).trans ((add_le_add b le_rfl).trans
      (by norm_num [tierAllowance]))

theorem challenge_of_common_or_retry
    (complete : ∀ f r, ∃ A, CommonEstimates f r A ∨ RetryEstimates f r A) : Challenge := by
  refine ⟨tierAllowance, fun f r h => ?_, ?_⟩
  · obtain ⟨_, e | e⟩ := complete f r
    · exact e.bound h
    · exact e.bound h
  · norm_num [Fin.sum_univ_succ, tierAllowance]

theorem challenge_of_common_or_tier
    (complete : ∀ f r, ∃ A, CommonEstimates f r A ∨ TierEstimates f r A) : Challenge := by
  apply challenge_of_common_or_retry
  intro f r
  obtain ⟨A, e⟩ := complete f r
  exact ⟨A, e.imp id TierEstimates.toRetry⟩

end AkitaOriginal.Stock
