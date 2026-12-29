import EarlyStock
import Uniform
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

def mass (A : Coins → Prop) : ℝ := mean fun ω => if A ω then 1 else 0

variable {f : Coefficients} {r : Query} {A B : Coins → Prop}

theorem mass_split (A B : Coins → Prop) :
    mass B ≤ mass (fun ω => ¬ A ω) + mass (fun ω => A ω ∧ B ω) := by
  unfold mass
  rw [← mean_add]
  exact mean_mono fun ω => by by_cases h : A ω <;> by_cases k : B ω <;> simp [h, k]

def admitted (f : Coefficients) (r : Query) (h : Fin 7) (ω : Coins) : Prop :=
  1 / 40 ≤ score f r h ω

def beforeFourth (f : Coefficients) (r : Query) (A : Coins → Prop) (ω : Coins) : Prop :=
  A ω ∧ admitted f r 3 ω

def afterFourth (f : Coefficients) (r : Query) (A : Coins → Prop) (ω : Coins) : Prop :=
  beforeFourth f r A ω ∧ admitted f r 4 ω

def retryCost (f : Coefficients) (r : Query) (h : Fin 7) (A : Coins → Prop) : ℝ :=
  mean fun ω => if A ω then (1 - score f r h ω) ^ 4096 else 0

theorem split_exhaustion (h : Fin 7) :
    exhaustion f r h ≤ mass (fun ω => ¬ A ω) + retryCost f r h A := by
  unfold exhaustion mass retryCost
  rw [← mean_add]
  refine mean_mono fun ω => ?_
  by_cases ha : A ω
  · simp [ha]
  · obtain ⟨hl, hu⟩ := score_bounds f r h ω
    simpa only [ha, not_false_eq_true, ↓reduceIte, add_zero] using
      (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl) (n := 4096))

theorem complement_step (h : Fin 7) :
    mass (fun ω => ¬ (A ω ∧ admitted f r h ω)) ≤ mass (fun ω => ¬ A ω) +
      mass (fun ω => A ω ∧ score f r h ω < 1 / 40) := by
  unfold mass
  rw [← mean_add]
  refine mean_mono fun ω => ?_
  by_cases ha : A ω <;> simp [ha, admitted]

theorem step_exceptional (h : Fin 7) :
    exceptional f r h ≤ mass (fun ω => ¬ A ω) +
      mass (fun ω => A ω ∧ score f r h ω < 1 / 40) :=
  mass_split A (fun ω => score f r h ω < 1 / 40)

private theorem exp_bits (n k : ℕ) (h : (2 : ℝ) ^ k ≤ 2.718 ^ n) :
    Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ k := by
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  have x : 2.718 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  simpa only [← Real.exp_nat_mul, mul_one] using h.trans (pow_le_pow_left₀ (by positivity) x n)

/-- These bounds are joint masses under the original shared tape and first passing rule.
The L5 bound integrates the actual retry cost directly. -/
structure StageEstimates (f : Coefficients) (r : Query) (A : Coins → Prop) : Prop where
  third : exceptional f r 3 ≤ 1 / 2 ^ 136
  setup : mass (fun ω => ¬ A ω) ≤ 1 / 2 ^ 133
  fourth : mass (fun ω => beforeFourth f r A ω ∧ score f r 4 ω < 1 / 40) ≤ Real.exp (-92)
  fifth : retryCost f r 5 (afterFourth f r A) ≤ Real.exp (-96) + Real.exp (-94)
  terminal : mass (fun ω => afterFourth f r A ω ∧ score f r 6 ω < 1 / 40) ≤ Real.exp (-93)

private theorem exp92 : Real.exp (-92) ≤ 1 / 2 ^ 132 := by
  simpa using exp_bits 92 132 (by norm_num)

private theorem exp93 : Real.exp (-93) ≤ 1 / 2 ^ 134 := by
  simpa using exp_bits 93 134 (by norm_num)

private theorem exp94 : Real.exp (-94) ≤ 1 / 2 ^ 135 := by
  simpa using exp_bits 94 135 (by norm_num)

private theorem exp96 : Real.exp (-96) ≤ 1 / 2 ^ 138 := by
  simpa using exp_bits 96 138 (by norm_num)

theorem StageEstimates.bound (e : StageEstimates f r A) (h : Fin 7) :
    exhaustion f r h ≤ 1 / 2 ^ 131 := by
  have h3 : mass (fun ω => ¬ beforeFourth f r A ω) ≤ 1 / 2 ^ 133 + 1 / 2 ^ 136 := by
    apply le_trans (complement_step (f := f) (r := r) (A := A) 3)
    refine add_le_add e.setup (le_trans ?_ e.third)
    unfold exceptional mass
    refine mean_mono fun ω => ?_
    by_cases ha : A ω <;> simp [ha]
    split <;> simp
  have h4 : mass (fun ω => ¬ afterFourth f r A ω) ≤
      1 / 2 ^ 133 + 1 / 2 ^ 136 + 1 / 2 ^ 132 :=
    (complement_step 4).trans (add_le_add h3 (e.fourth.trans exp92))
  by_cases he : h.val ≤ 3
  · exact (price_exceptional f r h).trans ((add_le_add (through_third e.third h he) le_rfl).trans (by norm_num))
  have hlate : h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases hlate with rfl | rfl | rfl
  · have b := (step_exceptional 4).trans (add_le_add h3 (e.fourth.trans exp92))
    exact (price_exceptional f r 4).trans ((add_le_add b le_rfl).trans (by norm_num))
  · exact (split_exhaustion 5).trans ((add_le_add h4
      (e.fifth.trans (add_le_add exp96 exp94))).trans (by norm_num))
  · have b := (step_exceptional 6).trans (add_le_add h4 (e.terminal.trans exp93))
    exact (price_exceptional f r 6).trans ((add_le_add b le_rfl).trans (by norm_num))

theorem challenge_of_estimates
    (complete : ∀ f r, ∃ A, StageEstimates f r A) : Challenge := by
  refine ⟨fun _ => 1 / 2 ^ 131, fun f r h => ?_, ?_⟩
  · obtain ⟨_, e⟩ := complete f r
    exact e.bound h
  · rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end AkitaOriginal.Stock
