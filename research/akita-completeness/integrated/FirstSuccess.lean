import Retry
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Positivity

open Finset
open scoped ENNReal

namespace AkitaInputs

variable {α : Type} (proposal : PMF (Option α))

noncomputable def firstSuccess : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | n+1 => proposal.bind (fun o => match o with
    | none => firstSuccess n
    | some a => PMF.pure (some a))

theorem exhaustedMass (n : ℕ) :
    (firstSuccess proposal n none).toReal = (proposal none).toReal ^ n := by
  classical
  induction n with
  | zero => simp [firstSuccess]
  | succ k ih =>
    rw [firstSuccess, PMF.bind_apply]
    rw [tsum_eq_single none]
    · rw [ENNReal.toReal_mul, pow_succ', ← ih]
    · intro b hb
      cases b <;> simp_all

theorem acceptedStep (k : ℕ) (x : α) :
    (firstSuccess proposal (k+1) (some x)).toReal =
      (proposal (some x)).toReal +
      (proposal none).toReal * (firstSuccess proposal k (some x)).toReal := by
  classical
  rw [firstSuccess, PMF.bind_apply, tsum_eq_sum (s := insert (some x) {none})]
  · simp [ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top]
  · rintro (_|y) h
    · simp at h
    · simp at h
      simp [Ne.symm h]

theorem acceptedMass (n : ℕ) (x : α) :
    (firstSuccess proposal n (some x)).toReal =
      AkitaAligned.firstMass (proposal (some x)).toReal (proposal none).toReal n := by
  induction n with
  | zero => simp [firstSuccess, AkitaAligned.firstMass]
  | succ k ih => rw [acceptedStep, ih, AkitaAligned.firstMass]

noncomputable def acceptedScore (score : α → ℝ) (outcomes : Finset α) : ℝ :=
  ∑ x ∈ outcomes, score x * (proposal (some x)).toReal

theorem scoreTransfer (n : ℕ) {r : ℝ} (hr : (proposal none).toReal ≤ r)
    (ht : r < 1) (score : α → ℝ) (positive : ∀ x, 0 ≤ score x) (outcomes : Finset α) :
    acceptedScore (firstSuccess proposal n) score outcomes ≤
      acceptedScore proposal score outcomes / (1-r) := by
  unfold acceptedScore
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc, ← div_eq_mul_inv, acceptedMass]
  apply mul_le_mul_of_nonneg_left _ (positive x)
  exact (AkitaAligned.firstMass_le _ _ n ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (hr.trans_lt ht)).trans (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
      (sub_pos.mpr ht) (sub_le_sub_left hr 1))

theorem tries4096 (hr : (proposal none).toReal ≤ 19/1000) :
    (firstSuccess proposal 4096 none).toReal ≤ (1/2:ℝ)^512 := by
  rw [exhaustedMass]
  have h : (proposal none).toReal ≤ 1/2 := by linarith
  apply (pow_le_pow_left₀ ENNReal.toReal_nonneg h 4096).trans
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)

#print axioms exhaustedMass
#print axioms acceptedMass
#print axioms scoreTransfer
#print axioms tries4096

end AkitaInputs
