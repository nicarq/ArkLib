import OutputLaw

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock.Seven

variable (f : Coefficients) (r : Query)

private def failedThrough (h : Fin 7) (ω : Coins) : Prop :=
  match reached f r ω h.val with
  | none => True
  | some x => first x (ω.2.2 h) = none

def failure (ω : Coins) : Prop := failedThrough f r 6 ω

private def missing (n : ℕ) : ℝ :=
  mean fun ω => if reached f r ω n = none then 1 else 0

private theorem failure_step (h : Fin 7) :
    mean (fun ω => if failedThrough f r h ω then 1 else 0) =
      missing f r h.val + exhaustion f r h := by
  rw [mean_replaceTable h, missing, exhaustion_eq, ← mean_add]
  refine congrArg (@mean Coins _) ?_
  funext ω
  have e (a : Table h) : (replaceTable ω h a).2.2 h = a := Function.update_self _ _ _
  simp only [failedThrough, reached_replaceTable f r ω h _ (le_refl _), e]
  cases reached f r ω h.val <;> simp [mean_const]
  refine congrArg (@mean (Table h) _) ?_
  funext a
  split <;> simp_all only

private theorem missing_step (h : Fin 6) :
    exhaustion f r h.castSucc = missing f r (h.val + 1) - missing f r h.val := by
  have step : missing f r (h.val + 1) =
      mean (fun ω => if failedThrough f r h.castSucc ω then 1 else 0) := by
    unfold missing
    refine congrArg (@mean Coins _) ?_
    funext ω
    refine if_congr ?_ rfl rfl
    simp only [failedThrough, Fin.val_castSucc, reached, dite_eq_left h.isLt]
    cases reached f r ω h.val with
    | none => simp
    | some x =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [show first x (ω.2.2 ⟨h.val, Nat.lt_succ_of_lt h.isLt⟩) =
        first x (ω.2.2 h.castSucc) from rfl]
      cases first x (ω.2.2 h.castSucc) <;> simp
  rw [step, failure_step, Fin.val_castSucc, add_sub_cancel_left]

theorem failure_eq :
    mean (fun ω => if failure f r ω then 1 else 0) = ∑ h, exhaustion f r h := by
  have zero : missing f r 0 = 0 := by simp [missing, reached, mean_const]
  rw [Fin.sum_univ_castSucc, show (fun h : Fin 6 => exhaustion f r h.castSucc) =
    (fun h => missing f r (h.val + 1) - missing f r h.val) from funext (missing_step f r)]
  rw [Fin.sum_univ_eq_sum_range (fun n => missing f r (n + 1) - missing f r n),
    sum_range_sub, zero, sub_zero]
  exact failure_step f r 6

theorem survival :
    mean (fun ω => if failure f r ω then 1 else 0) +
      outputMean f r 6 (fun _ _ x => 1 - (1 - admission 6 x) ^ 4096) = 1 := by
  unfold failure
  rw [failure_step, missing, exhaustion, outputMean, ← mean_add, ← mean_add]
  refine Eq.trans ?_ (mean_const (α := Coins) (1:ℝ))
  refine congrArg (@mean Coins _) ?_
  funext ω
  unfold score
  rw [show (6 : Fin 7).val = 6 from rfl]
  cases reached f r ω 6 with
  | none => norm_num [paid]
  | some => simp only [paid, Option.some_ne_none, ↓reduceIte, zero_add]; exact add_sub_cancel _ _

theorem bound (hc : Challenge) :
    mean (fun ω => if failure f r ω then 1 else 0) ≤ 1 / 2 ^ 128 := by
  obtain ⟨ξ, hξ, hsum⟩ := hc
  rw [failure_eq]
  exact (sum_le_sum fun i _ => hξ f r i).trans hsum

end AkitaOriginal.Stock.Seven
