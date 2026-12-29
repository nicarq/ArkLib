import LedgerLaw
import PolicyLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Retained

def standard (A : OutputInvariant) : Policy where
  cap n u p x :=
    if n = 3 then 40 else if n = 4 then if A u p x then 200 else 0 else 4096
  nonneg _ _ _ _ := by split_ifs <;> norm_num

def bill (P : Policy) (n : ℕ) : OutputTest :=
  fun u p x => failure n u p x + leak P n u p x

def shortfall : OutputTest := fun _ _ x => deficit 40 (admission 3 x)

theorem bill_eq (P : Policy) (n : ℕ) (u p x) :
    bill P n u p x = max (miss (admission n x)) (1 - P.cap n u p x * admission n x) :=
  joint _ _

theorem bill_bound (P : Policy) (n : ℕ) : UnitCost (bill P n) := by
  intro u p x
  rw [bill_eq]
  obtain ⟨hn,hu⟩ := admission_bounds n x
  obtain ⟨ha,hb⟩ := miss_bounds hn hu
  exact ⟨ha.trans (le_max_left _ _),max_le hb
    (sub_le_self _ (mul_nonneg (P.nonneg n u p x) hn))⟩

theorem law_zero (P : Policy) (f : Coefficients) (r : Query) (n : ℕ) :
    law P f r n (fun _ _ _ => 0) = 0 := by
  have e := add_law P f r n (fun _ _ _ => 0) (fun _ _ _ => 0)
  simp only [add_zero] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

variable (f : Coefficients) (r : Query) (A : OutputInvariant)

theorem no_leak {n : ℕ} (h : n ≠ 3) (h' : n ≠ 4) :
    law (standard A) f r n (leak (standard A) n) = 0 := by
  rw [← law_zero (standard A) f r n]
  refine congrArg (law _ _ _ _) ?_
  funext u p x
  obtain ⟨hn,hu⟩ := admission_bounds n x
  have hw := (density_bounds hn hu).2
  simp only [leak, standard, h, h', ↓reduceIte, lost_eq _ hn, keep, min_eq_right hw,
    sub_self, zero_mul]

theorem first_passes {n : ℕ} (hn : n ≤ 3) {G : OutputTest} (hg : UnitCost G) :
    law (standard A) f r n G = outputMean f r n G := by
  apply le_antisymm (lower _ _ _ n (by omega) hg)
  have e : (∑ i ∈ range n, law (standard A) f r i (leak (standard A) i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    exact no_leak f r A (by omega) (by omega)
  exact (upper (standard A) f r n (by omega) hg).trans (by rw [e,add_zero])

theorem shortfall_positive : PositiveTest shortfall :=
  fun _ _ _ => le_max_left _ _

theorem third_bound (h : firstThree f r shortfall ≤ 2.5792 / 2^136) :
    law (standard A) f r 3 (bill (standard A) 3) ≤ 2.6 / 2^136 + 1/2^149 := by
  rw [first_passes f r A (by decide) (bill_bound _ _)]
  have hs := (third_output f r shortfall shortfall_positive).trans h
  have ht : outputMean f r 3 shortfall ≤ 2.6 / 2^136 := by linarith only [hs]
  refine le_trans ?_ (add_le_add ht (le_refl _))
  unfold outputMean
  rw [← mean_const (α := Coins) (1/2^149),← mean_add]
  refine mean_mono fun ω => ?_
  cases reached f r ω 3 with
  | none => simp only [paid,zero_add]; positivity
  | some x =>
    obtain ⟨hp,hu⟩ := admission_bounds 3 x
    exact forty hp hu

def current : ℕ → ℝ
  | 3 => 2.6 * (1 / 2^136) + 1/2^149
  | 4 => 72.5 * (1 / 2^136) + 1/2^149
  | 5 => 8 * (1 / 2^136)
  | 6 => 20 * (1 / 2^136) + 1/2^149
  | _ => 1 / 2^149

def reserve (i : ℕ) : ℝ :=
  if i = 3 ∨ i = 4 then current i else 0

def allowance (i : ℕ) := current i + ∑ j ∈ range i, reserve j

private theorem scaled (e u b : ℝ) (he : 8192 * e = u) (hb : 256 * u = b) (hn : 0 ≤ u) :
    e + e + e + 4 * (2.6*u + e) + 3 * (72.5*u + e) + 8*u + (20*u+e) ≤ b := by
  linarith

private theorem num : (8192:ℝ) * (1 / 2^149) = 1 / 2^136 := by norm_num
private theorem num₂ : (256:ℝ) * (1 / 2^136) = 1 / 2^128 := by norm_num

private theorem combined : current 0 + current 1 + current 2 + 4 * current 3 + 3 * current 4 +
      current 5 + current 6 ≤ 1/(2:ℝ)^128 :=
  scaled _ _ _ num num₂ (by positivity)

theorem fits : ∑ i : Fin 7, allowance i.val ≤ 1/2^128 := by
  have total : (∑ i : Fin 7, allowance i.val) =
      current 0 + current 1 + current 2 + 4 * current 3 + 3 * current 4 +
      current 5 + current 6 := by
    rw [Fin.sum_univ_eq_sum_range allowance]
    norm_num [sum_range_succ,allowance,reserve]
    ring
  exact total.trans_le combined

structure Estimates (f : Coefficients) (r : Query) (A : OutputInvariant) : Prop where
  third : firstThree f r shortfall ≤ 2.5792 / 2^136
  fourth : law (standard A) f r 4 (bill (standard A) 4) ≤ current 4
  fifth : law (standard A) f r 5 (failure 5) ≤ current 5
  terminal : law (standard A) f r 6 (failure 6) ≤ current 6

private theorem from_bill (P : Policy) (n : ℕ)
    (h : law P f r n (bill P n) ≤ current n) :
    law P f r n (failure n) ≤ current n ∧ law P f r n (leak P n) ≤ current n := by
  constructor
  · exact (law_mono P f r n (G := failure n) (J := bill P n) (fun _ _ _ => le_add_of_nonneg_right (le_max_left _ _))).trans h
  · exact (law_mono P f r n (G := leak P n) (J := bill P n) (fun u p x => le_add_of_nonneg_left ((unit_failure n u p x).1))).trans h

theorem bound (h : Estimates f r A) (i : Fin 7) :
    law (standard A) f r i.val (failure i.val) +
      ∑ j ∈ range i.val, law (standard A) f r j (leak (standard A) j) ≤ allowance i.val := by
  have t := third_bound f r A h.third
  rw [← mul_one_div] at t
  have h₃ := from_bill f r (standard A) 3 t
  have h₄ := from_bill f r (standard A) 4 h.fourth
  unfold allowance
  apply add_le_add
  · by_cases hi : i.val ≤ 2
    · rw [first_passes f r A (by omega) (unit_failure _), ← mass_of_failure]
      have hb := price_exceptional f r i
      rw [early_exceptional f r i hi, zero_add] at hb
      have he : current i.val = 1/2^149 := by
        have ht : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases ht with t|t|t <;> rw [t] <;> rfl
      exact hb.trans_eq he.symm
    have he : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases he with t|t|t|t <;> rw [t]
    · exact h₃.1
    · exact h₄.1
    · exact h.fifth
    · exact h.terminal
  apply sum_le_sum
  intro j _
  unfold reserve
  split
  · rename_i hj
    rcases hj with rfl|rfl
    · exact h₃.2
    · exact h₄.2
  rename_i hj
  exact (no_leak f r A (fun he => hj (.inl he)) (fun he => hj (.inr he))).le

theorem challenge_of_estimates
    (h : ∀ f r, ∃ A, Estimates f r A) : Challenge := by
  refine challenge allowance fits ?_
  intro g s
  obtain ⟨B,hB⟩ := h g s
  exact ⟨standard B,bound g s B hB⟩

end AkitaOriginal.Stock.Retained
