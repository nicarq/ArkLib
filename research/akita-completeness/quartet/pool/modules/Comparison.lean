import Pool.TotalMass
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PairedLanes

-- pairedlanes/opening.md, section "Paired rows".
def caseRate (e m f s : Bool) : ℚ :=
  if e then 1
  else if m then
    if f then 86 / 6100 + 1 / 78 else 87 / 6100
  else if s then pairsRate else tripleRate

namespace Comparison

def indicator (b : Bool) : ℚ := if b then 1 else 0

theorem cover (e m f s : Bool) :
    caseRate e m f s ≤ indicator e + indicator m * (15/1000) + indicator f * (12/1000) +
      (1 - indicator s) * tripleRate + indicator s * pairsRate := by
  cases e <;> cases m <;> cases f <;> cases s <;> decide +kernel

abbrev Event := Position → Position → Position → Position → Bool

def mass (a b c d : Position) : ℚ :=
  ((weight a * weight b * weight c * weight d : ℕ) : ℚ)

theorem on_event (p : Event) :
    (∑ a, ∑ b, ∑ c, ∑ d, mass a b c d * indicator (p a b c d)) = (count p : ℚ) := by
  simp only [count, Nat.cast_sum, mass, indicator, mul_ite, mul_one, mul_zero,
    apply_ite Nat.cast, Nat.cast_zero]

theorem on_all :
    (∑ a, ∑ b, ∑ c, ∑ d, mass a b c d) = (224 : ℚ) ^ 4 := by
  simpa only [indicator, ite_true, mul_one, total_mass, Nat.cast_pow, Nat.cast_ofNat] using
    on_event (fun _ _ _ _ => true)

theorem weighted (a b c d : Position) :
    mass a b c d * caseRate (exceptional a b c d) (marked a b c d) (few a b c d)
      (PairedLanes.split a b c d) ≤
    mass a b c d * indicator (exceptional a b c d) +
    mass a b c d * indicator (marked a b c d) * (15/1000) +
    mass a b c d * indicator (few a b c d) * (12/1000) +
    (mass a b c d - mass a b c d * indicator (PairedLanes.split a b c d)) * tripleRate +
    mass a b c d * indicator (PairedLanes.split a b c d) * pairsRate := by
  have h : 0 ≤ mass a b c d := by
    unfold mass
    positivity
  simpa only [mul_add, ← mul_assoc, mul_sub, mul_one] using mul_le_mul_of_nonneg_left
    (cover (exceptional a b c d) (marked a b c d) (few a b c d) (PairedLanes.split a b c d)) h

end Comparison

open Comparison

theorem caseRate_average {ppb : ℕ} (cap : Goal ppb) :
    (∑ a, ∑ b, ∑ c, ∑ d, mass a b c d *
      caseRate (exceptional a b c d) (marked a b c d) (few a b c d)
        (PairedLanes.split a b c d)) / 224^4 ≤ (ppb : ℚ) / 10^9 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
    Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    Finset.sum_le_sum (s := Finset.univ) fun d _ => weighted a b c d
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    on_event, on_all] at h
  apply le_trans (div_le_div_of_nonneg_right h (by norm_num : (0 : ℚ) ≤ 224^4))
  unfold Goal allowance at cap
  simpa only [mul_comm] using cap

end PairedLanes
