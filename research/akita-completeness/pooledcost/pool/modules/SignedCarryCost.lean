import Pool.IndicatorAverage
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PooledCost.SignedCarryCost

open Independent

def low (z : ℤ) : ℤ := (z + 8) % 16 - 8

def middle (z : ℤ) : ℤ := low ((z - low z) / 16)

def oddPart (z : ℤ) : ℤ := if low z = -8 then 0 else low z

def correction (z : ℤ) : ℚ := (low z : ℚ)^2 - 2 * (z : ℚ) * oddPart z

theorem shorten (a : ℤ) : (low a : ℚ)^2 ≤ (a : ℚ)^2 := by
  have h : (-a ≤ low a ∧ low a ≤ a) ∨ (a ≤ low a ∧ low a ≤ -a) := by
    unfold low
    omega
  have iz : (low a)^2 ≤ a^2 := by
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  exact_mod_cast iz

theorem carried (z : ℤ) :
    256 * (middle z : ℚ)^2 ≤ ((z : ℚ) - low z)^2 := by
  let a := (z - low z) / 16
  have ha : z - low z = 16*a := by unfold a low; omega
  have e : (z : ℚ) - (low z : ℚ) = 16 * (a : ℚ) := by exact_mod_cast ha
  rw [e]
  change 256 * (low a : ℚ)^2 ≤ _
  linarith only [shorten a]

theorem both_signs (z : ℤ) :
    128 * ((middle z : ℚ)^2 + (middle (-z) : ℚ)^2) ≤ (z : ℚ)^2 + correction z := by
  have h := carried (-z)
  rw [Int.cast_neg] at h
  unfold correction oddPart
  split
  next h₁ =>
    have h₂ : low (-z) = -8 := by unfold low at *; omega
    rw [h₂] at h
    rw [h₁]
    have hp := carried z
    rw [h₁] at hp
    rw [Int.cast_zero,mul_zero]
    linarith only [hp, h]
  next h₁ =>
    have h₂ : low (-z) = -low z := by unfold low at *; omega
    rw [h₂,Int.cast_neg] at h
    linarith only [carried z, h]

variable {n : ℕ}

theorem signed_cost (w : Raw n) (z : Fin n → ℤ) (q c : ℚ)
    (symm : mean w (fun i => (middle (z i) : ℚ)^2) =
      mean w (fun i => (middle (-z i) : ℚ)^2))
    (energy : mean w (fun i => (z i : ℚ)^2) ≤ q)
    (error : mean w (fun i => correction (z i)) ≤ c) :
    mean w (fun i => (middle (z i) : ℚ)^2) ≤ (q+c)/256 := by
  have h : mean w (fun i => 128 * ((middle (z i) : ℚ)^2 + (middle (-z i) : ℚ)^2)) ≤
      mean w (fun i => (z i : ℚ)^2 + correction (z i)) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (both_signs (z i)) (w.nonneg i)
  rw [mean_scale, mean_add, mean_add, ← symm] at h
  linarith only [h,energy,error]

theorem channel (w : Raw n) (z : Fin n → ℤ) (u : ℚ)
    (symm : mean w (fun i => (middle (z i) : ℚ)^2) =
      mean w (fun i => (middle (-z i) : ℚ)^2))
    (energy : 224 * mean w (fun i => (z i : ℚ)^2) ≤ 54408/1000 * u)
    (error : mean w (fun i => correction (z i)) ≤ 2427/8) :
    224 * mean w (fun i => (middle (z i) : ℚ)^2) ≤
      6801/32000 * u + 16989/64 := by
  have h := signed_cost w z _ _ symm (le_refl _) error
  linarith only [h,energy]

end PooledCost.SignedCarryCost
