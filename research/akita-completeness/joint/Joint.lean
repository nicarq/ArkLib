import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace AkitaJoint

def pairMean (a b c p q : ℝ) : ℝ :=
  (1 - p) * (1 - q) * a + ((1 - p) * q + p * (1 - q)) * b + p * q * c

theorem flatten (a b c p q : ℝ) (hc : 0 ≤ a - 2 * b + c) :
    pairMean a b c p q ≤ pairMean a b c ((p + q) / 2) ((p + q) / 2) := by
  have gain : pairMean a b c ((p + q) / 2) ((p + q) / 2) - pairMean a b c p q =
      (p - q) ^ 2 * (a - 2 * b + c) / 4 := by
    unfold pairMean
    ring
  exact sub_nonneg.mp (gain.symm ▸ (div_nonneg (mul_nonneg (sq_nonneg (p-q)) hc)
    (by norm_num : (0 : ℝ) ≤ 4)))

theorem highDigits {ι : Type*} (indices : Finset ι) (z u h w : ι → ℝ)
    (hw : ∀ i ∈ indices, 0 ≤ w i)
    (hz : ∀ i ∈ indices, z i = 32 * h i + u i)
    (zw : ∑ i ∈ indices, w i * z i ^ 2 ≤ 1100000000)
    (uw : ∑ i ∈ indices, w i * u i ^ 2 ≤ 11000000) :
    ∑ i ∈ indices, w i * h i ^ 2 ≤ 1300000 := by
  have step : ∀ i ∈ indices, 10240 * (w i * h i ^ 2) ≤
      11 * (w i * z i ^ 2) + 110 * (w i * u i ^ 2) := by
    intro i hi
    rw [hz i hi]
    nlinarith only [mul_nonneg (hw i hi) (sq_nonneg (32 * h i + 11 * u i))]
  have total := sum_le_sum step
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at total
  linarith only [total,zw,uw]

theorem totalEnergy (u h t p c : ℝ) (hut : u + t ≤ 22200000) (hh : h ≤ 1300000)
    (hp : p ≤ 650000) (hc : c ≤ 49152) : u + h + t + p + c ≤ 24200000 := by
  linarith

theorem totalEnergyThreeGroups (u h t p c : ℝ) (hut : u + t ≤ 22250000) (hh : h ≤ 1300000)
    (hp : p ≤ 600000) (hc : c ≤ 49152) : u + h + t + p + c ≤ 24200000 := by
  linarith

#print axioms totalEnergyThreeGroups
#print axioms flatten
#print axioms highDigits
#print axioms totalEnergy

end AkitaJoint
