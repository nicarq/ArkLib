import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.PackedDeficit

open Finset

def discount (x : ℚ) : ℚ := x^2 * (256-x^2) / 256

def logical (x : ℚ) : ℚ := x^2 * (64-x^2) / 32

theorem pair (a b : ℚ) :
    discount (a+b) + discount (b-a) =
      logical a + logical b + 3/128 * (a^2-b^2)^2 := by
  unfold discount logical
  ring

theorem lower (a b : ℚ) :
    logical a + logical b ≤ discount (a+b) + discount (b-a) := by
  rw [pair]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

theorem tap (a : ℚ) (ha : a^2 ≤ 64) :
    0 ≤ logical a ∧ logical a ≤ 32 ∧ 0 ≤ discount a ∧ discount a ≤ 48 := by
  unfold logical discount
  have h := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)
  have h' := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (show a^2 ≤ 256 by linarith))
  have h'' := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (show a^2 ≤ 192 by linarith))
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · nlinarith [sq_nonneg (a^2-32)]
  · linarith
  · linarith

theorem threshold (E d z s r C : ℚ) (hd : 0 ≤ d) (hc : d ≤ C) (hz : z < E - r*d) :
    z - max (s-r) 0 * C < E - s*d := by
  have h := mul_le_mul (le_max_left (s-r) 0) hc hd (le_max_right _ _)
  linarith only [h,hz]

theorem mixture {ι : Type} (I : Finset ι) (u f : ι → ℝ) (x h c : ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hx : 0 ≤ x) (hh : x ≤ h) (hp : 0 < h)
    (ha : ∑ i ∈ I, u i ≤ c) (hb : ∑ i ∈ I, u i * Real.exp (f i * h) ≤ c) :
    ∑ i ∈ I, u i * Real.exp (f i * x) ≤ c := by
  have hr := div_nonneg hx hp.le
  have hl := sub_nonneg.mpr ((div_le_one hp).mpr hh)
  calc
    _ ≤ ∑ i ∈ I, ((1-x/h)*u i + x/h*(u i*Real.exp (f i * h))) := by
      refine sum_le_sum fun i hi => ?_
      have e := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (f i*h))
        hl hr (by ring)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        Real.exp_zero, mul_one, show x / h * (f i * h) = f i * x by field_simp] at e
      linarith only [mul_le_mul_of_nonneg_left e (hu i hi)]
    _ ≤ (1-x/h)*c + x/h*c := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hl) (mul_le_mul_of_nonneg_left hb hr)
    _ = c := by ring

end PooledCost.PackedDeficit
