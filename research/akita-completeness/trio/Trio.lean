import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaTrio

theorem splitWeight (x y t w : ℝ) (hw : 0 < w) (h : x + y = w) :
    x * (t / w) + y * (t / w) = t := by
  rw [← add_mul, h]
  field_simp

theorem positionCover (t : ℝ) :
    (3*16+28+3*2)/100 * (t/(82/100)) = t ∧
    (4*16+28+3*2)/100 * (t/(98/100)) = t ∧
    4*(2/100) * (t/(8/100)) = t := by
  constructor
  · ring
  constructor <;> ring

theorem collisionIdentity {ι : Type} (s : Finset ι) (p : ι → ℝ)
    (u : ℝ) (h : ∑ i ∈ s, p i = 1) (hc : (s.card:ℝ) * u = 1) :
    (∑ i ∈ s, (p i-u)^2) = (∑ i ∈ s, (p i)^2) - u := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    h, sum_const, nsmul_eq_mul]
  nlinarith only [congrArg (fun z : ℝ => z * u) hc]

theorem averageTV {ι : Type} (s : Finset ι) (d v w : ι → ℝ)
    (h : ∀ i ∈ s, |d i| ≤ v i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * d i) ≤ ∑ i ∈ s, w i * v i := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((le_abs_self (d i)).trans (h i hi)) (hw i hi)

theorem capRemainder (z g t b r : ℝ) (k : ℕ) (hk : Even k) (hg : 0 < g)
    (hb : r ≤ b / g^k) (h : t = z^k * r) : t ≤ (z/g)^k * b := by
  rw [h, div_pow, div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left hb (hk.pow_nonneg z)).trans_eq (by field_simp)

theorem tangentBand (r s u v x y : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : r * (x/u) + s * (y/v) ≤ r+s) :
    r * ((x-u)/u) + s * ((y-v)/v) ≤ 0 := by
  rw [sub_div,sub_div,div_self hu.ne',div_self hv.ne']
  linarith

theorem budget (u h z c : ℕ) (hu : u ≤ 14200000) (hh : h ≤ 1300000)
    (hz : z ≤ 9400848) (hc : c ≤ 49152) : u+h+z+c ≤ 24950000 := by omega

#print axioms splitWeight
#print axioms positionCover
#print axioms collisionIdentity
#print axioms averageTV
#print axioms capRemainder
#print axioms tangentBand
#print axioms budget

end AkitaTrio
