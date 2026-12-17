import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaSingle

theorem upperDigit (z u : ℤ) (hz : -16 ≤ z ∧ z < 16) (hu : u = z % 16) :
    z^2 ≤ (max u (16-u))^2 := by
  have e : z = u ∨ z = u - 16 := by omega
  have a := le_max_left u (16-u)
  have b := le_max_right u (16-u)
  have h : 0 ≤ u ∧ u < 16 := by omega
  rcases e with e | e
  · rw [e, sq, sq]
    exact mul_self_le_mul_self h.1 a
  · rw [e, show u-16 = -(16-u) by ring, neg_sq, sq, sq]
    exact mul_self_le_mul_self (by omega) b

theorem runCount (n r k g : ℕ)
    (hg : r*g ≤ n) (hn : n*(31-r*k) ≤ 930) :
    (r*g)*(31-r*k) ≤ 930 := by
  exact le_trans (Nat.mul_le_mul_right _ hg) hn

theorem pairExponent (singles bad : ℕ) (h : bad ≤ singles) :
    3*bad + (singles-bad) = singles + 2*bad := by omega

theorem pairCancellation (u v : ℤ) (hv : v % 2 = 0) (hne : v % 16 ≠ 0)
    (ha : (u+v) % 32 = 1 ∨ (u+v) % 32 = 31) :
    (u-v) % 32 ≠ 1 ∧ (u-v) % 32 ≠ 31 := by omega

theorem excess (x h t l : ℝ) (ht : 0 < t) (hl : t < l) :
    Real.exp (t*x) - Real.exp (t*h) ≤
      (t / (l-t)) * Real.exp (t*h - 1) * Real.exp (l*(x-h)) := by
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*h-t*x))
    (Real.exp_pos (t*x)).le
  rw [← Real.exp_add, show t*x+(t*h-t*x)=t*h by ring] at u
  have v := Real.add_one_le_exp ((l-t)*(x-h)-1)
  have a : 0 < l-t := sub_pos.mpr hl
  have b := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ t*Real.exp (t*x))
  rw [mul_assoc t _ (Real.exp _), ← Real.exp_add, show t*x+((l-t)*(x-h)-1)=t*h-1+l*(x-h) by ring] at b
  rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ a]
  nlinarith only [b,mul_le_mul_of_nonneg_right u a.le]

theorem residual (u t h p c : ℝ) (hut : u+t ≤ 22150000)
    (hh : h ≤ 1300000) (hp : p ≤ 1450848) (hc : c ≤ 49152) :
    u+t+h+p+c ≤ 24950000 := by linarith

theorem gramBudget (off cross : ℝ) (hc : 0 ≤ cross)
    (hs : off+cross ≤ 20500000^2) :
    (3875/16256)*off + (9627498158041/81920000000000)*cross ≤
    (3875/16256)*(20500000^2) := by linarith

#print axioms upperDigit
#print axioms runCount
#print axioms pairExponent
#print axioms pairCancellation
#print axioms excess
#print axioms residual
#print axioms gramBudget
end AkitaSingle
