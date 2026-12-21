import Statement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PooledCost.RawCost

variable {n : ℕ}

theorem V_nonneg (h : Prefix n) : 0 ≤ V h :=
  Finset.sum_nonneg fun j _ => Nat.cast_nonneg (h.W j)

theorem allowance_nonneg (h : Prefix n) : 0 ≤ allowance h :=
  mul_nonneg (by norm_num [alpha]) (V_nonneg h)

theorem credit_ratio (h : Prefix n) : credit h = 37 / 15000 * allowance h := by
  rw [credit, allowance, ← mul_assoc]
  norm_num [alpha, beta]

theorem mult_limits (x : ℚ) : 0 ≤ multiplier x ∧ multiplier x ≤ 5 := by
  unfold multiplier
  split
  · norm_num
  split
  · rename_i _ hx
    have den : 0 < 1 - x := by linarith
    exact ⟨div_nonneg (by norm_num) den.le, (div_le_iff₀ den).mpr (by linarith)⟩
  · norm_num

theorem factor_nonneg (x : ℚ) : 0 ≤ gamma / gap * multiplier x :=
  mul_nonneg (by norm_num [gamma, gap, scale, alpha]) (mult_limits x).1

theorem identity (h : Prefix n) (i : Fin n) :
    proposal h i = max (pooled h i - allowance h) 0 := by
  have ha := allowance_nonneg h
  unfold proposal pooled
  split
  · rename_i valid
    have hs : allowance h ≤ scale := valid.2.trans (by norm_num [cutoff, gap, scale, alpha])
    rcases le_total scale (bill h i) with hi | hi
    · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr (hs.trans hi)),
        min_eq_left (by linarith), max_eq_left (sub_nonneg.mpr hs)]
    · rw [min_eq_right hi]
      exact min_eq_right (max_le (by linarith) (sub_nonneg.mpr hs))
  · rw [max_eq_right (by linarith)]

end PooledCost.RawCost
