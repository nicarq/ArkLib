import Mathlib.Tactic.Linarith

namespace PooledCost.SuffixBudget

theorem retained (S E a b d : ℕ) (rows : 5 ≤ S)
    (count : d ≤ S-5)
    (left : E < (S-2)*(b+1))
    (right : E < (S-5)*(a+1) + 3*(b+1)) :
    E < d*(a+1) + (S-2-d)*(b+1) := by
  have h : S-2 = d+(S-2-d) := by omega
  have h₁ : S-5 = d+(S-5-d) := by omega
  have h₂ : S-2-d = S-5-d+3 := by omega
  rcases le_total b a with ha | ha
  · rw [h, add_mul] at left
    exact left.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) _)
  · rw [h₁, add_mul] at right
    rw [h₂, add_mul, ← Nat.add_assoc]
    exact right.trans_le (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left (S-5-d) (Nat.succ_le_succ ha)) _) _)

theorem increments (H h B L n m : ℕ)
    (hm : n+1 ≤ m)
    (gain : B < h)
    (threshold : 2*B + L < H + n*(h-B)) :
    (m+1)*B+L < H+(m-1)*h := by
  have step := Nat.mul_le_mul_right (h - B) (show n ≤ m-1 by omega)
  have enlarged := threshold.trans_le (Nat.add_le_add_left step H)
  have final := Nat.add_lt_add_right enlarged ((m-1)*B)
  rw [Nat.add_assoc H, ← Nat.mul_add, Nat.sub_add_cancel gain.le] at final
  rw [show (m+1)*B+L = 2*B+L+(m-1)*B by
    rw [show m+1 = 2+(m-1) by omega, add_mul]
    omega]
  exact final

end PooledCost.SuffixBudget
