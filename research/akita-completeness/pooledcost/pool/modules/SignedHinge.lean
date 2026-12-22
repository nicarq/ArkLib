import Statement
import Mathlib.Tactic.Linarith

namespace PooledCost.SignedHinge

def hinge (x : ℚ) : ℚ := max x 0

theorem one_sign (z a b : ℚ) (ha : -b ≤ a) (hb : a ≤ b) :
    hinge (z+a) + hinge (z-a) ≤ hinge (z+b) + hinge (z-b) := by
  have h1 := le_max_left (z+b) 0
  have h2 := le_max_left (z-b) 0
  have h3 := le_max_right (z+b) 0
  have h4 := le_max_right (z-b) 0
  unfold hinge
  rcases le_total (z+a) 0 with h|h
  · rw [max_eq_right h]
    rcases le_total (z-a) 0 with k|k
    · rw [max_eq_right k]
      linarith
    · rw [max_eq_left k]
      linarith
  · rw [max_eq_left h]
    rcases le_total (z-a) 0 with k|k
    · rw [max_eq_right k]
      linarith
    · rw [max_eq_left k]
      linarith

def sumSigns (z : ℚ) : List ℚ → ℚ
  | [] => hinge z
  | a :: l => sumSigns (z+a) l + sumSigns (z-a) l

theorem signs_convex (z a b : ℚ) (ha : -b ≤ a) (hb : a ≤ b) (l : List ℚ) :
    sumSigns (z+a) l + sumSigns (z-a) l ≤
    sumSigns (z+b) l + sumSigns (z-b) l := by
  induction l generalizing z with
  | nil => exact one_sign z a b ha hb
  | cons c l ih =>
    simp only [sumSigns]
    have add (x : ℚ) : z + x + c = z + c + x := by linarith
    have sub (x : ℚ) : z - x + c = z + c - x := by linarith
    have add' (x : ℚ) : z + x - c = z - c + x := by linarith
    have sub' (x : ℚ) : z - x - c = z - c - x := by linarith
    rw [add a, sub a, add' a, sub' a, add b, sub b, add' b, sub' b]
    linarith only [ih (z+c), ih (z-c)]

theorem dominate (z : ℚ) (l r : List ℚ)
    (h : List.Forall₂ (fun a b => -b ≤ a ∧ a ≤ b) l r) :
    sumSigns z l ≤ sumSigns z r := by
  induction h generalizing z with
  | nil => exact le_rfl
  | @cons a b l r hab _ ih =>
    exact le_trans (add_le_add (ih (z+a)) (ih (z-a)))
      (signs_convex z a b hab.1 hab.2 r)

theorem tail (x t v : ℚ) :
    (if t ≤ x then t-v else 0) ≤ hinge (x-v) := by
  split
  · exact le_trans (sub_le_sub ‹t ≤ x› (le_refl v)) (le_max_left _ _)
  · exact le_max_right _ _

end PooledCost.SignedHinge
