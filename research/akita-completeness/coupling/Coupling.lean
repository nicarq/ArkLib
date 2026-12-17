import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace AkitaCoupling

theorem bothRejected (x y : ℤ) :
    (¬ (-528 ≤ x ∧ y ≤ 495)) ∧ (¬ (-528 ≤ -y ∧ -x ≤ 495)) ↔
      x ≤ -529 ∨ 529 ≤ y ∨ (x ≤ -496 ∧ 496 ≤ y) := by
  omega

theorem commonSigns {α : Type} [Fintype α] (flip : α ≃ α)
    (pass : α → Bool) (score : α → ℝ) (even : ∀ x, score (flip x) = score x) :
    2 * (∑ x, if pass x then score x else 0) =
    ∑ x, (score x + (if pass x && pass (flip x) then score x else 0)
      - (if !(pass x || pass (flip x)) then score x else 0)) := by
  let f (x : α) := if pass x then score x else 0
  calc
    _ = (∑ x, f x) + ∑ x, f (flip x) := by
      rw [Equiv.sum_comp flip, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [f]
      rw [even x]
      cases pass x <;> cases pass (flip x) <;> simp

theorem pairAccounting (a b c : ℝ) :
    2 * (a + b/2) = (a + b + c) + a - c := by ring

theorem selectiveLower (p q r s : ℝ) (hq : 0 ≤ q)
    (h : 2*p = r+q-s) : (r-s)/2 ≤ p := by linarith

theorem sixBlock (p r h b e : ℝ) (hp : 606670/1000000 * (3/97) ≤ p)
    (hr : p ≤ 2*r+b) (hh : r ≤ h+e) (he : e ≤ 1/2^182) :
    18762/1000000 < 2*h+b := by linarith

theorem pairedVariance (r b : ℝ) :
    b + (2*r-2*b)/4 - r^2 = r*(1/2-r) + b/2 := by ring

theorem tailAdjustment (p r : ℝ) (hr : 0 < 1-r) :
    p-(p-r)/(1-r) = r*(1-p)/(1-r) := by
  rw [sub_div' (ne_of_gt hr)]
  congr 1
  ring

theorem meanAdjustment (u v r : ℝ) (hr : 0 < 1-r) :
    u-(u-r*v)/(1-r) = r*(v-u)/(1-r) := by
  rw [sub_div' (ne_of_gt hr)]
  congr 1
  ring

theorem maskRate : (96 : ℝ)/2^129 = 3/2^124 := by norm_num

theorem highDespiteAdmission (s a b : ℝ) (hs : 1100000000 < s^2)
    (ha : a^2 ≤ 6494208) (hb : 0 ≤ b) (hu : 0 ≤ s)
    (hz : s ≤ a+32*b) : 915000 < b^2 := by
  have hs' : 33166 < s := by nlinarith
  have ha' : a < 2549 := by nlinarith
  have h : 95675/100 < b := by linarith
  nlinarith

theorem completePrefix : (224:ℕ)*(9812+37590+1628)+14336+8*344960+49152=13805888 := by
  norm_num

theorem weightedOmission (w x : ℝ) (hw : 0 ≤ w) (hx : x ≤ 1540) :
    w*(x-1029/2) ≤ w*(2051/2) := by nlinarith

theorem harmonicFactor (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    x^4 ≤ y^4 := by
  exact pow_le_pow_left₀ hx hy 4

theorem rankBudget (w d x : ℝ) (hw : 989*w+1025500000*d ≤ 380848000000)
    (hx : x ≤ 24520000+989*w/1000000+2051*d/2) : x+49152 ≤ 24950000 := by
  linarith

#print axioms bothRejected
#print axioms commonSigns
#print axioms pairAccounting
#print axioms selectiveLower
#print axioms sixBlock
#print axioms pairedVariance
#print axioms tailAdjustment
#print axioms meanAdjustment
#print axioms maskRate
#print axioms highDespiteAdmission
#print axioms completePrefix
#print axioms weightedOmission
#print axioms harmonicFactor
#print axioms rankBudget
end AkitaCoupling
