import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PooledCost.SparseEnvelope

noncomputable def tail (x a b : ℝ) : ℝ :=
  max ((max x 0)^2 + a * max x 0 - b) 0

theorem perturb (x g a b r t : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hh : tail x a b ≤ r^2) (hb : b + a^2/4 ≤ t^2) :
    tail (x+g) a b ≤ (r+max g 0)^2 + 2*t*max g 0 := by
  let u := max x 0
  let v := max g 0
  let w := max (x+g) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hw : 0 ≤ w := le_max_right _ _
  have hx : w ≤ u+v :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) (add_nonneg hu hv)
  have hy : u^2 + a*u - b ≤ r^2 := (le_max_left _ _).trans hh
  have hs : u + a/2 ≤ r + t := by
    have hq : (u+a/2)^2 ≤ (r+t)^2 := by
      nlinarith only [hy,hb,mul_nonneg hr ht]
    by_contra! h
    have h1 : 0 < (u+a/2-(r+t))*(u+a/2+(r+t)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [h1,hq]
  apply max_le
  · change w^2 + a*w - b ≤ (r+v)^2 + 2*t*v
    nlinarith only [hy, mul_self_le_mul_self hw hx, mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_right hs hv]
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [ht]) hv)

theorem isolated (m n s : ℝ)
    (hs : s ≤ 121 - 76/1000*n) (hz : 2*m - 121 ≤ s)
    (hm : 9 ≤ m) (hn : n ≤ 121) :
    76/1000*n ≤ min 12 (121 - |s|) := by
  rw [le_min_iff]
  refine ⟨by linarith, ?_⟩
  rw [le_sub_comm]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem oneOfFour (a b c d : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    (if a+b+c+d = 1 then (1 : ℝ) else 0) =
      a+b+c+d - 2*(a*b+a*c+a*d+b*c+b*d+c*d) +
      3*(a*b*c+a*b*d+a*c*d+b*c*d) - 4*a*b*c*d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

end PooledCost.SparseEnvelope
