import Statement
import Mathlib.Tactic.Linarith

namespace PooledCost.ShiftedMoment

def varianceTerm (x y d n v : ℚ) : ℚ :=
  6 * x * y + 6 * n * (x + y + d) - 2 * v * (x + y + d + n)

def upper (x y e n v : ℚ) : ℚ :=
  6 * x * y + 6 * n * (x + y + e) - 2 * v * (x + y - e + n)

theorem localBound {x y d n v e cap : ℚ} (hy : 0 ≤ y) (hn : 0 ≤ n)
    (hnc : n ≤ cap) (hv : 0 ≤ v) (hvx : v ≤ 3 * x)
    (hd : -e ≤ d) (he : d ≤ e) :
    varianceTerm x y d n v ≤ upper x y e cap v := by
  have h₁ : 0 ≤ 6 * x + 6 * y + 6 * e - 2 * v := by linarith
  unfold varianceTerm upper
  linarith only [mul_nonneg (sub_nonneg.mpr hnc) h₁,
    mul_nonneg hn (sub_nonneg.mpr he), mul_nonneg hv (show 0 ≤ e + d by linarith)]

theorem eventBound {x y z e n v : ℚ} (hn : 0 ≤ n) (hvx : v ≤ 3 * x)
    (hyz : y ≤ z) :
    upper x y e n v ≤ upper x z e n v := by
  have h : 0 ≤ 6 * x + 6 * n - 2 * v := by linarith
  unfold upper
  linarith only [mul_nonneg (sub_nonneg.mpr hyz) h]

end PooledCost.ShiftedMoment
