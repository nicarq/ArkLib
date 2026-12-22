import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PooledCost.QuarterTurns

variable {n : ℕ}

def dot (u v : Fin n → ℚ) : ℚ := ∑ i, u i * v i

structure Gram (u v w z : Fin n → ℚ) (e r : ℚ) : Prop where
  uu : dot u u = e
  vv : dot v v = e
  ww : dot w w = e
  zz : dot z z = e
  uv : dot u v = r
  vw : dot v w = r
  wz : dot w z = r
  uz : dot u z = -r
  uw : dot u w = 0
  vz : dot v z = 0

variable {u v w z : Fin n → ℚ} {e r : ℚ}

theorem project (h : Gram u v w z e r) (a b c d : ℚ) :
    (∑ i, (a*u i + b*v i + c*w i + d*z i)^2) =
    (a^2+b^2+c^2+d^2)*e + 2*(a*b+b*c+c*d-d*a)*r := by
  calc
    _ = ∑ i, (a^2*(u i*u i) + b^2*(v i*v i) + c^2*(w i*w i) + d^2*(z i*z i) +
      2*(a*b*(u i*v i) + b*c*(v i*w i) + c*d*(w i*z i) + d*a*(u i*z i) +
        a*c*(u i*w i) + b*d*(v i*z i))) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change a^2*dot u u + b^2*dot v v + c^2*dot w w + d^2*dot z z +
        2*(a*b*dot u v + b*c*dot v w + c*d*dot w z + d*a*dot u z +
          a*c*dot u w + b*d*dot v z) = _
      rw [h.uu,h.vv,h.ww,h.zz,h.uv,h.vw,h.wz,h.uz,h.uw,h.vz]
      ring

theorem correlation (h : Gram u v w z e r) (he : 0 < e) : 2*r^2 ≤ e^2 := by
  have hp : 0 ≤ ∑ i, ((-r)*u i + e*v i + (-r)*w i + 0*z i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [project h] at hp
  apply le_of_mul_le_mul_left _ he
  linarith only [hp]

def hinge (x t : ℚ) : ℚ := max (x-t) 0

theorem align (x y a b t : ℚ) (upper : x ≤ a) (other : y ≤ a) (total : x+y=a+b) :
    hinge x t + hinge y t ≤ hinge a t + hinge b t := by
  unfold hinge
  have ha := le_max_left (a-t) (0 : ℚ)
  have hb := le_max_left (b-t) (0 : ℚ)
  have h₀ := le_max_right (a-t) (0 : ℚ)
  have h₁ := le_max_right (b-t) (0 : ℚ)
  rcases le_total x t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_add]
    apply max_le
    · linarith only [other,ha,h₁]
    · exact add_nonneg h₀ h₁
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total y t with g|g
  · rw [max_eq_right (sub_nonpos.mpr g)]
    linarith only [upper,ha,h₁]
  rw [max_eq_left (sub_nonneg.mpr g)]
  linarith only [total,ha,hb]

end PooledCost.QuarterTurns
