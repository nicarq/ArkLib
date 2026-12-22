import Pool.IndicatorAverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PooledCost.EventPlanes

open Independent

variable {n : ℕ}

theorem average_le (w : Raw n) {f g : Fin n → ℚ} (le : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (w.nonneg i)

theorem second_point (a b x u : ℚ) (hu : u = 0 ∨ u = 1) :
    4*(a+b)*(u*x) + 4*a*b ≤ x^2 + 4*b*x +
      4*(a+b)*((a-b)*u + b) := by
  rcases hu with h | h
  · rw [h]
    nlinarith only [sq_nonneg (x+2*b)]
  · rw [h]
    nlinarith only [sq_nonneg (x-2*a)]

theorem second (w : Raw n) (x u : Fin n → ℚ) (a b : ℚ) (hab : 0 < a+b)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hx : mean w x = 0)
    (hs : mean w (fun i => (x i)^2) ≤ 4*a*b) :
    mean w (fun i => u i * x i) ≤ (a-b) * mean w u + b := by
  have h := average_le w fun i => second_point a b (x i) (u i) (hu i)
  rw [mean_add,mean_const,mean_scale,mean_add,mean_add,mean_scale,mean_scale,
    mean_add,mean_scale,mean_const,hx,mul_zero,add_zero] at h
  exact le_of_mul_le_mul_left (by linarith only [h,hs]) (mul_pos (by norm_num : (0:ℚ)<4) hab)

theorem fourth_point (a x u : ℚ) (hu : u = 0 ∨ u = 1) :
    256*a^3*(u*x) ≤ 27*x^4 + (256*a^3*a)*u := by
  rcases hu with h | h
  · rw [h]
    nlinarith only [sq_nonneg (x^2)]
  · rw [h]
    have hp : 0 ≤ 3*x^2 + 8*a*x + 16*a^2 := by
      nlinarith only [sq_nonneg (3*x+4*a),sq_nonneg a]
    nlinarith only [mul_nonneg (sq_nonneg (3*x-4*a)) hp]

theorem fourth (w : Raw n) (x u : Fin n → ℚ) (a b : ℚ) (ha : 0 < a)
    (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hs : 27 * mean w (fun i => (x i)^4) ≤ 256*a^3*b) :
    mean w (fun i => u i * x i) ≤ a * mean w u + b := by
  have h := average_le w fun i => fourth_point a (x i) (u i) (hu i)
  rw [mean_scale, mean_add, mean_scale, mean_scale] at h
  exact le_of_mul_le_mul_left (by linarith only [h,hs])
    (mul_pos (by norm_num : (0:ℚ)<256) (pow_pos ha 3))

end PooledCost.EventPlanes
