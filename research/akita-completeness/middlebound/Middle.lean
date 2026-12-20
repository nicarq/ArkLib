import Avoidance
import Harmonic

open Finset Real

namespace AkitaMiddle

theorem productLoss {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω]
    (w : Ω → ℝ) (S : Ω → Finset ι) (p x loss : ι → ℝ)
    (bound : ∀ A : Finset ι, (∑ ω, if Disjoint (S ω) A then w ω else 0) ≤
      ∏ i ∈ A, (1-p i))
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (fee : ∀ i, 1-p i+p i*x i ≤ exp (-loss i)) :
    (∑ ω, w ω * ∏ i ∈ S ω, x i) ≤ exp (-(∑ i, loss i)) := by
  apply (avoidance w S p bound x hx).trans
  rw [← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun i _ => add_nonneg (sub_nonneg.mpr (hp i).2)
    (mul_nonneg (hp i).1 (hx i).1)) (fun i _ => fee i)

theorem retained {ι : Type*} (s : Finset ι) (w loss : ι → ℝ) (n v : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : 0 < n) (hv : 0 ≤ v)
    (mass : n ≤ ∑ i ∈ s, w i) (total : ∑ i ∈ s, w i * loss i ≤ v) :
    n * exp (-(v/n)) ≤ ∑ i ∈ s, w i * exp (-loss i) := by
  have h := sum_le_sum (s := s) (fun i hi =>
    mul_le_mul_of_nonneg_left (Harmonic.supportingExp (loss i) (v/n)) (hw i hi))
  apply le_trans _ h
  have h' := mul_le_mul_of_nonneg_left mass (div_nonneg hv hn.le)
  rw [div_mul_cancel₀ _ hn.ne'] at h'
  have eq : ∑ i ∈ s, w i * (exp (-(v/n)) * (v/n - loss i + 1)) =
      (v/n * (∑ i ∈ s, w i) - (∑ i ∈ s, w i * loss i) + ∑ i ∈ s, w i) *
        exp (-(v/n)) := by
    simp only [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

theorem cancelledEnergy {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (cap : ∀ i ∈ s, w i ^ 2 ≤ 4) (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i) :
    618 * (∑ i ∈ s, w i * e i) ≤
      ∑ i ∈ s, 3/2 * (416-w i^2) * (w i * e i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (by linarith only [cap i hi])
    (mul_nonneg (hw i hi) (he i hi)))

theorem signSecond (x y z : ℝ) :
    ((x+y+z)^2 + (x+y-z)^2 + (x-y+z)^2 + (x-y-z)^2)/4 =
      x^2+y^2+z^2 := by ring

theorem signFourth (x y z : ℝ) :
    ((x+y+z)^4 + (x+y-z)^4 + (x-y+z)^4 + (x-y-z)^4)/4 =
      x^4+y^4+z^4+6*(x^2*y^2+x^2*z^2+y^2*z^2) := by ring

theorem signSixth (x y z : ℝ) :
    ((x+y+z)^6 + (x+y-z)^6 + (x-y+z)^6 + (x-y-z)^6)/4 =
      x^6+y^6+z^6+15*(x^4*(y^2+z^2)+y^4*(x^2+z^2)+z^4*(x^2+y^2))+
      90*x^2*y^2*z^2 := by ring

theorem centeredFourth (s gamma v q gain first second third fourth : ℝ)
    (hs : 0 ≤ s) (h : first ≤ -gamma) (hv : second ≤ v)
    (ht : -third ≥ 844000*gamma + gain) (hq : fourth ≤ q) :
    fourth + 4*s*third + 6*s^2*second + 4*s^3*first + s^4 ≤
    q + s^4 - 4*s^3*gamma + 6*s^2*v - 4*s*(844000*gamma+gain) := by
  linarith only [hq, mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_left hv (sq_nonneg s), mul_le_mul_of_nonneg_left h (pow_nonneg hs 3)]

theorem lowCubic (s t a b : ℝ) (hs : 0 ≤ s) (ha : a ≤ t)
    (hb : b ≤ 7104*1600 + t/(27*448)) :
    a+s*b ≤ t+s*(7104*1600 + t/(27*448)) :=
  add_le_add ha (mul_le_mul_of_nonneg_left hb hs)

end AkitaMiddle
