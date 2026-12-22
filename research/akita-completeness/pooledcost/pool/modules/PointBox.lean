import Pool.DigitShear
import Pool.BundleChoice
import Mathlib.Analysis.Complex.Basic

namespace PooledCost.PointBox

open PrefixPhase
open scoped ComplexConjugate

variable {M Y : Type} [Fintype M] [Fintype Y]

theorem multiply (x y : ℂ) : power (x*y) = power x * power y := by
  simp only [power, Complex.mul_re, Complex.mul_im]
  ring

theorem average (p : M → ℝ) (f : M → ℂ) (hp : ∀ i, 0 ≤ p i) (tp : ∑ i, p i = 1) :
    power (avg p f) ≤ ∑ i, p i * power (f i) := by
  simp only [power, avg, mul_add, Finset.sum_add_distrib]
  exact add_le_add (real_average p (fun i => (f i).re) hp tp)
    (real_average p (fun i => (f i).im) hp tp)

theorem remove (p : M → ℝ) (f g : M → ℂ) (a b : ℂ)
    (ha : power a = 1) (hb : power b = 1) :
    (∑ i, p i * paired (a * f i) (b * g i))^2 ≤
    power (avg p (fun i => f i * conj (g i))) := by
  let z := a * conj b
  let v := avg p (fun i => f i * conj (g i))
  have eq : (∑ i, p i * paired (a * f i) (b * g i)) = (z * v).re := by
    simp only [z,v,avg,paired,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz : power z = 1 := by
    have b' : power (conj b) = 1 := by simpa only [power, Complex.conj_re, Complex.conj_im,
      neg_sq] using hb
    rw [show z = a * conj b from rfl,multiply,ha,b',one_mul]
  rw [eq]
  have h : (z*v).re^2 ≤ power (z*v) := le_add_of_nonneg_right (sq_nonneg _)
  rw [multiply,hz,one_mul] at h
  exact h

theorem fourth (p : M → ℝ) (q : Y → ℝ)
    (hp : ∀ i, 0 ≤ p i) (tp : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (tq : ∑ i, q i = 1)
    (a : M → ℂ) (d : Y → ℂ) (c : M → Y → ℂ)
    (ha : ∀ i, power (a i) = 1) (hd : ∀ i, power (d i) = 1) :
    power (avg p (fun i => a i * avg q (fun j => d j * c i j))) ^ 2 ≤
    ∑ y, q y * ∑ z, q z * power (avg p (fun i => c i y * conj (c i z))) := by
  let t (i : M) (y : Y) := d y * c i y
  let h (y z : Y) := ∑ i, p i * paired (t i y) (t i z)
  have first := average p (fun i => a i * avg q (t i)) hp tp
  simp_rw [multiply,ha,one_mul,fun i => paired_average q (t i)] at first
  have commute :
      (∑ i, p i * ∑ y, ∑ z, q y * q z * paired (t i y) (t i z)) =
      ∑ y, q y * ∑ z, q z * h y z := by
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [commute] at first
  have pos (v : ℂ) : 0 ≤ power v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (pow_le_pow_left₀ (pos _) first 2).trans ?_
  refine (real_average q (fun y => ∑ z, q z * h y z) hq tq).trans ?_
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hq y)
  refine (real_average q (h y) hq tq).trans ?_
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hq z)
  exact remove p (fun i => c i y) (fun i => c i z) (d y) (d z) (hd y) (hd z)

theorem budget (joint x k extra : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + (k+extra)))
    (response : 10^9*x ≤ 1060207) (prior : 10^9*k ≤ 2281616)
    (last : 10^9*extra ≤ 12420) : 10^9*joint ≤ 3386435 := by
  linarith only [bound, response, prior, last]

end PooledCost.PointBox
