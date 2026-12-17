import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AkitaImages

theorem powerRemainder (x m b : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hxb : x ≤ b) (hmb : m ≤ b) (n : ℕ) :
    x^(n+2) - m^(n+2) - ((n:ℝ)+2)*m^(n+1)*(x-m) ≤
      ((n:ℝ)+2)*((n:ℝ)+1)/2 * b^n * (x-m)^2 := by
  have hb : 0 ≤ b := hx.trans hxb
  induction n with
  | zero => norm_num; nlinarith
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_right hxb
      (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)/2 * b^n * (x-m)^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hmb (n+1))
      (show 0 ≤ ((n:ℝ)+2)*(x-m)^2 by positivity)
    push_cast
    simp only [pow_succ] at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]

theorem productMean (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (min u v)^2 ≤ u*v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, sq]
    exact mul_le_mul_of_nonneg_left h hu
  · rw [min_eq_right h, sq]
    exact mul_le_mul_of_nonneg_right h hv

theorem centeredPower {ι : Type} (I : Finset ι) (x : ι → ℝ)
    (m b : ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (hm : 0 ≤ m)
    (hxb : ∀ i ∈ I, x i ≤ b) (hmb : m ≤ b)
    (hmean : ∑ i ∈ I, (x i - m) = 0) (n : ℕ) :
    ∑ i ∈ I, (x i ^ (n+2) - m^(n+2)) ≤
      ((n:ℝ)+2)*((n:ℝ)+1)/2 * b^n * ∑ i ∈ I, (x i - m)^2 := by
  have h := Finset.sum_le_sum (s := I)
    (fun i hi => powerRemainder (x i) m b (hx i hi) hm (hxb i hi) hmb n)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, mul_zero, sub_zero,
      ← Finset.mul_sum] at h
  exact h

theorem sparse (k m u h t p c : ℕ) (hk : k ≤ 4) (hm : m ≤ 102)
    (hz : u+h ≤ 2*224*256*m) (ht : t ≤ 8*k*344960)
    (hp : p ≤ k*344960) (hc : c ≤ 49152) :
    u+h+t+p+c ≤ 24200000 := by omega

theorem anchor (u h t p c : ℕ) (hu : u ≤ 11000000) (hh : h ≤ 1300000)
    (ht : t ≤ 1250000) (hp : p ≤ 11350848) (hc : c ≤ 49152) :
    u+h+t+p+c ≤ 24950000 := by omega

theorem weakRow (u p : ℕ) (h : u ≤ 23600000 - 344960)
    (hp : p ≤ 224 * (6*16^2+2^2)) : u+p ≤ 23600000 := by omega

#print axioms powerRemainder
#print axioms productMean
#print axioms centeredPower
#print axioms sparse
#print axioms anchor
#print axioms weakRow

end AkitaImages
