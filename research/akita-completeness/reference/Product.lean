import Reference

open Finset
namespace AkitaReference

theorem sumBelowProduct {I : Type} (s : Finset I) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h : 0 ≤ ∑ j ∈ s, x j := sum_nonneg (fun j _ => hx j)
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by have := hx i; linarith))
    nlinarith [mul_nonneg (hx i) h]

theorem longRetries {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (q : ℝ) (hq : 0 ≤ q) (h : q ≤ ∑ i, x i) (k : ℕ) :
    q^k ≤ (15/16:ℝ)^(16*k) * ∏ i, (1+x i/15)^(16*k) := by
  have major : q ≤ (1 + (q-1)/16)^16 := by
    have u := one_add_mul_le_pow (a := (q-1)/16) (by linarith) 16
    norm_num at u
    exact le_trans (by linarith) u
  have larger : 1 + (q-1)/16 ≤ 15/16 * ∏ i, (1+x i/15) := by
    have hs := sumBelowProduct univ (fun i => x i / 15) (fun i => by have := hx i; positivity)
    rw [← sum_div] at hs
    linarith
  have hn : 0 ≤ 1 + (q-1)/16 := by linarith
  rw [prod_pow, ← mul_pow, pow_mul]
  exact pow_le_pow_left₀ hq (major.trans (pow_le_pow_left₀ hn larger _)) _

theorem convolve {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (a : X → ℝ) (b : Y → ℝ) (k : ℕ) :
    ∑ x, ∑ y, p x * q y * (a x + b y)^k =
    ∑ j ∈ range (k+1), (∑ x, p x * a x ^ j) * (∑ y, q y * b y ^ (k-j)) * k.choose j := by
  simp only [add_pow, mul_sum]
  simp_rw [show ∀ x, ∑ y, ∑ j ∈ range (k+1),
      p x * q y * (a x ^ j * b y ^ (k-j) * k.choose j) =
      ∑ j ∈ range (k+1), ∑ y, p x * q y * (a x ^ j * b y ^ (k-j) * k.choose j)
      from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul, sum_mul]
  exact sum_congr rfl fun x _ => by ring

end AkitaReference
