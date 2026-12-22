import Mathlib.Algebra.BigOperators.Ring.Finset
import Pool.RetryGate

namespace PooledCost.OpeningGrid

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S] [DecidableEq B]

def mass (p : A → ℚ) (f : A → B) (b : B) :=
  ∑ a, if f a = b then p a else 0

theorem pair (p : A → ℚ) (f : A → B) :
    ∑ b, mass p f b ^ 2 =
    ∑ a, ∑ c, p a * p c * if f a = f c then 1 else 0 := by
  simp_rw [mass, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [ite_mul, mul_ite]

theorem divergence [DecidableEq A] (p : A → ℚ) (w : S → ℚ) (f : S → A → B) (q d : ℚ)
    (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1)
    (hw : ∑ i, w i = 1)
    (h : ∀ a c, q * (∑ i, w i * if f i a = f i c then 1 else 0) ≤
      1 + d + if a = c then q else 0) :
    ∑ i, w i * (q * (∑ b, mass p (f i) b ^ 2) - 1) ≤
      d + q * ∑ a, p a ^ 2 := by
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw, pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hm : ∀ a, ∑ i, ∑ c, w i * (q * (p a * p c * if f i a = f i c then 1 else 0)) ≤
      p a * (1+d) + q * p a ^ 2 := by
    intro a
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ c, p a * p c * (1+d + if a = c then q else 0) := by
        apply Finset.sum_le_sum
        intro c _
        convert mul_le_mul_of_nonneg_left (h a c) (mul_nonneg (hp a) (hp c)) using 1
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        simp [← Finset.sum_mul, ← Finset.mul_sum, hp', mul_ite]
        ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hm a)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp'] at hs
  linarith only [hs]

theorem projection (p : A → ℚ) (f : A → B) (k : ℚ)
    (h : ∀ a, (∑ c, if f a = f c then (1 : ℚ) else 0) ≤ k) :
    ∑ b, mass p f b ^ 2 ≤ k * ∑ a, p a ^ 2 := by
  let u := fun a c => p a ^ 2 * if f a = f c then (1 : ℚ) else 0
  have total : ∑ a, ∑ c, u a c ≤ k * ∑ a, p a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    dsimp [u]
    rw [← Finset.mul_sum, mul_comm k]
    exact mul_le_mul_of_nonneg_left (h a) (sq_nonneg _)
  rw [pair]
  have bound : 2 * (∑ a, ∑ c, p a * p c * if f a = f c then 1 else 0) ≤
      ∑ a, ∑ c, (u a c + u c a) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro c _
    by_cases e : f a = f c
    · simp [u, e]
      nlinarith only [sq_nonneg (p a - p c)]
    · simp [u, e, Ne.symm e]
  simp_rw [Finset.sum_add_distrib] at bound
  have sym : ∑ a, ∑ c, u c a = ∑ a, ∑ c, u a c := Finset.sum_comm
  rw [sym] at bound
  linarith only [bound, total]

end PooledCost.OpeningGrid
