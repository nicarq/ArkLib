import Pool.SuffixChoice
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.PrefixPhase

variable {I B M : Type} [Fintype I] [Fintype B] [Fintype M]

def power (u : ℂ) : ℝ := u.re^2 + u.im^2

def avg {A : Type} [Fintype A] (w : A → ℝ) (g : A → ℂ) : ℂ :=
  ⟨∑ i, w i*(g i).re, ∑ i, w i*(g i).im⟩

theorem real_average (w g : I → ℝ) (positive : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) :
    (∑ i, w i*g i)^2 ≤ ∑ i, w i*g i^2 := by
  let a := ∑ i, w i*g i
  have each (i : I) : 2*a*(w i*g i) ≤ w i*g i^2 + a^2*w i := by
    linarith only [mul_nonneg (positive i) (sq_nonneg (g i-a))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.mul_sum,total] at h
  dsimp [a] at h
  linarith only [h]

theorem adaptive (w : I → ℝ) (pick : I → B) (g : B → I → ℂ) (d : ℝ)
    (positive : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (cap : ∀ b, ∑ i, w i * power (g b i) ≤ d) :
    power (avg w (fun i => g (pick i) i)) ≤ Fintype.card B * d := by
  have h := SuffixChoice.adaptive w pick (fun b i => power (g b i)) d positive
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) cap
  simp only [power, mul_add,
    Finset.sum_add_distrib] at h
  unfold power avg
  exact (add_le_add (real_average w (fun i => (g (pick i) i).re) positive total)
    (real_average w (fun i => (g (pick i) i).im) positive total)).trans h

def paired (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im

theorem paired_average (w : M → ℝ) (f : M → ℂ) :
    power (avg w f) = ∑ m, ∑ n, w m * w n * paired (f m) (f n) := by
  unfold power avg paired
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


theorem collision [DecidableEq M] (w : I → ℝ) (p : M → ℝ)
    (pick : I → B) (g : B → I → M → ℂ) (d : ℝ)
    (positive : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (pm : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hit : ∀ b m n, (∑ i, w i * paired (g b i m) (g b i n)) ≤
      d + if m = n then 1 else 0) :
    power (avg w (fun i => avg p (g (pick i) i))) ≤
      Fintype.card B * (d + ∑ m, (p m)^2) := by
  apply adaptive w pick (fun b i => avg p (g b i)) _ positive total
  intro b
  have each (m n : M) :
      ∑ i, w i * (p m * p n * paired (g b i m) (g b i n)) ≤
      p m * p n * (d + if m = n then 1 else 0) := by
    have h := mul_le_mul_of_nonneg_left (hit b m n) (mul_nonneg (pm m) (pm n))
    rw [Finset.mul_sum] at h
    simp_rw [mul_left_comm (w _) (p m*p n)]
    exact h
  have row (m : M) :
      ∑ i, ∑ n, w i * (p m * p n * paired (g b i m) (g b i n)) ≤
      p m * d + (p m)^2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun n _ => each m n)).trans ?_
    simp_rw [mul_add,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,mass,mul_one]
    simp [sq]
  simp_rw [paired_average, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => row m)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]

end PooledCost.PrefixPhase
