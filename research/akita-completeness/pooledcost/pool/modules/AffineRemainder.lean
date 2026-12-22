import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace PooledCost.AffineRemainder

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def average (w f : I → ℝ) : ℝ := ∑ i, w i * f i

def row (matrix : J → K → ℝ) (a : J → ℝ) (k : K) : ℝ := ∑ j, a j * matrix j k

theorem shift (matrix : J → K → ℝ) (a e u : J → ℝ) (v : K → ℝ)
    (err : ∀ j, |u j - ∑ k, matrix j k * v k| ≤ e j) :
    ∑ j, a j * u j ≤ ∑ k, row matrix a k * v k + ∑ j, |a j| * e j := by
  have h (j : J) : a j * u j ≤ (∑ k, a j * matrix j k * v k) + |a j| * e j := by
    have h₁ := mul_le_mul_of_nonneg_left (err j) (abs_nonneg (a j))
    rw [← abs_mul] at h₁
    have h₂ := (le_abs_self _).trans h₁
    rw [mul_sub, Finset.mul_sum] at h₂
    simp_rw [mul_assoc]
    linarith only [h₂]
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h₃
  simpa only [row, Finset.sum_mul] using h₃

theorem average_sums (w : I → ℝ) (a : J → ℝ) (f : I → J → ℝ) :
    average w (fun i => ∑ j, a j * f i j) =
      ∑ j, a j * average w (fun i => f i j) := by
  unfold average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem sixth (w t u : I → ℝ) (main mix : I → J → ℝ) (a b e g : J → ℝ)
    (matrix : J → K → ℝ) (v z y s : K → ℝ) (c h : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c)
    (maj : ∀ i, max (t i + u i / 8) 0 ^ 6 ≤
      (∑ j, a j * main i j) + (∑ j, b j * mix i j) + c * u i ^ 6)
    (first : ∀ j, |average w (fun i => main i j) - ∑ k, matrix j k * v k| ≤ e j)
    (second : ∀ j, |average w (fun i => mix i j) - ∑ k, matrix j k * z k| ≤ g j)
    (pos : ∀ k, 0 ≤ row matrix a k)
    (signed : ∀ k, v k ≤ y k) (absolute : ∀ k, |z k| ≤ s k)
    (remainder : average w (fun i => u i ^ 6) ≤ h) :
    average w (fun i => max (t i + u i / 8) 0 ^ 6) ≤
      (∑ k, row matrix a k * y k) + (∑ j, |a j| * e j) +
      ((∑ k, |row matrix b k| * s k) + (∑ j, |b j| * g j)) + c * h := by
  have h₀ := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => mul_le_mul_of_nonneg_left (maj i) (hw i)
  simp_rw [mul_add, mul_left_comm (w _) c, Finset.sum_add_distrib, ← Finset.mul_sum] at h₀
  have h₁ := shift matrix a e (fun j => average w (fun i => main i j)) v first
  have h₂ := shift matrix b g (fun j => average w (fun i => mix i j)) z second
  rw [← average_sums] at h₁ h₂
  have h₃ : (∑ k, row matrix a k * v k) ≤ ∑ k, row matrix a k * y k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (signed k) (pos k)
  have h₄ : (∑ k, row matrix b k * z k) ≤ ∑ k, |row matrix b k| * s k := by
    refine Finset.sum_le_sum fun k _ => ?_
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (absolute k) (abs_nonneg _)
  exact h₀.trans (add_le_add (add_le_add
    (h₁.trans (add_le_add_left h₃ _)) (h₂.trans (add_le_add_left h₄ _)))
    (mul_le_mul_of_nonneg_left remainder hc))

end PooledCost.AffineRemainder
