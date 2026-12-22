import Pool.IndicatorAverage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.ImagePair

open Independent

variable {m n : ℕ}

theorem commute (w : Raw n) (p : Raw m) (f : Fin n → Fin m → ℚ) :
    mean w (fun j => mean p (f j)) =
    mean p (fun i => mean w (fun j => f j i)) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_left_comm _ _ _

theorem square (w : Raw n) (f : Fin n → ℚ) :
    mean w f ^ 2 ≤ mean w (fun j => f j * f j) := by
  let u := mean w f
  have h : mean w (fun j => (2 * u) * f j) ≤
      mean w (fun j => f j * f j + u^2) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg (f j - u)]) (w.nonneg j)
  rw [mean_scale, mean_add, mean_const] at h
  unfold u at h
  linarith only [h]

theorem pair (w : Raw n) (p : Raw m) (f : Fin m → Fin n → ℚ) :
    mean p (fun i => mean w (f i)) ^ 2 ≤
    mean p (fun i => mean p (fun k => mean w (fun j => f i j * f k j))) := by
  rw [commute]
  refine (square w _).trans (le_of_eq ?_)
  have h (j : Fin n) :
      mean p (fun i => f i j) * mean p (fun i => f i j) =
      mean p (fun i => mean p (fun k => f i j * f k j)) := by
    simp only [mean_scale]
    unfold mean
    simp only [Finset.sum_mul, mul_assoc]
  simp_rw [h]
  rw [commute]
  exact congrArg (mean p) (funext fun i => commute w p (fun j k => f i j * f k j))

theorem density (w : Raw n) (p : Raw m) (f : Fin m → Fin n → ℚ)
    (near : Fin m → Fin m → ℚ) {a t : ℚ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hnear : ∀ i, mean p (near i) ≤ a)
    (hf : ∀ i j, 0 ≤ f i j)
    (hpair : ∀ i k, mean w (fun j => f i j * f k j) ≤
      mean w (f i) * near i k + t^2) :
    mean p (fun i => mean w (f i)) ≤ a + t := by
  let u i := mean w (f i)
  have h {i : Fin m} :
      mean p (fun k => mean w (fun j => f i j * f k j)) ≤ a * u i + t^2 := by
    have hi : 0 ≤ mean w (f i) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (w.nonneg j) (hf i j)
    have hp : mean p (fun k => mean w (fun j => f i j * f k j)) ≤
        mean p (fun k => mean w (f i) * near i k + t^2) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpair i k) (p.nonneg k)
    rw [mean_add, mean_const, mean_scale] at hp
    unfold u
    rw [mul_comm a]
    exact hp.trans (add_le_add (mul_le_mul_of_nonneg_left (hnear i) hi) le_rfl)
  have bound : (mean p u)^2 ≤ mean p (fun i => a * u i + t^2) :=
    (pair w p f).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h (i := i)) (p.nonneg i))
  rw [mean_add, mean_const, mean_scale] at bound
  change mean p u ≤ a + t
  by_contra! bad
  have pos : 0 < mean p u + t := by linarith only [bad, ha, ht]
  linarith only [bound, mul_pos pos (sub_pos.mpr bad), mul_nonneg ha ht]

theorem weighted (w : Raw n) (p : Raw m) (f : Fin m → Fin n → ℚ)
    (near : Fin m → Fin m → ℚ) {a t l b : ℚ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hnear : ∀ i, mean p (near i) ≤ a)
    (hf : ∀ i j, 0 ≤ f i j)
    (hpair : ∀ i k, mean w (fun j => f i j * f k j) ≤
      mean w (f i) * near i k + t^2)
    (quote : Fin m → ℚ)
    (hquote : ∀ i, quote i ≤ b + l * mean w (f i)) :
    mean p quote ≤ b + l * (a + t) := by
  have h : mean p quote ≤ mean p (fun i => b + l * mean w (f i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hquote i) (p.nonneg i)
  rw [mean_add, mean_const, mean_scale] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (density w p f near ha ht hnear hf hpair) hl))

end PooledCost.ImagePair
