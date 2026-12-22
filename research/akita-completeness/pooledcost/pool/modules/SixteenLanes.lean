import Pool.LocalStepBudget

namespace PooledCost.SixteenLanes

open Finset

theorem mixture (d w : ℕ → ℕ) (total : ℕ)
    (cost : ∑ i ∈ range 16, d i ≤ total)
    (full : w 0 ≤ d 0) (parts : ∀ i, 1 ≤ i → i ≤ 7 → w i ≤ d i + d (15-i)) :
    ∑ i ∈ range 8, w i ≤ total := by
  have h (i : ℕ) (a : 1 ≤ i) (b : i ≤ 7) := parts i a b
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  have h₄ := h 4 (by decide) (by decide)
  have h₅ := h 5 (by decide) (by decide)
  have h₆ := h 6 (by decide) (by decide)
  have h₇ := h 7 (by decide) (by decide)
  norm_num [Finset.sum_range_succ] at cost h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  omega

def target (n : ℕ) : ℕ :=
  let a := AffineMaskBudget.gain n
  let b := 540 * min 16 n
  (116001*(b + 14*a) + a*b - 1) / (a*b)

theorem total :
    (∑ j ∈ range 44, GroupedLoss.price 1456 (target (j+1)) 29 (j+1)) = 49773 := by
  decide

theorem select {I : Type} [DecidableEq I] (rows : Finset I)
    (cost : Finset I → ℕ) (scale : ℕ) (size : rows.card = 44)
    (mono : Monotone cost) (positive : 0 < scale)
    (budget : 2 * cost rows ≤ 99387 * scale) :
    ∃ S ⊆ rows, S.Nonempty ∧ 58 ≤ 100*S.card ∧
      ∀ i ∈ S, ∀ r : ℕ, scale*1456 + cost (S.erase i) ≤ r + cost S →
        scale * target S.card ≤ r := by
  apply GroupedLoss.select rows cost 1456 scale 29 target mono
  rw [size, ← mul_sum, total]
  omega

theorem extraction (n d e r : ℚ) (loss : 9100*e ≤ 59*r)
    (deleted : r ≤ 18*(3322+1024*40)) (weighted : n ≤ d+e) :
    (7*728 ≤ d + 11/30*e → 16284 + (132/86)*n ≤ 91/10*d) ∧
    (6*785 ≤ d + 11/30*e → 13364 + (132/86)*n ≤ 91/10*d) := by
  constructor <;> intro h <;> linarith only [loss, deleted, weighted, h]

theorem finalFee (joint x y : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1089228) (images : 10^9*y ≤ 2294329) :
    10^9*joint ≤ 3418203 := by
  linarith only [bound, response, images]

end PooledCost.SixteenLanes
