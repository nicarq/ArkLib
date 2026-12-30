import EntropyLaw

open Finset Real
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Overflow

private theorem exact_decision {J : Type} [Fintype J] (r a b d v : J → ℤ)
    (z lo hi T : ℤ)
    (low : z < lo → ∑ j, v j ≤ T)
    (high : hi ≤ z → T < ∑ j, v j)
    (bounds : lo ≤ z → z < hi →
      ∀ j, a j * r j + b j ≤ v j ∧ v j ≤ a j * r j + d j) :
    (T < ∑ j, v j) ↔
      (lo ≤ z ∧ (hi ≤ z ∨ (∑ j, a j * r j) + ∑ j, b j > T ∨
        ((∑ j, a j * r j) + ∑ j, d j > T ∧ T < ∑ j, v j))) := by
  constructor
  · intro hit
    have hz := le_of_not_gt (fun h ↦ not_lt_of_ge (low h) hit)
    refine ⟨hz, or_iff_not_imp_left.mpr (fun h ↦ Or.inr ⟨?_, hit⟩)⟩
    rw [← sum_add_distrib]
    exact hit.trans_le (sum_le_sum (fun j _ ↦ (bounds hz (lt_of_not_ge h) j).2))
  · rintro ⟨hz, h | h | h⟩
    · exact high h
    · by_cases ht : hi ≤ z
      · exact high ht
      rw [← sum_add_distrib] at h
      exact h.trans_le (sum_le_sum (fun j _ ↦ (bounds hz (lt_of_not_ge ht) j).1))
    · exact h.2

private theorem count_and_tilt {Z Ω : Type} [Fintype Z] [Fintype Ω]
    (w : Z → Ω → ℝ) (cost count tilt : Z → Ω → ℝ) (scale : Z → ℝ)
    (hw : ∀ z i, 0 ≤ w z i) (hs : ∀ z, 0 ≤ scale z)
    (cover : ∀ z i, cost z i ≤ count z i + scale z * exp (tilt z i))
    (mgf : ∀ z, ∑ i, w z i * exp (tilt z i) ≤ ∑ i, w z i) :
    ∑ z, ∑ i, w z i * cost z i ≤
      ∑ z, ((∑ i, w z i * count z i) + scale z * ∑ i, w z i) := by
  apply sum_le_sum
  intro z _
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mgf z) (hs z)))
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  convert mul_le_mul_of_nonneg_left (cover z i) (hw z i) using 1
  ring

private def bill (pay : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, p => pay p
  | n + 1, p => (bill pay n (true :: p) + bill pay n (false :: p)) / 2

private def collected (pay : List Bool → ℝ) (cut : ℕ → List Bool → Prop) :
    ℕ → List Bool → ℝ
  | 0, p => if cut 0 p then pay p else 0
  | n + 1, p => if cut (n + 1) p then bill pay (n + 1) p else
      (collected pay cut n (true :: p) + collected pay cut n (false :: p)) / 2

private theorem first_count (pay capital : List Bool → ℝ)
    (bound : ℕ → List Bool → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ n p, bill pay n p ≤ bound n p)
    (pos : ∀ p, 0 ≤ capital p)
    (fair : ∀ p, (capital (true :: p) + capital (false :: p)) / 2 ≤ capital p)
    (n : ℕ) (p : List Bool) :
    collected pay (fun m q ↦ bound m q ≤ c * capital q) n p ≤ c * capital p := by
  induction n generalizing p with
  | zero =>
    rw [collected]
    split
    · exact (h 0 p).trans (by assumption)
    · exact mul_nonneg hc (pos p)
  | succ n ih =>
    rw [collected]
    split
    · exact (h _ _).trans (by assumption)
    · refine (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _))
        (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (fair p) hc

#print axioms exact_decision
#print axioms count_and_tilt
#print axioms first_count

end AkitaOriginal.Stock.Overflow
