import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PooledCost.SuffixStar

variable {I A : Type} [Fintype I] [Fintype A]

theorem point (r : I → ℝ) (hr : ∀ i, 0 < r i) (u : ℝ) (hu : 0 < u) :
    (Fintype.card I : ℝ) + 1 ≤ (∑ i, u / r i) + (∏ i, r i) / u ^ Fintype.card I := by
  have hp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have one := Real.log_le_sub_one_of_pos (div_pos hp (pow_pos hu (Fintype.card I)))
  rw [Real.log_div hp.ne' (pow_pos hu _).ne', Real.log_pow, Real.log_prod
    (fun i _ => (hr i).ne')] at one
  have many := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (div_pos hu (hr i)))
  simp_rw [fun i => Real.log_div hu.ne' (hr i).ne', Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at many
  linarith

theorem bound (w : A → ℝ) (r : A → I → ℝ) (M : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hr : ∀ a i, 0 < r a i) (hM : 0 < M)
    (reciprocal : ∀ i, ∑ a, w a / r a i ≤ M) :
    (∑ a, w a) ^ (Fintype.card I + 1) ≤
      M ^ Fintype.card I * ∑ a, w a * ∏ i, r a i := by
  have hsum : 0 ≤ ∑ a, w a := Finset.sum_nonneg (fun a _ => hw a)
  rcases hsum.eq_or_lt with h | h
  · rw [← h, zero_pow (Nat.succ_ne_zero _)]
    exact mul_nonneg (pow_nonneg hM.le _) (Finset.sum_nonneg (fun a _ =>
      mul_nonneg (hw a) (Finset.prod_nonneg (fun i _ => (hr a i).le))))
  let u := (∑ a, w a) / M
  have hu : 0 < u := div_pos h hM
  have step (a : A) :
      w a * ((Fintype.card I : ℝ) + 1) ≤
        (∑ i, u * (w a / r a i)) + (w a * ∏ i, r a i) / u ^ Fintype.card I := by
    convert mul_le_mul_of_nonneg_left (point (r a) (hr a) u hu) (hw a) using 1
    rw [mul_add, Finset.mul_sum, ← mul_div_assoc]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have all := Finset.sum_le_sum (s := Finset.univ) (fun a _ => step a)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_comm] at all
  simp_rw [div_eq_mul_inv _ (u ^ Fintype.card I), ← Finset.sum_mul,
    ← div_eq_mul_inv] at all
  have side (i : I) : ∑ a, u * (w a / r a i) ≤ ∑ a, w a := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (reciprocal i) hu.le).trans ?_
    exact (div_mul_cancel₀ _ hM.ne').le
  have boundSide := Finset.sum_le_sum (s := Finset.univ) (fun i _ => side i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at boundSide
  have last : ∑ a, w a ≤ (∑ a, w a * ∏ i, r a i) / u ^ Fintype.card I := by
    linarith
  rw [le_div_iff₀ (pow_pos hu _), show u = (∑ a, w a) / M from rfl,
    div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hM _), mul_comm (∑ a, w a),
    ← pow_succ, mul_comm _ (M ^ Fintype.card I)] at last
  exact last

end PooledCost.SuffixStar
