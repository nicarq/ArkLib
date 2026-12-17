import Residual

open Finset
namespace AkitaExterior

variable {Ω : Type*} [Fintype Ω]

theorem truncatedTail (p score : Ω → ℝ) (keep : Ω → Prop) [DecidablePred keep]
    (θ cap bound : ℝ) (hp : ∀ w, 0 ≤ p w) (ht : 0 ≤ θ)
    (mgf : (∑ w, if keep w then p w * Real.exp (θ * score w) else 0) ≤
      bound * Real.exp (θ * cap)) :
    (∑ w, if keep w ∧ cap < score w then p w else 0) ≤ bound := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (θ * cap))
  rw [sum_mul]
  refine le_trans (sum_le_sum fun w _ => ?_) mgf
  by_cases h : keep w
  · rw [ite_eq_left h]
    by_cases hh : cap < score w
    · rw [ite_eq_left ⟨h, hh⟩]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh.le ht)) (hp w)
    · simp only [hh, and_false, ite_false, zero_mul]
      exact mul_nonneg (hp w) (Real.exp_pos _).le
  · simp [h]

theorem exceptionalUnion {ι : Type*} [Fintype ι] (p : Ω → ℝ) (event : Ω → Prop)
    (bad : ι → Ω → Prop) [DecidablePred event] [∀ i, DecidablePred (bad i)]
    (hp : ∀ w, 0 ≤ p w) (cover : ∀ w, event w → ∃ i, bad i w) :
    (∑ w, if event w then p w else 0) ≤ ∑ i, ∑ w, if bad i w then p w else 0 := by
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  have h : ∀ i, 0 ≤ if bad i w then p w else 0 := fun i => by split <;> simp [hp w]
  split
  next hh =>
    obtain ⟨i, hi⟩ := cover w hh
    have hs := single_le_sum (s := univ) (f := fun i => if bad i w then p w else 0)
      (fun j _ => h j) (mem_univ i)
    simpa only [ite_eq_left hi] using hs
  next _ => exact sum_nonneg fun i _ => h i

theorem residualEvent (p r g : Ω → ℝ) (δ cap : ℝ) (hp : ∀ w, 0 ≤ p w) :
    (∑ w, if cap + δ < r w then p w else 0) ≤
      (∑ w, if cap < g w then p w else 0) +
      ∑ w, if g w + δ < r w then p w else 0 := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hw := hp w
  split_ifs <;> linarith

end AkitaExterior
