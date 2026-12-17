import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Abstract finite part of the comparison with the spectral cutoff in
Akita, ePrint 2026/1983, Appendix K.1. The analytic estimates are in proof.md. -/

open Finset

namespace FilterEstimate

variable {C I : Type*} [Fintype I] [Nonempty I]

/-- The outer set has constant energy, equal coordinate second moments and
a sign reversal of every off-diagonal product. No symmetry is needed on the inner set. -/
structure Symmetry (O : Finset C) (v : C → I → ℝ) (w : ℝ) : Prop where
  energy : ∀ c ∈ O, ∑ i, v c i ^ 2 = w
  diagonal : ∀ i j, ∃ e : C ≃ C, Set.BijOn e O O ∧ ∀ c ∈ O, v (e c) i ^ 2 = v c j ^ 2
  reverse : ∀ i j, i ≠ j → ∃ e : C ≃ C, Set.BijOn e O O ∧
    ∀ c ∈ O, v (e c) i * v (e c) j = -(v c i * v c j)

variable {O A : Finset C} {v : C → I → ℝ} {w : ℝ}

theorem diagonalSum (h : Symmetry O v w) (i : I) :
    (∑ c ∈ O, v c i ^ 2) = O.card * (w / Fintype.card I) := by
  have he (j : I) : (∑ c ∈ O, v c j ^ 2) = ∑ c ∈ O, v c i ^ 2 := by
    obtain ⟨e,he,hv⟩ := h.diagonal i j
    exact sum_bij' (fun c _ ↦ e c) (fun c _ ↦ e.symm c)
      (fun _ hc ↦ he.mapsTo hc)
      (fun c hc ↦ by
        obtain ⟨z,hz,hzc⟩ := he.surjOn hc
        rw [← hzc, Equiv.symm_apply_apply]
        exact hz)
      (fun c _ ↦ e.symm_apply_apply c) (fun c _ ↦ e.apply_symm_apply c)
      (fun c hc ↦ (hv c hc).symm)
  have hsum : (∑ j, ∑ c ∈ O, v c j ^ 2) = (O.card : ℝ) * w := by
    rw [sum_comm]
    simp [sum_congr rfl h.energy, nsmul_eq_mul]
  simp_rw [he] at hsum
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hn, mul_comm]
  exact hsum

omit [Nonempty I] in
theorem crossSum (h : Symmetry O v w) (i j : I) (hij : i ≠ j) :
    ∑ c ∈ O, v c i * v c j = 0 := by
  obtain ⟨e,he,hv⟩ := h.reverse i j hij
  have hz : (∑ c ∈ O, -(v c i * v c j)) = ∑ c ∈ O, v c i * v c j := by
    apply sum_bij' (fun c _ ↦ e c) (fun c _ ↦ e.symm c)
    · exact fun _ hc ↦ he.mapsTo hc
    · intro c hc
      obtain ⟨z,hz,hzc⟩ := he.surjOn hc
      rw [← hzc, Equiv.symm_apply_apply]
      exact hz
    · exact fun c _ ↦ e.symm_apply_apply c
    · exact fun c _ ↦ e.apply_symm_apply c
    · exact fun c hc ↦ (hv c hc).symm
  rw [sum_neg_distrib] at hz
  linarith

theorem isotropy (h : Symmetry O v w) (x : I → ℝ) :
    (∑ c ∈ O, (∑ i, x i * v c i)^2) =
      O.card * (w / Fintype.card I) * ∑ i, x i ^ 2 := by
  classical
  have hp (c : C) : (∑ i, x i * v c i)^2 =
      ∑ i, ∑ j, (x i * x j) * (v c i * v c j) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  simp_rw [hp]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single i]
  · simp_rw [← sq, diagonalSum h]
    ring
  · exact fun j _ hj ↦ by rw [crossSum h i j (Ne.symm hj), mul_zero]
  · simp

theorem covariance (h : Symmetry O v w) (hAO : A ⊆ O)
    (ha : A.Nonempty) (hw : 0 ≤ w) {δ : ℝ}
    (hratio : (O.card : ℝ) ≤ (1 + δ) * A.card) (x : I → ℝ) :
    (∑ c ∈ A, (∑ i, x i * v c i)^2) / A.card ≤
      (1 + δ) * (w / Fintype.card I) * ∑ i, x i ^ 2 := by
  have hA : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  apply (div_le_iff₀ hA).mpr
  calc
    _ ≤ ∑ c ∈ O, (∑ i, x i * v c i)^2 :=
      sum_le_sum_of_subset_of_nonneg hAO fun _ _ _ ↦ sq_nonneg _
    _ = _ := isotropy h x
    _ ≤ (1+δ) * A.card * ((w / Fintype.card I) * ∑ i, x i ^ 2) := by
      rw [mul_assoc (O.card : ℝ)]
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring

#print axioms covariance

end FilterEstimate
