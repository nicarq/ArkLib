import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

namespace PooledCost.FoldedWindows

open Polynomial

variable {F : Type} [Field F] {n : ℕ}

theorem projection (V : Submodule F (Polynomial F)) (g : Polynomial F) (offset start : ℕ)
    (pivot : g.coeff offset ≠ 0) (enough : offset ≤ start)
    (endPoint : (∀ k, k < offset → g.coeff k = 0) ∨
      (∀ k, offset < k → g.coeff k = 0))
    (shifts : ∀ j : Fin n, g * X ^ (start - offset + j.val) ∈ V) (y : Fin n → F) :
    ∃ f ∈ V, ∀ i : Fin n, f.coeff (start + i.val) = y i := by
  let v := fun j : Fin n => g * X ^ (start - offset + j.val)
  let A : Matrix (Fin n) (Fin n) F := fun i j => (v j).coeff (start + i.val)
  have diag : ∀ i, A i i ≠ 0 := by
    intro i
    change (g * X ^ (start - offset + i.val)).coeff (start + i.val) ≠ 0
    rw [coeff_mul_X_pow', ite_eq_left (by omega), show start + i.val -
        (start - offset + i.val) = offset by omega]
    exact pivot
  have det : A.det = ∏ i, A i i := by
    rcases endPoint with h | h
    · apply Matrix.det_of_isLowerTriangular A
      intro i j hij
      have hi : i.val < j.val := hij
      change (g * X ^ (start - offset + j.val)).coeff (start + i.val) = 0
      rw [coeff_mul_X_pow']
      split
      · apply h
        omega
      · rfl
    · apply Matrix.det_of_isUpperTriangular
      intro i j hij
      have hi : j.val < i.val := hij
      change (g * X ^ (start - offset + j.val)).coeff (start + i.val) = 0
      rw [coeff_mul_X_pow', ite_eq_left (by omega)]
      apply h
      omega
  have u : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, det, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => diag i
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr u y
  refine ⟨∑ j, a j • v j, V.sum_mem fun j _ => V.smul_mem _ (shifts j), ?_⟩
  intro i
  simpa [Matrix.mulVec, dotProduct, A, Polynomial.finsetSum_coeff, mul_comm] using congrFun ha i

theorem interior (V : Submodule F (Polynomial F)) (g : Polynomial F) (lo start : ℕ)
    (pivot : g.coeff lo ≠ 0) (first : ∀ k, k < lo → g.coeff k = 0)
    (left : lo < 128) (degree : g.natDegree ≤ 800)
    (shifts : ∀ j, j + g.natDegree < 1920 → g * X ^ j ∈ V)
    (hs : 128 ≤ start) (he : start ≤ 1792) (y : Fin 128 → F) :
    ∃ f ∈ V, ∀ i : Fin 128, f.coeff (start + i.val) = y i := by
  by_cases h : start ≤ 960
  · apply projection V g lo start pivot (by omega) (.inl first) _ y
    intro j
    exact shifts _ (by omega)
  · have hg : g ≠ 0 := by intro h0; simp [h0] at pivot
    apply projection V g g.natDegree start (leadingCoeff_ne_zero.mpr hg) (by omega)
      (.inr fun _ hk => coeff_eq_zero_of_natDegree_lt hk) _ y
    intro j
    exact shifts _ (by omega)

end PooledCost.FoldedWindows
