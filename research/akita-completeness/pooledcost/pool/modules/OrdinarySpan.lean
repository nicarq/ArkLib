import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

namespace PooledCost.OrdinarySpan

open Polynomial

variable {F I : Type} [Field F] [Fintype I]

theorem bounded (p : F[X]) (q : I → F[X]) (n : ℕ)
    (positive : 0 < n) (top : p.natDegree = n) (limits : ∀ i, (q i).natDegree ≤ n)
    (a : F[X]) (b : I → F[X]) (generate : p*a + ∑ i, q i * b i = 1)
    (t : F[X]) (bound : t.natDegree ≤ n+n) :
    ∃ x : F[X], ∃ y : I → F[X], x.natDegree ≤ n ∧ (∀ i, (y i).natDegree ≤ n) ∧
      p*x + ∑ i, q i * y i = t := by
  have size : p.natDegree ≠ 0 := by omega
  have ne : p ≠ 0 := fun h => size (by rw [h, natDegree_zero])
  let y := fun i => (t * b i) % p
  let z := fun i => (t * b i) / p
  let x := t*a + ∑ i, q i * z i
  have small (i) : (y i).natDegree ≤ n := by
    have h : (y i).natDegree < p.natDegree := natDegree_mod_lt _ size
    omega
  have represent : p*x + ∑ i, q i * y i = t := by
    calc
      p*x + ∑ i, q i * y i = p*(t*a) + ∑ i, (p*(q i * z i) + q i * y i) := by
        simp only [x, mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
      _ = p*(t*a) + ∑ i, t*(q i * b i) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hz : y i + p*z i = t * b i := EuclideanDomain.mod_add_div _ _
        calc
          _ = q i * (y i + p*z i) := by ring
          _ = _ := by rw [hz]; ring
      _ = t * (p*a + ∑ i, q i * b i) := by rw [← Finset.mul_sum]; ring
      _ = t := by rw [generate,mul_one]
  refine ⟨x,y,?_,small,represent⟩
  by_cases zero : x = 0
  · simp [zero]
  have low : (∑ i, q i * y i).natDegree ≤ n+n :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_mul_le.trans (Nat.add_le_add (limits i) (small i))
  have h : (p*x).natDegree ≤ n+n := by
    rw [eq_sub_of_add_eq represent]
    exact (natDegree_sub_le _ _).trans (max_le bound low)
  rw [natDegree_mul ne zero,top] at h
  omega

end PooledCost.OrdinarySpan
