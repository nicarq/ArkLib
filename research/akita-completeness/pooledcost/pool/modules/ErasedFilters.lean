import Mathlib.Algebra.BigOperators.Ring.Finset
import Pool.RetryGate

namespace PooledCost.ErasedFilters

variable {I A B : Type} [DecidableEq I]

def mass (s t : Finset I) (x : ℚ) := (1-x)^t.card * x^(s\t).card

def score (s : Finset I) (x : ℚ) (f : I → Bool) :=
  ∏ i ∈ s, if f i then (1 : ℚ) else x

def count (a : Finset A) (f : A → I → Bool) (t : Finset I) :=
  (a.filter (fun u => ∀ i ∈ t, f u i = true)).card

theorem expansion (s : Finset I) (x : ℚ) (f : I → Bool) :
    score s x f = ∑ t ∈ s.powerset, mass s t x * (if ∀ i ∈ t, f i = true then 1 else 0) := by
  let h := fun i => if f i = true then 1-x else 0
  have e : score s x f = ∏ i ∈ s, (h i + x) := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp [h]
    split <;> ring
  rw [e, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [h, mass]
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.prod_const]
  split <;> simp

theorem weighted (s : Finset I) (x : ℚ) (a : Finset A) (f : A → I → Bool) :
    ∑ u ∈ a, score s x (f u) = ∑ t ∈ s.powerset, mass s t x * count a f t := by
  simp_rw [expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, Finset.sum_boole]
  rfl

theorem transfer (s : Finset I) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (a : Finset A) (b : Finset B) (f : A → I → Bool) (g : B → I → Bool)
    (bound : ∀ t ⊆ s, count a f t ≤ count b g t) :
    ∑ u ∈ a, score s x (f u) ≤ ∑ v ∈ b, score s x (g v) := by
  rw [weighted, weighted]
  apply Finset.sum_le_sum
  intro t ht
  have h : 0 ≤ mass s t x :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hx') _) (pow_nonneg hx _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound t (Finset.mem_powerset.mp ht))) h

end PooledCost.ErasedFilters
