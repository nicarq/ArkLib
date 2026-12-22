import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace PooledCost.ProjectedSuffix

open Module

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem count (x : I → V) (z : ℕ → I → K) (N : ℕ) (A : Finset K) (S : Finset I)
    (ha : 0 < A.card)
    (hz : ∀ i ∈ S, ∀ t < N, z t i ∈ A)
    (separate : ∀ i ∈ S, ∀ j ∈ S, (∀ t < N, z t i = z t j) → i = j)
    (step : ∀ t < N, ∀ i ∈ S, ∃ L : V →ₗ[K] K, ∀ j ∈ S,
      (∀ u < t, z u j = z u i) → L (x j - x i) = z t j - z t i) :
    S.card ≤ A.card ^ finrank K V := by
  classical
  have aux (n t : ℕ) (ht : t + n = N) (T : Finset I) (hT : T ⊆ S)
      (hcommon : ∀ i ∈ T, ∀ j ∈ T, ∀ u < t, z u i = z u j)
      (U : Submodule K V) (hU : ∀ i ∈ T, ∀ j ∈ T, x i - x j ∈ U) :
      T.card ≤ A.card ^ finrank K U := by
    induction n generalizing t T U with
    | zero =>
        rw [Nat.add_zero] at ht
        subst t
        apply le_trans _ (Nat.one_le_pow _ _ ha)
        exact Finset.card_le_one.mpr fun i hi j hj =>
          separate i (hT hi) j (hT hj) (hcommon i hi j hj)
    | succ n ih =>
        have htn : t < N := by omega
        have hnext : (t + 1) + n = N := by omega
        by_cases flat : ∀ i ∈ T, ∀ j ∈ T, z t i = z t j
        · refine ih (t + 1) hnext T hT ?_ U hU
          intro i hi j hj u hu
          rcases Nat.lt_succ_iff.mp hu |>.lt_or_eq with lt | eq
          · exact hcommon i hi j hj u lt
          · subst u
            exact flat i hi j hj
        push Not at flat
        obtain ⟨i, hi, j, hj, diff⟩ := flat
        obtain ⟨L, hL⟩ := step t htn i (hT hi)
        have linear (a : I) (ha' : a ∈ T) : L (x a - x i) = z t a - z t i :=
          hL a (hT ha') (hcommon a ha' i hi)
        let W := U ⊓ LinearMap.ker L
        have strict : W < U := by
          apply lt_of_le_of_ne inf_le_left
          intro eq
          change W = U at eq
          have h : x j - x i ∈ W := by
            rw [eq]
            exact hU j hj i hi
          exact diff (sub_eq_zero.mp ((linear j hj).symm.trans h.2)).symm
        have rank := Submodule.finrank_lt_finrank_of_lt strict
        have all (a : K) : (T.filter (fun k => z t k = a)).card ≤
            A.card ^ finrank K W := by
          refine ih (t + 1) hnext _ (fun k hk => hT (Finset.mem_filter.mp hk).1) ?_ W ?_
          · intro b hb c hc u hu
            obtain ⟨tb, eb⟩ := Finset.mem_filter.mp hb
            obtain ⟨tc, ec⟩ := Finset.mem_filter.mp hc
            rcases Nat.lt_succ_iff.mp hu |>.lt_or_eq with lt | eq
            · exact hcommon b tb c tc u lt
            · subst u
              exact eb.trans ec.symm
          · intro b hb c hc
            obtain ⟨tb, eb⟩ := Finset.mem_filter.mp hb
            obtain ⟨tc, ec⟩ := Finset.mem_filter.mp hc
            refine ⟨hU b tb c tc, LinearMap.mem_ker.mpr ?_⟩
            rw [← sub_sub_sub_cancel_right (x b) (x c) (x i), map_sub, linear b tb,
              linear c tc, eb, ec, sub_self]
        have maps : Set.MapsTo (z t) (↑T) (↑A) := fun k hk => hz k (hT hk) t htn
        rw [Finset.card_eq_sum_card_fiberwise maps]
        refine le_trans (Finset.sum_le_sum (fun a _ => all a)) ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right ha rank
  rw [← finrank_top K V]
  exact aux N 0 (Nat.zero_add N) S (by rfl) (by simp) ⊤ (by simp)

end PooledCost.ProjectedSuffix
