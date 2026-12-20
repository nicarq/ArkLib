module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AkitaPaired

open Finset

theorem binary_mean {I : Type*} (m : ℕ) (s : Finset I) (h : s.card = 2 ^ m) (f : I → ℝ) :
    2 ^ m * (∏ i ∈ s, f i) ≤ ∑ i ∈ s, f i ^ (2 ^ m) := by
  classical
  induction m generalizing s f with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨a, rfl⟩ := card_eq_one.mp h
    simp
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq (s := s) (n := 2 ^ m) (by omega)
    have hc : (s \ t).card = 2 ^ m := by rw [card_sdiff_of_subset ht]; omega
    have hsum := add_le_add (ih _ hc (fun i ↦ f i ^ 2)) (ih _ hcard (fun i ↦ f i ^ 2))
    simp only [prod_pow, ← pow_mul] at hsum
    rw [sum_sdiff ht] at hsum
    rw [← prod_sdiff ht, pow_succ, pow_succ' (n := m)]
    refine le_trans ?_ hsum
    have he := mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) m)
      (sq_nonneg ((∏ i ∈ s \ t, f i) - ∏ i ∈ t, f i))
    linarith only [he]

theorem transformed_rows {I J : Type*} (s : Finset I) (hs : s.card = 1024)
    (t : Finset J) (f : I → J → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ t, f i j ^ 1024 ≤ B) :
    ∑ j ∈ t, ∏ i ∈ s, f i j ≤ B := by
  have step (j : J) : (1024 : ℝ) * (∏ i ∈ s, f i j) ≤ ∑ i ∈ s, f i j ^ 1024 := by
    have he := binary_mean 10 s (by simpa using hs) (fun i ↦ f i j)
    rw [show (2 : ℝ) ^ 10 = 1024 by norm_num] at he
    exact he
  have hsum := sum_le_sum (s := t) fun j _ ↦ step j
  rw [← mul_sum, sum_comm] at hsum
  have hu := hsum.trans (sum_le_sum h)
  rw [sum_const, hs, nsmul_eq_mul] at hu
  norm_num at hu
  linarith only [hu]

end AkitaPaired
