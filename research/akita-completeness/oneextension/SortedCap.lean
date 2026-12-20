module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace AkitaOpening

open Finset

noncomputable def comparison (k i j : ℕ) : ℝ :=
  if i < k then if j < k then (k : ℝ)⁻¹ else 0
  else if i = j then 1 else 0

theorem comparison_symm (k i j : ℕ) : comparison k i j = comparison k j i := by
  unfold comparison
  split_ifs <;> first | rfl | omega

theorem row_comparison {k i t : ℕ} (f : ℕ → ℝ) (hi : i < t)
    (htotal : ∑ j ∈ range t, f j ≤ 1)
    (hcap : ∀ j < t, f j ≤ (k : ℝ)⁻¹) :
    ∑ j ∈ range t, f j ≤ ∑ j ∈ range t, comparison k i j := by
  by_cases ht : t ≤ k
  · refine sum_le_sum fun j hj ↦ ?_
    have hjt := mem_range.mp hj
    simpa [comparison, hi.trans_le ht, hjt.trans_le ht] using hcap j hjt
  refine htotal.trans (le_of_eq ?_)
  by_cases h : i < k
  · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt h))
    have heq : (range t).filter (fun j ↦ j < k) = range k := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    simp only [comparison, h, ite_true, ← sum_filter, heq, sum_const,
      card_range, nsmul_eq_mul, mul_inv_cancel₀ hk]
  · simp [comparison, h, hi]

theorem rectangles {k n : ℕ} {T : ℕ → ℕ → ℝ}
    (hrow : ∀ i < n, ∀ m ≤ n, ∑ j ∈ range m, T i j ≤ 1)
    (hcol : ∀ j < n, ∀ m ≤ n, ∑ i ∈ range m, T i j ≤ 1)
    (hcap : ∀ i < n, ∀ j < n, T i j ≤ (k : ℝ)⁻¹)
    (s t : ℕ) (hs : s ≤ n) (ht : t ≤ n) :
    ∑ i ∈ range s, ∑ j ∈ range t, T i j ≤
      ∑ i ∈ range s, ∑ j ∈ range t, comparison k i j := by
  rcases le_total s t with h | h
  · refine sum_le_sum fun i hi ↦ ?_
    have his := mem_range.mp hi
    have hin := his.trans_le hs
    exact row_comparison (T i) (his.trans_le h) (hrow i hin t ht)
      (fun j hj ↦ hcap i hin j (hj.trans_le ht))
  rw [sum_comm, sum_comm (s := range s) (t := range t)]
  refine sum_le_sum fun j hj ↦ ?_
  have hjt := mem_range.mp hj
  have hjn := hjt.trans_le ht
  simp_rw [comparison_symm k _ j]
  exact row_comparison (fun i ↦ T i j) (hjt.trans_le h) (hcol j hjn s hs)
    (fun i hi ↦ hcap i (hi.trans_le hs) j hjn)

theorem sorted_comparison {k n : ℕ} {T : ℕ → ℕ → ℝ} {u v : ℕ → ℝ}
    (hrow : ∀ i < n, ∀ m ≤ n, ∑ j ∈ range m, T i j ≤ 1)
    (hcol : ∀ j < n, ∀ m ≤ n, ∑ i ∈ range m, T i j ≤ 1)
    (hcap : ∀ i < n, ∀ j < n, T i j ≤ (k : ℝ)⁻¹)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : Antitone u) (hv' : Antitone v) :
    ∑ i ∈ range n, (∑ j ∈ range n, T i j * v j) * u i ≤
      ∑ i ∈ range n, (∑ j ∈ range n, comparison k i j * v j) * u i := by
  refine sum_mul_le_sum_mul_of_sum_range_le ?_ hu (hu'.antitoneOn _)
  intro s hs
  rw [sum_comm, sum_comm (s := range s) (t := range n)]
  simp_rw [← sum_mul]
  refine sum_mul_le_sum_mul_of_sum_range_le ?_ hv (hv'.antitoneOn _)
  intro t ht
  rw [sum_comm, sum_comm (s := range t) (t := range s)]
  exact rectangles hrow hcol hcap s t hs ht

end AkitaOpening
