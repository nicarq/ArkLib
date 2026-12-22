import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PooledCost.SixthEdge

variable {ι : Type}

theorem capped_surplus (u : Finset ι) (x : ι → ℝ) (h t : ℝ)
    (ht : 0 ≤ t) (hh : t ≤ h)
    (hx : ∀ i ∈ u, 0 ≤ x i ∧ x i ≤ h) (mass : ∑ i ∈ u, x i ≤ h + t) :
    ∑ i ∈ u with t < x i, (x i - t) ≤ h - t := by
  classical
  let s := u.filter (fun i => t < x i)
  have sub : s ⊆ u := Finset.filter_subset _ _
  change ∑ i ∈ s, (x i - t) ≤ h - t
  rcases lt_or_ge s.card 2 with hsmall | hlarge
  · have hc : s.card = 0 ∨ s.card = 1 := by omega
    rcases hc with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact sub_nonneg.mpr hh
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hiu : i ∈ u := sub (by rw [hi]; exact Finset.mem_singleton_self i)
      rw [hi, Finset.sum_singleton]
      linarith only [(hx i hiu).2]
  · have hs : ∑ i ∈ s, x i ≤ ∑ i ∈ u, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (hx i hi).1)
    have hc : (2 : ℝ) ≤ s.card := by exact_mod_cast hlarge
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith only [hs, mass, mul_le_mul_of_nonneg_right hc ht]

theorem capped_product (u : Finset ι) (x y : ι → ℝ) (h t b : ℝ)
    (ht : 0 ≤ t) (hh : t ≤ h) (hb : 0 ≤ b)
    (hx : ∀ i ∈ u, 0 ≤ x i ∧ x i ≤ h) (mass : ∑ i ∈ u, x i ≤ h + t)
    (hy : ∀ i ∈ u, 0 ≤ y i ∧ y i ≤ b) :
    ∑ i ∈ u, x i * y i ≤ t * ∑ i ∈ u, y i + (h - t) * b := by
  have e : ∑ i ∈ u, (x i - t) * y i ≤
      (∑ i ∈ u with t < x i, (x i - t)) * b := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i hi
    split
    · exact mul_le_mul_of_nonneg_left (hy i hi).2 (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy i hi).1
  have f := e.trans (mul_le_mul_of_nonneg_right (capped_surplus u x h t ht hh hx mass) hb)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at f
  linarith only [f]

theorem product_step (u : Finset ι) (x y : ι → ℝ) (h t : ℝ) (r : ℕ)
    (ht : 0 ≤ t) (hh : t ≤ h)
    (hx : ∀ i ∈ u, 0 ≤ x i ∧ x i ≤ h) (mass : ∑ i ∈ u, x i ≤ h + t)
    (hy : ∀ i ∈ u, 0 ≤ y i ∧ y i ≤ h ^ r)
    (energy : ∑ i ∈ u, y i ≤ h ^ r + t ^ r) :
    ∑ i ∈ u, x i * y i ≤ h ^ (r+1) + t ^ (r+1) := by
  have e := capped_product u x y h t (h ^ r) ht hh (pow_nonneg (ht.trans hh) r) hx mass hy
  rw [pow_succ, pow_succ]
  linarith only [e, mul_le_mul_of_nonneg_left energy ht]

theorem alternating [Fintype ι] (m w : ι → ℝ) (rot : Equiv.Perm ι)
    (hw : ∀ i, 0 ≤ w i) (stable : ∀ i, w (rot i) = w i) :
    ∑ i, w i * (m i * m (rot i)) ≤ ∑ i, w i * m i ^ 2 := by
  have h : ∑ i, 2 * (w i * (m i * m (rot i))) ≤
      ∑ i, (w i * m i ^ 2 + w (rot i) * m (rot i) ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [stable]
    linarith only [mul_nonneg (hw i) (sq_nonneg (m i - m (rot i)))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Equiv.sum_comp rot (fun i => w i * m i ^ 2)] at h
  linarith only [h]

theorem orbit_bound {J : Type} [Fintype ι] [Fintype J] [Nonempty J]
    (m w : ι → ℝ) (perm : J → Equiv.Perm ι) (C : ℝ)
    (stable : ∀ j i, m (perm j i) = m i)
    (cap : ∀ i, ∑ j, w (perm j i) ≤ Fintype.card J * C) :
    ∑ i, w i * m i ^ 2 ≤ C * ∑ i, m i ^ 2 := by
  have mass : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ mass
  calc
    _ = ∑ j : J, ∑ i, w (perm j i) * m i ^ 2 := by
      have step (j : J) : ∑ i, w (perm j i) * m i ^ 2 = ∑ i, w i * m i ^ 2 := by
        simpa only [stable j] using Equiv.sum_comp (perm j) (fun i => w i * m i ^ 2)
      simp only [step, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, Fintype.card J * C * m i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (cap i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

theorem matching_bound {J K : Type} [Fintype ι] [Fintype J] [Nonempty J] [Fintype K]
    (m : ι → ℝ) (w : K → ι → ℝ) (rot : K → Equiv.Perm ι)
    (perm : J → Equiv.Perm ι) (C : ℝ)
    (hw : ∀ k i, 0 ≤ w k i) (period : ∀ k i, w k (rot k i) = w k i)
    (stable : ∀ j i, m (perm j i) = m i)
    (cap : ∀ i, ∑ j, ∑ k, w k (perm j i) ≤ Fintype.card J * C) :
    ∑ k, ∑ i, w k i * (m i * m (rot k i)) ≤ C * ∑ i, m i ^ 2 := by
  calc
    _ ≤ ∑ k, ∑ i, w k i * m i ^ 2 :=
      Finset.sum_le_sum (fun k _ => alternating m (w k) (rot k) (hw k) (period k))
    _ = ∑ i, (∑ k, w k i) * m i ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := orbit_bound m (fun i => ∑ k, w k i) perm C stable cap

end PooledCost.SixthEdge
