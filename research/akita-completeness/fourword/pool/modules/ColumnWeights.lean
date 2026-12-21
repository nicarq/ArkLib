import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourWord.Weights

variable {ι α : Type} [Fintype ι] [Fintype α]

theorem linear (w y : ι → ℚ) (k : ℕ) (b : ℚ)
    (hk : 0 < k) (hn : k ≤ Fintype.card ι) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ b) (hm : ∑ j, w j = k * b)
    (test : ∀ s : Finset ι, s.card = k → ∑ j ∈ s, y j ≤ 0) :
    ∑ j, w j * y j ≤ 0 := by
  classical
  obtain ⟨s, hs, best⟩ := Finset.exists_max_image
    (Finset.univ.powersetCard k : Finset (Finset ι)) (fun a => ∑ j ∈ a, y j)
    (Finset.powersetCard_nonempty.mpr (by simpa using hn))
  have hc := (Finset.mem_powersetCard.mp hs).2
  obtain ⟨i, hi, low⟩ := Finset.exists_min_image s y
    (Finset.card_pos.mp (hc.symm ▸ hk))
  have outside (j : ι) (hj : j ∉ s) : y j ≤ y i := by
    have hjs : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have h := best (insert j (s.erase i)) (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjs,
        Finset.card_erase_of_mem hi, hc, Nat.sub_add_cancel hk]⟩)
    rw [Finset.sum_insert hjs, Finset.sum_erase_eq_sub hi] at h
    linarith
  have bound : (∑ j, w j * (y j - y i)) ≤ b * ∑ j ∈ s, (y j - y i) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonpos
      (Finset.subset_univ s) fun j _ hj =>
      mul_nonpos_of_nonneg_of_nonpos (hw j).1 (sub_nonpos.mpr (outside j hj))) ?_
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hw j).2 (sub_nonneg.mpr (low j hj))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm,
    Finset.sum_const, nsmul_eq_mul, hc] at bound
  linarith [mul_nonpos_of_nonneg_of_nonpos hb (test s hc)]

theorem hinge (w c : ι → ℚ) (x : α → ι → ℚ) (p : α → ℚ) (k : ℕ) (b : ℚ)
    (hk : 0 < k) (hn : k ≤ Fintype.card ι) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ b) (hm : ∑ j, w j = k * b)
    (hp : ∀ i, 0 ≤ p i)
    (test : ∀ s : Finset ι, s.card = k →
      ∑ i, p i * max (∑ j ∈ s, x i j) 0 ≤ ∑ j ∈ s, c j) :
    ∑ i, p i * max (∑ j, w j * x i j) 0 ≤ ∑ j, w j * c j := by
  let a (i : α) := if 0 ≤ ∑ j, w j * x i j then p i else 0
  have small (i : α) (u : ℚ) : a i * u ≤ p i * max u 0 := by
    unfold a
    split
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i)
    · rw [zero_mul]
      exact mul_nonneg (hp i) (le_max_right _ _)
  have eqn (i : α) :
      p i * max (∑ j, w j * x i j) 0 = a i * ∑ j, w j * x i j := by
    unfold a
    split
    · rename_i h
      rw [max_eq_left h]
    · rename_i h
      rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero]
  let y (j : ι) := (∑ i, a i * x i j) - c j
  have ok (s : Finset ι) (hs : s.card = k) : ∑ j ∈ s, y j ≤ 0 := by
    unfold y
    rw [Finset.sum_sub_distrib, sub_nonpos, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun i _ => small i _) (test s hs)
  have h := linear w y k b hk hn hb hw hm ok
  unfold y at h
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] at h
  refine le_trans ?_ h
  simp only [eqn, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

end FourWord.Weights
