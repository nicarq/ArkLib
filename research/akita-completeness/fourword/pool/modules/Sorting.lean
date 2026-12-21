import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Nat

namespace FourWord.Sorting

variable {k : ℕ}

theorem diagonal_max (F : (Fin k → ℕ) → ℚ)
    (hsym : ∀ (x : Fin k → ℕ) (σ : Equiv.Perm (Fin k)), F (x ∘ σ) = F x)
    (hsup : ∀ x y, F x + F y ≤ F (x ⊓ y) + F (x ⊔ y))
    (x : Fin k → ℕ) :
    ∃ w, F x ≤ F w ∧ ∀ i : Fin k, (fun _ : Fin k => w i) = w := by
  let bound := Finset.univ.sup x
  let box := Fintype.piFinset fun _ : Fin k => Finset.Iic bound
  have mem (y : Fin k → ℕ) : y ∈ box ↔ ∀ i, y i ≤ bound := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Iic]
  have hx : x ∈ box := (mem x).mpr fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨z, hz, best⟩ := box.exists_max_image F ⟨x, hx⟩
  let maxima := box.filter fun y => F z ≤ F y
  have hz' : z ∈ maxima := Finset.mem_filter.mpr ⟨hz, le_rfl⟩
  obtain ⟨w, hw, maximal⟩ := Finset.exists_maximal ⟨z, hz'⟩
  obtain ⟨hwbox, hwbest⟩ := Finset.mem_filter.mp hw
  have hwle := (mem w).mp hwbox
  have dominates (i j : Fin k) : w i ≤ w j := by
    let y := w ∘ Equiv.swap j i
    have hlo : w ⊓ y ∈ box :=
      (mem _).mpr fun a => le_trans inf_le_left (hwle a)
    have hhi : w ⊔ y ∈ box :=
      (mem _).mpr fun a => sup_le (hwle a) (hwle (Equiv.swap j i a))
    have hsame : F y = F w := hsym w _
    have hjoin : F z ≤ F (w ⊔ y) := by
      have h : F (w ⊓ y) + F z ≤ F w + F y :=
        add_le_add ((best _ hlo).trans hwbest) (hwbest.trans_eq hsame.symm)
      exact (add_le_add_iff_left _).mp (h.trans (hsup w y))
    have hle : y ≤ w :=
      le_sup_right.trans (maximal (Finset.mem_filter.mpr ⟨hhi, hjoin⟩) le_sup_left)
    simpa [y] using hle j
  exact ⟨w, (best x hx).trans hwbest, fun i => funext fun j =>
    le_antisymm (dominates i j) (dominates j i)⟩

theorem diagonal_bound (F : (Fin k → ℕ) → ℚ)
    (hsym : ∀ (x : Fin k → ℕ) (σ : Equiv.Perm (Fin k)), F (x ∘ σ) = F x)
    (hsup : ∀ x y, F x + F y ≤ F (x ⊓ y) + F (x ⊔ y))
    (x : Fin k → ℕ) :
    (k : ℚ) * F x ≤ ∑ i, F (fun _ => x i) := by
  let S := fun y : Fin k → ℕ => ∑ i, F (fun _ => y i)
  let D := fun y => (k : ℚ) * F y - S y
  have sym (y : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) : D (y ∘ σ) = D y := by
    have hs : S (y ∘ σ) = S y := Equiv.sum_comp σ (fun i => F (fun _ => y i))
    simp only [D, hs, hsym]
  have sup (y z : Fin k → ℕ) : D y + D z ≤ D (y ⊓ z) + D (y ⊔ z) := by
    have hs : S y + S z = S (y ⊓ z) + S (y ⊔ z) := by
      unfold S
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.inf_apply, Pi.sup_apply]
      rcases le_total (y i) (z i) with h | h
      · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
      · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
    unfold D
    rw [sub_add_sub_comm, sub_add_sub_comm, hs, ← mul_add, ← mul_add]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hsup y z) (Nat.cast_nonneg k)) le_rfl
  obtain ⟨w, hw, heq⟩ := diagonal_max D sym sup x
  have hzero : D w = 0 := by
    simp only [D, S, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  exact sub_nonpos.mp (hw.trans_eq hzero)

end FourWord.Sorting
