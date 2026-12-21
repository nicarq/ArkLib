import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace FourWord.Hinge

variable {k : ℕ} {Ω : Type*} [Fintype Ω]

theorem spread (a b lo hi t : ℚ) (hs : a + b = lo + hi) (ha : a ≤ hi) (hb : b ≤ hi) :
    max (a - t) 0 + max (b - t) 0 ≤ max (lo - t) 0 + max (hi - t) 0 := by
  rw [max_add, add_max, add_max]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [sub_add_sub_comm, hs, add_sub_add_comm]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [add_comm]
    exact add_le_add (le_max_right _ _) ((sub_le_sub_right ha t).trans (le_max_left _ _))
  · exact add_le_add (le_max_right _ _) ((sub_le_sub_right hb t).trans (le_max_left _ _))
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

def point (r : Fin k → ℕ → ℚ) (t : ℚ) (x : Fin k → ℕ) : ℚ :=
  max ((∑ i, r i (x i)) - t) 0

theorem point_symmetric (r : ℕ → ℚ) (t : ℚ) (x : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    point (fun _ => r) t (x ∘ σ) = point (fun _ => r) t x := by
  unfold point
  rw [show (∑ i, r ((x ∘ σ) i)) = ∑ i, r (x i) from Equiv.sum_comp σ (fun i => r (x i))]

theorem point_supermodular (r : Fin k → ℕ → ℚ) (hr : ∀ i, Monotone (r i))
    (t : ℚ) (x y : Fin k → ℕ) :
    point r t x + point r t y ≤ point r t (x ⊓ y) + point r t (x ⊔ y) := by
  apply spread
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (x i) (y i) with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  · exact Finset.sum_le_sum fun i _ => hr i le_sup_left
  · exact Finset.sum_le_sum fun i _ => hr i le_sup_right

def expected (p : Ω → ℚ) (r : Ω → Fin k → ℕ → ℚ) (t : ℚ) (x : Fin k → ℕ) : ℚ :=
  ∑ w, p w * point (r w) t x

theorem expected_supermodular (p : Ω → ℚ) (r : Ω → Fin k → ℕ → ℚ)
    (hp : ∀ w, 0 ≤ p w) (hr : ∀ w i, Monotone (r w i)) (t : ℚ) (x y : Fin k → ℕ) :
    expected p r t x + expected p r t y ≤
      expected p r t (x ⊓ y) + expected p r t (x ⊔ y) := by
  unfold expected
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (point_supermodular (r w) (hr w) t x y) (hp w)

def iid (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (t : ℚ) (x : Fin k → ℕ) : ℚ :=
  expected (fun w : Fin k → Ω => ∏ i, p (w i)) (fun w i n => R n (w i) / k) t x

theorem iid_eq (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (t : ℚ) (x : Fin k → ℕ) :
    iid p R t x =
      ∑ w : Fin k → Ω, (∏ i, p (w i)) * max (((∑ i, R (x i) (w i)) / k) - t) 0 := by
  simp only [iid, expected, point, div_eq_mul_inv, Finset.sum_mul]

theorem iid_symmetric (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (t : ℚ) (x : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) : iid p R t (x ∘ σ) = iid p R t x := by
  symm
  unfold iid expected point
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Ω)) _ _ fun w => ?_
  have hp := Equiv.prod_comp σ (fun i => p (w i))
  have hr := Equiv.sum_comp σ (fun i => R (x i) (w i) / (k : ℚ))
  simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply]
  rw [hp, hr]

theorem iid_supermodular (p : Ω → ℚ) (R : ℕ → Ω → ℚ)
    (hp : ∀ w, 0 ≤ p w) (hR : ∀ w, Monotone fun n => R n w) (t : ℚ) (x y : Fin k → ℕ) :
    iid p R t x + iid p R t y ≤ iid p R t (x ⊓ y) + iid p R t (x ⊔ y) := by
  apply expected_supermodular
  · exact fun w => Finset.prod_nonneg fun i _ => hp (w i)
  · exact fun w i _ _ h => div_le_div_of_nonneg_right (hR (w i) h) (Nat.cast_nonneg k)

end FourWord.Hinge
