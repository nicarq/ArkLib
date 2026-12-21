import Pool.ExactSplit
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Span.Basic

namespace FourWord.Frequency

variable {F : Type} [Field F]

def pairing (v : Position → F) (x : Slice F) : F :=
  ∑ p, v p * read x p

theorem detected (s : Vertices F) (pick : Position → Prop)
    (hf : Free (space s) pick) (v : Position → F)
    (hs : ∀ p, v p ≠ 0 → pick p ∧ Active (space s) p)
    (hv : ∃ p, v p ≠ 0) : ∃ j, pairing v (row s j) ≠ 0 := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨x, hx, hx'⟩ := hf (fun i => if i = p then 1 else 0)
  by_contra! he
  have hx0 : pairing v x = 0 := by
    clear hx'
    unfold space at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact he j
    | zero => simp [pairing, read]
    | add y z _ _ hy hz =>
      have h (j : Position) : read (y + z) j = read y j + read z j := by
        simp [read]; split <;> rfl
      simp only [pairing, h, mul_add, Finset.sum_add_distrib] at *
      exact (congrArg₂ (· + ·) hy hz).trans (add_zero _)
    | smul a y _ hy =>
      have h (j : Position) : read (a • y) j = a * read y j := by
        simp [read]
      calc
        _ = a * pairing v y := by
          simp only [pairing, h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
        _ = 0 := by rw [hy, mul_zero]
  apply hp
  rw [← hx0]
  unfold pairing
  rw [Finset.sum_eq_single p]
  · simp [hx' p (hs p hp).1 (hs p hp).2]
  · intro j _ hne
    by_cases hj : v j = 0
    · simp [hj]
    · simp [hx' j (hs j hj).1 (hs j hj).2, hne]
  · simp

end FourWord.Frequency
