import Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FourWord.Orbit

variable {F : Type} [Field F]

theorem turn_add (x y : Slice F) : turn (x + y) = turn x + turn y := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [turn, left, right] <;> ring

theorem turn_smul (a : F) (x : Slice F) : turn (a • x) = a • turn x := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [turn, left, right] <;> ring

theorem turn_direction (x : Slice F) (i : Fin 4) :
    turn (direction x i) = ![direction x 1, direction x 2 + (2 : F) • x,
      direction x 3 + turn x, direction x 2] i := by
  fin_cases i <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [direction, turn, left, right] <;> ring

theorem turn_mem (s : Vertices F) {x : Slice F} (hx : x ∈ space s) : turn x ∈ space s := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨h, i⟩, rfl⟩ := hx
    have hd (k : Fin 4) : direction (s h - s 0) k ∈ space s :=
      Submodule.subset_span (Set.mem_range_self (f := row s) (h, k))
    change turn (direction (s h - s 0) i) ∈ space s
    rw [turn_direction]
    fin_cases i
    · exact hd 1
    · exact (space s).add_mem (hd 2) ((space s).smul_mem 2 (hd 0))
    · exact (space s).add_mem (hd 3) (hd 1)
    · exact hd 2
  | zero =>
    rw [show turn (0 : Slice F) = 0 by simpa using turn_smul (0 : F) (0 : Slice F)]
    exact (space s).zero_mem
  | add x y _ _ ih jh => rw [turn_add]; exact (space s).add_mem ih jh
  | smul a x _ ih => rw [turn_smul]; exact (space s).smul_mem a ih

end FourWord.Orbit
