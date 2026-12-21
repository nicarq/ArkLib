import Pool.Orbit
import Mathlib.Tactic.Abel

namespace FourWord.RouteB

variable {F : Type} [Field F]

theorem read_smul (a : F) (x : Slice F) (p : Position) :
    read (a • x) p = a * read x p := by
  rcases p with ⟨b, i⟩
  cases b <;> rfl

theorem read_add (x y : Slice F) (p : Position) :
    read (x + y) p = read x p + read y p := by
  rcases p with ⟨b, i⟩
  cases b <;> rfl

theorem unit_at {W : Submodule F (Slice F)} {p : Position} (hp : Active W p) :
    ∃ x ∈ W, read x p = 1 := by
  obtain ⟨x, hx, h⟩ := hp
  refine ⟨(read x p)⁻¹ • x, W.smul_mem _ hx, ?_⟩
  rw [read_smul, inv_mul_cancel₀ h]

theorem second_mem {s : Vertices F} {x : Slice F} (hx : x ∈ space s) :
    direction x 2 ∈ space s :=
  (space s).sub_mem (Orbit.turn_mem s (Orbit.turn_mem s hx)) ((space s).smul_mem 2 hx)

theorem second_square (x : Slice F) :
    direction (direction x 2) 2 = (2 : F) • x := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [direction, turn, left, right] <;> ring

theorem second_add_smul (x y : Slice F) (a : F) :
    direction (x + a • y) 2 = direction x 2 + a • direction y 2 := by
  change turn (turn (x + a • y)) - (2 : F) • (x + a • y) =
    turn (turn x) - (2 : F) • x + a • (turn (turn y) - (2 : F) • y)
  simp only [Orbit.turn_add, Orbit.turn_smul, smul_add, smul_sub, smul_comm (2 : F) a]
  abel

theorem pivot (ns : ∀ a : F, a ^ 2 ≠ 2) {s : Vertices F} {p : Position}
    (hp : Active (space s) p) :
    ∃ y ∈ space s, read y p = 0 ∧ read (direction y 2) p ≠ 0 := by
  obtain ⟨x, hx, h1⟩ := unit_at hp
  let a := read (direction x 2) p
  refine ⟨direction x 2 + (-a) • x, (space s).add_mem (second_mem hx)
    ((space s).smul_mem _ hx), ?_, ?_⟩
  · rw [read_add, read_smul, h1, mul_one, add_neg_cancel]
  · rw [second_add_smul, second_square, read_add, read_smul, read_smul, h1, mul_one]
    intro h
    apply ns a
    rw [pow_two]
    change 2 + -a * a = 0 at h
    rw [neg_mul, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm

end FourWord.RouteB
