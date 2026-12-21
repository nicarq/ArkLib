import Statement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace FourWord.Isolated

variable {K : Type} [Field K]

def line (u : Fin 1024 → K) : Vertices K :=
  fun i => (![0, 0, u i, 0], 0)

private theorem tied (u : Fin 1024 → K) (x : Slice K) (hx : x ∈ space (line u)) :
    x.2 1 = x.2 2 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, k⟩, rfl⟩ := hy
    fin_cases k <;> simp [row, direction, turn, right, left, line, add_assoc]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

theorem no_single_part (u : Fin 1024 → K) (i : Fin 1024) (hi : u i ≠ u 0) :
    ¬ Split (space (line u)) 1 := by
  have hrow : row (line u) (i, 1) ∈ space (line u) :=
    Submodule.subset_span ⟨(i, 1), rfl⟩
  have h₁ : Active (space (line u)) (true, 1) := by
    refine ⟨_, hrow, ?_⟩
    simp [read, row, direction, turn, right, line, sub_ne_zero.mpr hi]
  have h₂ : Active (space (line u)) (true, 2) := by
    refine ⟨_, hrow, ?_⟩
    simp [read, row, direction, turn, right, line, sub_ne_zero.mpr hi]
  rintro ⟨n, hn, hn', c, hc⟩
  have : n = 1 := by omega
  subst n
  obtain ⟨x, hx, hx'⟩ := (hc 0).2 (fun p => if p.2 = 1 then 0 else 1)
  have a : x.2 1 = 0 := by simpa [read] using hx' _ (Fin.eq_zero _) h₁
  have b : x.2 2 = 1 := by simpa [read] using hx' _ (Fin.eq_zero _) h₂
  exact zero_ne_one (a.symm.trans ((tied u x hx).trans b))

theorem impossible_1 : ¬ Goal 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide
  intro g
  exact no_single_part (fun i => if i = 32 then (1 : ZMod 3) else 0) 32 (by decide)
    (g h _)

end FourWord.Isolated
