import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Defs

namespace FourWord

-- moving/points.hpp:104-120, fourword/law.md § Physical coordinates
abbrev Side (F : Type) := Fin 4 → F
abbrev Slice (F : Type) := Side F × Side F
abbrev Vertices (F : Type) := Fin 1024 → Slice F
abbrev Position := Bool × Fin 4

variable {F : Type}

-- moving/points.hpp:109-115
def physical (a : Fin 16) (p : Position) : Fin 128 :=
  ⟨a.val + 16 * (2 * p.2.val + p.1.toNat), by
    rcases p with ⟨b, j⟩
    cases b <;> simp <;> omega⟩

-- moving/points.hpp:107-115
def extract (s : Fin 1024 → Fin 128 → F) (a : Fin 16) : Vertices F :=
  fun h => (fun j => s h (physical a (false, j)), fun j => s h (physical a (true, j)))

-- fourword/law.md § Physical coordinates
def read (x : Slice F) (p : Position) : F := if p.1 then x.2 p.2 else x.1 p.2

variable [Field F]

-- moving/points.hpp:111-115, fourword/law.md § Physical coordinates
def left (x : Side F) : Side F :=
  ![x 0 - x 3, x 1 + x 0, x 2 + x 1, x 3 + x 2]

def right (x : Side F) : Side F :=
  ![x 0 + x 1, x 1 + x 2, x 2 + x 3, x 3 - x 0]

def turn (x : Slice F) : Slice F := (left x.2, right x.1)

-- pointcost/projected_slots.md § Compress the four field directions without losing information
def direction (x : Slice F) (k : Fin 4) : Slice F :=
  ![x, turn x, turn (turn x) - (2 : F) • x,
    turn (turn (turn x)) - (3 : F) • turn x] k

-- excess/argument.md, fourword/law.md § Frequency test
def row (s : Vertices F) (p : Fin 1024 × Fin 4) : Slice F :=
  direction (s p.1 - s 0) p.2

def space (s : Vertices F) : Submodule F (Slice F) :=
  Submodule.span F (Set.range (row s))

-- fourword/law.md § Frequency test
def Active (W : Submodule F (Slice F)) (p : Position) : Prop :=
  ∃ x ∈ W, read x p ≠ 0

def Free (W : Submodule F (Slice F)) (pick : Position → Prop) : Prop :=
  ∀ t : Position → F, ∃ x ∈ W, ∀ p, pick p → Active W p → read x p = t p

-- fourword/law.md § Equal parts
def Split (W : Submodule F (Slice F)) (k : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ ∃ c : Position → Fin n,
    ∀ r : Fin n, (Finset.univ.filter fun p => c p = r).card * n = 8 ∧
      Free W (fun p => c p = r)

def Goal (k : ℕ) : Prop :=
  ∀ {K : Type} [Field K], (∀ x : K, x ^ 2 ≠ 2) → ∀ s : Vertices K, Split (space s) k

end FourWord
