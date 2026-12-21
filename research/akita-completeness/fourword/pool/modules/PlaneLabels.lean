import Pool.PlanePair

namespace FourWord.RouteA

def indices (opposite second : Bool) : Fin 4 × Fin 4 :=
  if opposite then (if second then (1, 3) else (0, 2))
  else (if second then (2, 3) else (0, 1))

def label (lo hi : Bool) (p : Position) : Fin 4 :=
  if p.1 then
    (if hi then ![2, 3, 2, 3] else ![2, 2, 3, 3]) p.2
  else
    (if lo then ![0, 1, 0, 1] else ![0, 0, 1, 1]) p.2

def groupSide (r : Fin 4) : Bool := ![false, false, true, true] r

def secondPair (r : Fin 4) : Bool := ![false, true, false, true] r

theorem size_labels : ∀ (lo hi : Bool) (r : Fin 4),
    (Finset.univ.filter fun p => label lo hi p = r).card * 4 = 8 := by
  decide

theorem positions_labels : ∀ (lo hi : Bool) (r : Fin 4) (p : Position),
    label lo hi p = r →
    let b := groupSide r
    let ij := indices (if b then hi else lo) (secondPair r)
    p = (b, ij.1) ∨ p = (b, ij.2) := by
  decide

variable {F : Type} [Field F]

def sideProjection (W : Submodule F (Slice F)) (b : Bool) : Submodule F (Side F) where
  carrier := {x | ∃ y ∈ W, (fun j => read y (b, j)) = x}
  zero_mem' := ⟨0, W.zero_mem, by funext j; cases b <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, W.add_mem hx hy, by funext j; cases b <;> rfl⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨a • x, W.smul_mem a hx, by funext j; cases b <;> rfl⟩

theorem projection_stable {W : Submodule F (Slice F)}
    (ht : ∀ x ∈ W, turn x ∈ W) (b : Bool) :
    ∀ x ∈ sideProjection W b, J x ∈ sideProjection W b := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨turn (turn x) - (2 : F) • x, W.sub_mem (ht _ (ht _ hx)) (W.smul_mem _ hx), ?_⟩
  funext i
  cases b <;> fin_cases i <;> simp [read, J, turn, left, right] <;> ring

theorem live_of_active {W : Submodule F (Slice F)} {b : Bool} {i : Fin 4}
    (h : Active W (b, i)) : Live (sideProjection W b) i := by
  obtain ⟨x, hx, hi⟩ := h
  exact ⟨fun j => read x (b, j), ⟨x, hx, rfl⟩, hi⟩

theorem free_of_pair {W : Submodule F (Slice F)} {b : Bool} {i j : Fin 4}
    {pick : Position → Prop} (h : Pair (sideProjection W b) i j)
    (hp : ∀ p, pick p → p = (b, i) ∨ p = (b, j)) : Free W pick := by
  intro t
  obtain ⟨_, ⟨x, hx, rfl⟩, hi, hj⟩ := h (t (b, i)) (t (b, j))
  refine ⟨x, hx, ?_⟩
  intro p hpick ha
  rcases hp p hpick with rfl | rfl
  · exact hi (live_of_active ha)
  · exact hj (live_of_active ha)

def Layout (P : Submodule F (Side F)) (opposite : Bool) : Prop :=
  ∀ second : Bool, Pair P (indices opposite second).1 (indices opposite second).2

theorem layout_exists {P : Submodule F (Side F)} (ns : ∀ a : F, a ^ 2 ≠ 2)
    (stable : ∀ x ∈ P, J x ∈ P) : ∃ opposite : Bool, Layout P opposite := by
  rcases split_side ns stable with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · refine ⟨true, ?_⟩
    rintro (_ | _)
    · exact h₀.pair
    · exact h₁.pair
  · refine ⟨false, ?_⟩
    rintro (_ | _)
    · exact h₀
    · exact h₁

theorem split_of_layout {W : Submodule F (Slice F)} {lo hi : Bool}
    (hlo : Layout (sideProjection W false) lo)
    (hhi : Layout (sideProjection W true) hi) : Split W 4 := by
  have h : ∀ b : Bool, Layout (sideProjection W b) (if b then hi else lo) := by
    rintro (_ | _)
    · exact hlo
    · exact hhi
  refine ⟨4, by decide, le_rfl, label lo hi, ?_⟩
  intro r
  exact ⟨size_labels lo hi r,
    free_of_pair (h (groupSide r) (secondPair r)) (positions_labels lo hi r)⟩

theorem split_of_turn {W : Submodule F (Slice F)} (ns : ∀ a : F, a ^ 2 ≠ 2)
    (ht : ∀ x ∈ W, turn x ∈ W) : Split W 4 := by
  obtain ⟨_, hlo⟩ := layout_exists ns (projection_stable ht false)
  obtain ⟨_, hhi⟩ := layout_exists ns (projection_stable ht true)
  exact split_of_layout hlo hhi

end FourWord.RouteA
