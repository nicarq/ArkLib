import Pool.InductiveProduct

namespace FourWord.Inductive

open RouteA

variable {F : Type} [Field F] {W : Submodule F (Slice F)}

def sideLabel (p : Position) : Fin 2 := if p.1 then 1 else 0

theorem split_full (full : ∀ b, sideProjection W b = ⊤) : Split W 3 := by
  refine ⟨2, by decide, by decide, sideLabel, ?_⟩
  intro r
  constructor
  · fin_cases r <;> decide
  intro t
  let b := decide (r = 1)
  have hm : (fun j => t (b, j)) ∈ sideProjection W b := by rw [full]; trivial
  obtain ⟨x, hx, he⟩ := hm
  refine ⟨x, hx, ?_⟩
  rintro ⟨c, j⟩ hc _
  have hcb : c = b := by
    unfold b
    rw [← hc]
    cases c <;> rfl
  subst c
  exact congrFun he j

def merged (lo hi : Bool) (p : Position) : Fin 2 := ![0, 1, 0, 1] (label lo hi p)

theorem merged_size : ∀ (lo hi : Bool) (r : Fin 2),
    (Finset.univ.filter fun p => merged lo hi p = r).card * 2 = 8 := by
  decide

theorem merged_pair : ∀ (lo hi b : Bool) (r : Fin 2) (j : Fin 4),
    merged lo hi (b, j) = r →
    let ij := indices (if b then hi else lo) (decide (r = 1))
    j = ij.1 ∨ j = ij.2 := by
  decide

theorem split_product (eq : W = (sideProjection W false).prod (sideProjection W true))
    {lo hi : Bool} (hlo : Layout (sideProjection W false) lo)
    (hhi : Layout (sideProjection W true) hi) : Split W 3 := by
  refine ⟨2, by decide, by decide, merged lo hi, ?_⟩
  intro r
  refine ⟨merged_size lo hi r, ?_⟩
  intro t
  have realize (b : Bool) : ∃ v ∈ sideProjection W b, ∀ j, merged lo hi (b, j) = r →
      Active W (b, j) → v j = t (b, j) := by
    have layout : Layout (sideProjection W b) (if b then hi else lo) := by
      cases b
      · exact hlo
      · exact hhi
    let ij := indices (if b then hi else lo) (decide (r = 1))
    obtain ⟨v, hv, h₁, h₂⟩ := layout (decide (r = 1)) (t (b, ij.1)) (t (b, ij.2))
    refine ⟨v, hv, ?_⟩
    intro j hj ha
    rcases merged_pair lo hi b r j hj with rfl | rfl
    · exact h₁ (live_of_active ha)
    · exact h₂ (live_of_active ha)
  obtain ⟨x, hx, hr⟩ := realize false
  obtain ⟨y, hy, hs⟩ := realize true
  have hm : (x, y) ∈ W := eq.symm ▸ (show (x, y) ∈
      (sideProjection W false).prod (sideProjection W true) from ⟨hx, hy⟩)
  refine ⟨(x, y), hm, ?_⟩
  rintro ⟨(_ | _), j⟩
  · exact hr j
  · exact hs j

theorem bound_3 : Goal 3 := by
  intro K _ ns s
  rcases full_or_product ns s with h | h
  · exact split_full h
  have ht : ∀ x ∈ space s, turn x ∈ space s := fun _ => Orbit.turn_mem s
  obtain ⟨_, hlo⟩ := layout_exists ns (projection_stable ht false)
  obtain ⟨_, hhi⟩ := layout_exists ns (projection_stable ht true)
  exact split_product h hlo hhi

end FourWord.Inductive
