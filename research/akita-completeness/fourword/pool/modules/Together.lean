import Pool.TogetherSides

namespace FourWord.Together
open RouteA

def bySide (p : Position) : Fin 2 := if p.1 then 1 else 0

def byPair (lo hi : Bool) (p : Position) : Fin 2 :=
  if secondPair (label lo hi p) then 1 else 0

theorem side_size : ∀ r : Fin 2, (Finset.univ.filter fun p => bySide p = r).card * 2 = 8 := by
  decide

theorem pair_size : ∀ (lo hi : Bool) (r : Fin 2),
    (Finset.univ.filter fun p => byPair lo hi p = r).card * 2 = 8 := by
  decide

theorem pair_index : ∀ (lo hi b : Bool) (r : Fin 2) (i : Fin 4),
    byPair lo hi (b, i) = r →
    let ij := indices (if b then hi else lo) (r == 1)
    i = ij.1 ∨ i = ij.2 := by
  decide

variable {F : Type} [Field F] {W : Submodule F (Slice F)}

theorem split_full (hl : sideProjection W false = ⊤) (hr : sideProjection W true = ⊤) :
    Split W 2 := by
  refine ⟨2, by decide, le_rfl, bySide, ?_⟩
  intro r
  refine ⟨side_size r, ?_⟩
  intro t
  fin_cases r
  · obtain ⟨x,hx,he⟩ := Submodule.eq_top_iff'.mp hl (fun j => t (false,j))
    refine ⟨x,hx,?_⟩
    rintro ⟨b,i⟩ hp _
    cases b
    · exact congrFun he i
    · exact (one_ne_zero hp).elim
  · obtain ⟨x,hx,he⟩ := Submodule.eq_top_iff'.mp hr (fun j => t (true,j))
    refine ⟨x,hx,?_⟩
    rintro ⟨b,i⟩ hp _
    cases b
    · exact (zero_ne_one hp).elim
    · exact congrFun he i

theorem split_product {lo hi : Bool}
    (hl : Layout (sideProjection W false) lo) (hr : Layout (sideProjection W true) hi)
    (he : W = (sideProjection W false).prod (sideProjection W true)) : Split W 2 := by
  refine ⟨2, by decide, le_rfl, byPair lo hi, ?_⟩
  intro r
  refine ⟨pair_size lo hi r, ?_⟩
  intro t
  have realize (b : Bool) : ∃ x ∈ sideProjection W b, ∀ i : Fin 4,
      byPair lo hi (b,i) = r → Active W (b,i) → x i = t (b,i) := by
    have h : Layout (sideProjection W b) (if b then hi else lo) := by
      cases b
      · exact hl
      · exact hr
    let ij := indices (if b then hi else lo) (r == 1)
    obtain ⟨x,hx,hi₁,hi₂⟩ := h (r == 1) (t (b,ij.1)) (t (b,ij.2))
    refine ⟨x,hx,?_⟩
    intro i hp ha
    rcases pair_index lo hi b r i hp with rfl | rfl
    · exact hi₁ (live_of_active ha)
    · exact hi₂ (live_of_active ha)
  obtain ⟨x,hx,ex⟩ := realize false
  obtain ⟨y,hy,ey⟩ := realize true
  refine ⟨(x,y), he.symm ▸ Submodule.mem_prod.mpr ⟨hx,hy⟩, ?_⟩
  rintro ⟨b,i⟩
  cases b
  · exact ex i
  · exact ey i

theorem bound_2 : Goal 2 := by
  intro F _ ns s
  rcases full_or_product ns s with ⟨hl,hr⟩ | hp
  · exact split_full hl hr
  have ht : ∀ x ∈ space s, turn x ∈ space s := fun _ hx => Orbit.turn_mem s hx
  obtain ⟨_,hl⟩ := layout_exists ns (projection_stable ht false)
  obtain ⟨_,hr⟩ := layout_exists ns (projection_stable ht true)
  exact split_product hl hr hp

end FourWord.Together
