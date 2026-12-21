import Pool.MatchingB

namespace FourWord.RouteB

def color (a b : Bool) (p : Position) : Fin 4 :=
  if p.1 then
    ![2, if b then 3 else 2, 3, if b then 2 else 3] p.2
  else
    ![0, if a then 1 else 0, 1, if a then 0 else 1] p.2

def endpoints (a b : Bool) : Fin 4 → Position × Position :=
  ![((false, 0), (false, if a then 3 else 1)),
    ((false, 2), (false, if a then 1 else 3)),
    ((true, 0), (true, if b then 3 else 1)),
    ((true, 2), (true, if b then 1 else 3))]

theorem balanced : ∀ (a b : Bool) (r : Fin 4),
    (Finset.univ.filter fun p => color a b p = r).card * 4 = 8 := by
  decide

theorem fiber : ∀ (a b : Bool) (r : Fin 4) (p : Position),
    color a b p = r ↔ p = (endpoints a b r).1 ∨ p = (endpoints a b r).2 := by
  decide

theorem bound_4 : Goal 4 := by
  intro F inst ns s
  have choose (side : Bool) : ∃ a : Bool,
      Compatible (space s) (side, 0) (side, if a then 3 else 1) ∧
      Compatible (space s) (side, 2) (side, if a then 1 else 3) := by
    rcases matching ns s side with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨a, ha, ha'⟩ := choose false
  obtain ⟨b, hb, hb'⟩ := choose true
  refine ⟨4, by decide, le_rfl, color a b, fun r => ⟨balanced a b r, ?_⟩⟩
  have h : Compatible (space s) (endpoints a b r).1 (endpoints a b r).2 := by
    fin_cases r
    · exact ha
    · exact ha'
    · exact hb
    · exact hb'
  intro t
  obtain ⟨x, hx, hxt⟩ := h t
  exact ⟨x, hx, fun p hp => hxt p ((fiber a b r p).mp hp)⟩

end FourWord.RouteB
