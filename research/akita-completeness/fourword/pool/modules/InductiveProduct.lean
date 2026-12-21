import Pool.InductiveQuotient
import Pool.OrbitBasis
import Pool.PlaneLabels

namespace FourWord.Inductive

open RouteA

variable {F : Type} [Field F]

theorem turn_surjective (ns : ∀ a : F, a ^ 2 ≠ 2) :
    Function.Surjective (turn (F := F)) := by
  change Function.Surjective (Orbit.T (F := F))
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  have he : (2 : F) • x + (1 : F) • Orbit.J x = 0 := by
    rw [one_smul, ← Orbit.T_sq, hx, map_zero]
  exact one_ne_zero (Orbit.pair_zero ns hn he).2

theorem full_sides (ns : ∀ a : F, a ^ 2 ≠ 2) {W : Submodule F (Slice F)}
    (ht : ∀ x ∈ W, turn x ∈ W) :
    sideProjection W false = ⊤ ↔ sideProjection W true = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro y _
    obtain ⟨v, hv⟩ := turn_surjective ns (0, y)
    have hm : v.1 ∈ sideProjection W false := by rw [h]; trivial
    obtain ⟨x, hx, he⟩ := hm
    change x.1 = v.1 at he
    refine ⟨turn x, ht x hx, ?_⟩
    change right x.1 = y
    rw [he]
    exact congrArg Prod.snd hv
  · intro h
    apply top_unique
    intro y _
    obtain ⟨v, hv⟩ := turn_surjective ns (y, 0)
    have hm : v.2 ∈ sideProjection W true := by rw [h]; trivial
    obtain ⟨x, hx, he⟩ := hm
    change x.2 = v.2 at he
    refine ⟨turn x, ht x hx, ?_⟩
    change left x.2 = y
    rw [he]
    exact congrArg Prod.fst hv

theorem full_or_product (ns : ∀ a : F, a ^ 2 ≠ 2) (s : Vertices F) :
    (∀ b, sideProjection (space s) b = ⊤) ∨
    space s = (sideProjection (space s) false).prod (sideProjection (space s) true) := by
  have ht : ∀ x ∈ space s, turn x ∈ space s := fun _ => Orbit.turn_mem s
  have iff := full_sides ns ht
  by_cases h : sideProjection (space s) false = ⊤
  · left
    rintro (_ | _)
    · exact h
    · exact iff.mp h
  right
  by_cases hz : space s = ⊥
  · rw [hz]
    symm
    apply bot_unique
    rintro x ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
    rw [Submodule.mem_bot] at ha hb ⊢
    subst a b
    exact Prod.ext ha'.symm hb'.symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  exact (Nat.add_le_add (side_bound ns _ (projection_stable ht false) h)
    (side_bound ns _ (projection_stable ht true) (mt iff.mpr h))).trans
      (Orbit.four_le_finrank ns s hz)

end FourWord.Inductive
