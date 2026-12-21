import Pool.TogetherRank

namespace FourWord.Together
open RouteA

variable {F : Type} [Field F]

theorem turn_surjective (ns : ∀ a : F, a ^ 2 ≠ 2) : Function.Surjective (turn (F := F)) := by
  have two : (2 : F) ≠ 0 := by
    intro h
    exact ns 0 (by rw [h]; simp)
  intro x
  refine ⟨Orbit.T (x - (2 : F)⁻¹ • Orbit.J x), ?_⟩
  change Orbit.T (Orbit.T _) = _
  rw [Orbit.T_sq, map_sub, map_smul, Orbit.J_sq, smul_sub, smul_smul,
    mul_inv_cancel₀ two, one_smul, smul_smul, inv_mul_cancel₀ two, one_smul, two_smul]
  abel

theorem full_iff {W : Submodule F (Slice F)} (ns : ∀ a : F, a ^ 2 ≠ 2)
    (ht : ∀ x ∈ W, turn x ∈ W) :
    sideProjection W false = ⊤ ↔ sideProjection W true = ⊤ := by
  rw [Submodule.eq_top_iff', Submodule.eq_top_iff']
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := turn_surjective ns (0,y)
    obtain ⟨z,hz,he⟩ := h x.1
    change z.1 = x.1 at he
    refine ⟨turn z, ht _ hz, ?_⟩
    change right z.1 = y
    rw [he]
    exact congrArg Prod.snd hx
  · intro h y
    obtain ⟨x,hx⟩ := turn_surjective ns (y,0)
    obtain ⟨z,hz,he⟩ := h x.2
    change z.2 = x.2 at he
    refine ⟨turn z, ht _ hz, ?_⟩
    change left z.2 = y
    rw [he]
    exact congrArg Prod.fst hx

theorem full_or_product (ns : ∀ a : F, a ^ 2 ≠ 2) (s : Vertices F) :
    (sideProjection (space s) false = ⊤ ∧ sideProjection (space s) true = ⊤) ∨
    space s = (sideProjection (space s) false).prod (sideProjection (space s) true) := by
  have ht : ∀ x ∈ space s, turn x ∈ space s := fun _ hx => Orbit.turn_mem s hx
  by_cases hf : sideProjection (space s) false = ⊤
  · exact Or.inl ⟨hf, (full_iff ns ht).mp hf⟩
  right
  have hle : space s ≤ (sideProjection (space s) false).prod (sideProjection (space s) true) :=
    fun x hx => Submodule.mem_prod.mpr ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  by_cases hz : space s = ⊥
  · apply le_antisymm hle
    rintro x ⟨⟨y,hy,ey⟩,⟨z,hz',ez⟩⟩
    change y.1 = x.1 at ey
    change z.2 = x.2 at ez
    rw [hz, Submodule.mem_bot] at hy hz' ⊢
    exact Prod.ext (ey.symm.trans (congrArg Prod.fst hy)) (ez.symm.trans (congrArg Prod.snd hz'))
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  have h₀ := proper_rank ns (projection_stable ht false) hf
  have h₁ := proper_rank ns (projection_stable ht true) (mt (full_iff ns ht).mpr hf)
  exact (Nat.add_le_add h₀ h₁).trans (Orbit.four_le_finrank ns s hz)

end FourWord.Together
