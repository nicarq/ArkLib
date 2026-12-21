import Pool.PivotB

namespace FourWord.RouteB

variable {F : Type} [Field F] {W : Submodule F (Slice F)} {p q r : Position}

def Compatible (W : Submodule F (Slice F)) (p q : Position) : Prop :=
  Free W (fun t => t = p ∨ t = q)

theorem Compatible.swap (h : Compatible W p q) : Compatible W q p := by
  intro t
  obtain ⟨x, hx, hxt⟩ := h t
  exact ⟨x, hx, fun u hu => hxt u hu.symm⟩

theorem inactive (hp : ¬Active W p) : Compatible W p q := by
  intro t
  by_cases hq : Active W q
  · obtain ⟨x, hx, h1⟩ := unit_at hq
    refine ⟨t q • x, W.smul_mem _ hx, ?_⟩
    rintro u (rfl | rfl) hu
    · exact (hp hu).elim
    · rw [read_smul, h1, mul_one]
  · refine ⟨0, W.zero_mem, ?_⟩
    rintro u (rfl | rfl) hu
    · exact (hp hu).elim
    · exact (hq hu).elim

theorem interpolate (hp : Active W p) {y : Slice F} (hy : y ∈ W)
    (h0 : read y p = 0) (h1 : read y q ≠ 0) : Compatible W p q := by
  intro t
  obtain ⟨x, hx, hx1⟩ := unit_at hp
  let c := (t q - t p * read x q) / read y q
  refine ⟨t p • x + c • y, W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy), ?_⟩
  rintro u (rfl | rfl) _
  · rw [read_add, read_smul, read_smul, h0, hx1, mul_zero, mul_one, add_zero]
  · rw [read_add, read_smul, read_smul]
    unfold c
    rw [div_mul_cancel₀ _ h1, add_sub_cancel]

theorem neighbor (ns : ∀ a : F, a ^ 2 ≠ 2) (s : Vertices F)
    (hn : ∀ y : Slice F, read y q = 0 → read y r = 0 → read (direction y 2) p = 0) :
    Compatible (space s) p q ∨ Compatible (space s) p r := by
  by_cases hp : Active (space s) p
  · obtain ⟨y, hy, h0, h1⟩ := pivot ns hp
    by_cases hq : read y q = 0
    · exact .inr (interpolate hp hy h0 fun hr => h1 (hn y hq hr))
    · exact .inl (interpolate hp hy h0 hq)
  · exact .inl (inactive hp)

theorem matching (ns : ∀ a : F, a ^ 2 ≠ 2) (s : Vertices F) (b : Bool) :
    (Compatible (space s) (b, 0) (b, 1) ∧ Compatible (space s) (b, 2) (b, 3)) ∨
    (Compatible (space s) (b, 0) (b, 3) ∧ Compatible (space s) (b, 2) (b, 1)) := by
  have h0 : Compatible (space s) (b, 0) (b, 1) ∨ Compatible (space s) (b, 0) (b, 3) := by
    apply neighbor ns
    intro y h1 h3
    cases b <;> simp [read, direction, turn, left, right] at h1 h3 ⊢ <;> rw [h1, h3] <;> ring
  have h2 : Compatible (space s) (b, 2) (b, 1) ∨ Compatible (space s) (b, 2) (b, 3) := by
    apply neighbor ns
    intro y h1 h3
    cases b <;> simp [read, direction, turn, left, right] at h1 h3 ⊢ <;> rw [h1, h3] <;> ring
  have h1 : Compatible (space s) (b, 1) (b, 0) ∨ Compatible (space s) (b, 1) (b, 2) := by
    apply neighbor ns
    intro y h0 h2
    cases b <;> simp [read, direction, turn, left, right] at h0 h2 ⊢ <;> rw [h0, h2] <;> ring
  have h3 : Compatible (space s) (b, 3) (b, 0) ∨ Compatible (space s) (b, 3) (b, 2) := by
    apply neighbor ns
    intro y h0 h2
    cases b <;> simp [read, direction, turn, left, right] at h0 h2 ⊢ <;> rw [h0, h2] <;> ring
  by_cases ha : Compatible (space s) (b, 0) (b, 1)
  · by_cases hb : Compatible (space s) (b, 2) (b, 3)
    · exact .inl ⟨ha, hb⟩
    · exact .inr ⟨(h3.resolve_right fun h => hb h.swap).swap, h2.resolve_right hb⟩
  · exact .inr ⟨h0.resolve_left ha, (h1.resolve_left fun h => ha h.swap).swap⟩

end FourWord.RouteB
