import Statement
import Mathlib.LinearAlgebra.Span.Basic

namespace PooledCost.SuffixSpan

variable {I K L X Y : Type} [Field K] [Field L] [AddCommGroup X] [AddCommGroup Y]
  [Module K X] [Module L Y]

open Submodule

theorem slice {P : Submodule K X} {a b x : X}
    (ha : a ∈ P) (hb : b ∉ P) (hx : x ∈ P) (h : x ∈ span K {a,b}) :
    x ∈ K ∙ a := by
  obtain ⟨u,v,rfl⟩ := mem_span_pair.mp h
  by_cases hv : v = 0
  · exact mem_span_singleton.mpr ⟨u, by rw [hv, zero_smul, add_zero]⟩
  exfalso
  apply hb
  have hm := P.sub_mem hx (P.smul_mem u ha)
  rw [add_sub_cancel_left] at hm
  have hi := P.smul_mem v⁻¹ hm
  rwa [inv_smul_smul₀ hv] at hi

theorem reverse {x y : X} (h : y ∈ K ∙ x) (hy : y ≠ 0) : x ∈ K ∙ y := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
  have ht : t ≠ 0 := fun ht => hy (by rw [ht, zero_smul])
  exact mem_span_singleton.mpr ⟨t⁻¹, inv_smul_smul₀ ht _⟩

theorem lower {P : Submodule K X} {a b : X} (ha : a ∈ P) (hb : b ∈ P) :
    span K {a,b} ≤ P := by
  rw [span_le]
  rintro x (rfl | h)
  · exact ha
  · exact (Set.mem_singleton_iff.mp h).symm ▸ hb

variable (f : I → X) (g : I → Y)

theorem outsideLine
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (noThree : ∀ i j k, f j ∉ K ∙ f i → g j ∉ L ∙ g i →
      f k ∈ span K {f i,f j} ∨ g k ∈ span L {g i,g j})
    {a b c d : I} (ha : f b ∉ K ∙ f a) (hb : g b ∉ L ∙ g a)
    (hc : f c ∉ span K {f a,f b}) (hd : g d ∉ span L {g a,g b}) :
    ∀ z, g z ∉ span L {g a,g b} → f z ∈ K ∙ f d := by
  let P := span K {f a,f b}
  let Q := span L {g a,g b}
  have gc : g c ∈ Q := (noThree a b c ha hb).resolve_left hc
  have hu : ∃ u, f u ∈ P ∧ g u ∈ Q ∧ g c ∉ L ∙ g u := by
    by_cases h : g c ∈ L ∙ g a
    · refine ⟨b, subset_span (by simp), subset_span (by simp), ?_⟩
      intro h'
      have hm : L ∙ g c ≤ L ∙ g a := span_le.mpr (Set.singleton_subset_iff.mpr h)
      exact hb (hm (reverse h' (hg c)))
    · exact ⟨a, subset_span (by simp), subset_span (by simp), h⟩
  obtain ⟨u,fu,gu,gu'⟩ := hu
  have fc : f c ∉ K ∙ f u := by
    intro hm
    exact hc ((span_le.mpr (Set.singleton_subset_iff.mpr fu)) hm)
  have foreign : ∀ z, g z ∉ Q → f z ∈ K ∙ f u := by
    intro z hz
    have hm : f z ∈ P := (noThree a b z ha hb).resolve_right hz
    exact slice fu hc hm ((noThree u c z fc gu').resolve_right
      (fun h => hz (lower gu gc h)))
  intro z hz
  have hs : K ∙ f u ≤ K ∙ f d :=
    span_le.mpr (Set.singleton_subset_iff.mpr (reverse (foreign d hd) (hf d)))
  exact hs (foreign z hz)

theorem twoComponents
    (hf : ∀ i, f i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (noThree : ∀ i j k, f j ∉ K ∙ f i → g j ∉ L ∙ g i →
      f k ∈ span K {f i,f j} ∨ g k ∈ span L {g i,g j})
    {a b : I} (ha : f b ∉ K ∙ f a) (hb : g b ∉ L ∙ g a) :
    (∀ i, f i ∈ span K {f a,f b}) ∨ (∀ i, g i ∈ span L {g a,g b}) ∨
    (∃ d c, ∀ i, f i ∈ K ∙ f d ∨ g i ∈ L ∙ g c) := by
  by_cases x : ∀ i, f i ∈ span K {f a,f b}
  · exact Or.inl x
  by_cases y : ∀ i, g i ∈ span L {g a,g b}
  · exact Or.inr (Or.inl y)
  obtain ⟨c,hc⟩ := not_forall.mp x
  obtain ⟨d,hd⟩ := not_forall.mp y
  have fd := (noThree a b d ha hb).resolve_right hd
  have gc := (noThree a b c ha hb).resolve_left hc
  have fc : f c ∉ K ∙ f d := fun hm =>
    hc ((span_le.mpr (Set.singleton_subset_iff.mpr fd)) hm)
  have gd : g c ∉ L ∙ g d := fun hm =>
    hd ((span_le.mpr (Set.singleton_subset_iff.mpr gc)) (reverse hm (hg c)))
  refine Or.inr (Or.inr ⟨d,c,?_⟩)
  intro i
  by_cases fi : f i ∈ span K {f a,f b}
  · by_cases gi : g i ∈ span L {g a,g b}
    · rcases noThree d c i fc gd with h | h
      · exact Or.inl (slice fd hc fi h)
      · rw [Set.pair_comm] at h
        exact Or.inr (slice gc hd gi h)
    · exact Or.inl (outsideLine f g hf hg noThree ha hb hc hd i gi)
  · exact Or.inr (outsideLine g f hg hf
      (fun i j k h t => (noThree i j k t h).symm) hb ha hd hc i fi)

end PooledCost.SuffixSpan
