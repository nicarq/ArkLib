import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PaperLib.Combinatorics.Matroid.Intersection

open Module LinearMap

namespace AkitaOriginal.Stock

variable {K U W C B Z : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup C] [Module K C]
  [AddCommGroup B] [Module K B] [FiniteDimensional K U] [AddCommGroup Z] [Module K Z]

theorem correct_before_restriction (active : W →ₗ[K] U) (adjust : C →ₗ[K] U)
    (interior : U →ₗ[K] B) (fixed : U →ₗ[K] Z)
    (onto : Function.Surjective (interior.comp adjust)) :
    ∃ (s : W →ₗ[K] C) (D : Submodule K W),
      finrank K W ≤ finrank K D + finrank K (range fixed) ∧
      (∀ w, interior (active w + adjust (s w)) = 0) ∧
      ∀ w ∈ D, fixed (active w + adjust (s w)) = 0 := by
  obtain ⟨t, ht⟩ := exists_rightInverse_of_surjective _ (range_eq_top.mpr onto)
  let s := -(t.comp (interior.comp active))
  let h := active + adjust.comp s
  refine ⟨s, ker (fixed.comp h), ?_, ?_, fun _ hw => mem_ker.mp hw⟩
  · have r := (fixed.comp h).finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono (range_comp_le_range h fixed)
    omega
  · intro w
    have hw := LinearMap.congr_fun ht (interior (active w))
    change interior (adjust (t (interior (active w)))) = interior (active w) at hw
    simp [s, hw]

theorem rank_nineteen (active : W →ₗ[K] U) (adjust : C →ₗ[K] U)
    (interior : U →ₗ[K] B) (fixed : U →ₗ[K] Z)
    (onto : Function.Surjective (interior.comp adjust))
    (hW : finrank K W = 44) (hF : finrank K (range fixed) ≤ 19) :
    ∃ (s : W →ₗ[K] C) (D : Submodule K W), 25 ≤ finrank K D ∧
      ∀ w ∈ D, interior (active w + adjust (s w)) = 0 ∧
        fixed (active w + adjust (s w)) = 0 := by
  obtain ⟨s, D, h, h₁, h₂⟩ := correct_before_restriction active adjust interior fixed onto
  exact ⟨s, D, by omega, fun w hw => ⟨h₁ w, h₂ w hw⟩⟩

variable {E : Type} (plus minus : Matroid E) [plus.Finite]

theorem common_positions (n : ℕ) (h : ∀ X ⊆ plus.E, n ≤ plus.rk X + minus.rk (plus.E \ X)) :
    ∃ S ⊆ plus.E ∩ minus.E, S.ncard = n ∧ plus.Indep S ∧ minus.Indep S := by
  obtain ⟨S, hp, hm, hs⟩ := (plus.exists_common_indep_ncard_eq_iff minus n).mpr h
  exact ⟨S, Set.subset_inter hp.subset_ground hm.subset_ground, hs, hp, hm⟩

theorem two_colours (h : ∀ X ⊆ plus.E, X.ncard ≤ 2 * plus.rk X) :
    ∃ A B, plus.Indep A ∧ plus.Indep B ∧ Disjoint A B ∧ A ∪ B = plus.E := by
  obtain ⟨S, hs, he⟩ := (plus.exists_indep_iUnion_eq_ground_iff 2).mpr h
  refine ⟨S 0, S 1 \ S 0, hs 0, (hs 1).subset Set.sdiff_subset, ?_, ?_⟩
  · exact Set.disjoint_sdiff_right
  · have e : (⋃ i, S i) = S 0 ∪ S 1 := by
      ext x
      simp [Fin.exists_fin_two]
    rw [← he, e]
    exact Set.union_sdiff_self

end AkitaOriginal.Stock
