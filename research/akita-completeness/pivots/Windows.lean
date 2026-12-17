import Pivots
import Grid
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset Module
open scoped Classical

namespace AkitaPivots

variable {F I J : Type} [Field F]
    (a : I → J → F) (stage : I → ℕ)

def separated (i : I) : Prop :=
  ∃ cut : (J → F) →ₗ[F] (J → F),
    cut (a i) ∉ Submodule.span F (a '' {k | stage i ≤ stage k ∧ k ≠ i} |>.image cut)

theorem separator {i : I} (sep : separated a stage i) :
    ∃ f : Dual F (J → F), f (a i) = 1 ∧
      ∀ k, stage i ≤ stage k → k ≠ i → f (a k) = 0 := by
  obtain ⟨cut,h⟩ := sep
  obtain ⟨d,ne,ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(d (cut (a i)))⁻¹ • d.comp cut, by simp [ne], ?_⟩
  intro k hk hki
  have hz : d (cut (a k)) ∈ (⊥ : Submodule F F) := by
    rw [← ker]
    exact ⟨_, Submodule.subset_span ⟨_, ⟨k, ⟨hk,hki⟩, rfl⟩, rfl⟩, rfl⟩
  have z : d (cut (a k)) = 0 := by simpa using hz
  simp [z]

variable [Fintype I]

theorem jointDual (n : ℕ) (sep : ∀ i, stage i < n → separated a stage i)
    (y : I → F) (fixed : ∀ i, n ≤ stage i → y i = 0) :
    ∃ f : Dual F (J → F), ∀ i, f (a i) = y i := by
  have inductionStep (r d : ℕ) (total : r+d = n) :
      ∃ f : Dual F (J → F), ∀ i, r ≤ stage i → f (a i) = y i := by
    induction d generalizing r with
    | zero =>
      refine ⟨0, fun i hi => ?_⟩
      exact (fixed i (by omega)).symm
    | succ d ih =>
      obtain ⟨f,hf⟩ := ih (r+1) (by omega)
      let s := univ.filter fun i => stage i = r
      have step (i : I) (hi : i ∈ s) := separator a stage
        (i := i) (sep i (by have := (mem_filter.mp hi).2; omega))
      choose! g hg hzero using step
      let topup (i : I) := (y i - f (a i)) • g i
      refine ⟨f + ∑ i ∈ s, topup i, ?_⟩
      intro k hk
      rw [LinearMap.add_apply, LinearMap.sum_apply]
      have outside (i : I) (hi : i ∈ s) (e : i ≠ k) : topup i (a k) = 0 := by
        have e' := (mem_filter.mp hi).2
        simp [topup, hzero i hi k (by omega) (Ne.symm e)]
      by_cases member : k ∈ s
      · rw [sum_eq_single_of_mem k member outside]
        simp [topup, hg k member]
      · rw [sum_eq_zero fun i hi => outside i hi (fun e => member (e ▸ hi)), add_zero]
        have hne : stage k ≠ r := fun e => member (mem_filter.mpr ⟨mem_univ k,e⟩)
        exact hf k (by omega)
  obtain ⟨f,h⟩ := inductionStep 0 n (Nat.zero_add _)
  exact ⟨f, fun i => h i (Nat.zero_le _)⟩

variable [Fintype J]

theorem jointLift (n : ℕ) (sep : ∀ i, stage i < n → separated a stage i)
    (y : I → F) (fixed : ∀ i, n ≤ stage i → y i = 0) :
    ∃ u, images a u = y := by
  obtain ⟨f,h⟩ := jointDual a stage n sep y fixed
  refine ⟨fun j => f (Pi.single j 1), ?_⟩
  funext i
  change ∑ j, a i j * f (Pi.single j 1) = y i
  have sum : ∑ j, a i j • (Pi.single j (1 : F) : J → F) = a i := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  simpa only [map_sum, map_smul, smul_eq_mul, h] using congrArg f sum

end AkitaPivots
