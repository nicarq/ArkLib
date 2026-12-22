import Pool.HalvedComponent
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free

namespace PooledCost.ThreeSlots

open Polynomial Module LinearMap

variable {F : Type} [Field F]

theorem small (x : degreeLT F 128) : x.val.natDegree ≤ 127 := by
  by_cases h : x.val = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp x.property))

theorem relation (D : Fin 3 → F[X]) (hD : ∀ i, (D i).natDegree ≤ 255) :
    ∃ p : Fin 3 → F[X], (∃ i, p i ≠ 0) ∧ (∀ i, (p i).natDegree ≤ 127) ∧
      ∑ i, p i * D i = 0 := by
  let t : (Fin 3 → degreeLT F 128) →ₗ[F] F[X] := {
    toFun := fun p => ∑ i, (p i).val * D i
    map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro a p; simp [Finset.smul_sum] }
  have short (p : Fin 3 → degreeLT F 128) : t p ∈ degreeLT F 383 := by
    by_cases h : t p = 0
    · exact h.symm ▸ (degreeLT F 383).zero_mem
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt h).mp
    apply Nat.lt_succ_of_le
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact natDegree_mul_le.trans (Nat.add_le_add (small (p i)) (hD i))
  let u := t.codRestrict (degreeLT F 383) short
  let _ : FiniteDimensional F (degreeLT F 128) := Module.Finite.equiv (degreeLTEquiv F 128).symm
  let _ : FiniteDimensional F (degreeLT F 383) := Module.Finite.equiv (degreeLTEquiv F 383).symm
  have narrow : finrank F (degreeLT F 383) < finrank F (Fin 3 → degreeLT F 128) := by
    rw [finrank_pi_fintype]
    simp [LinearEquiv.finrank_eq (degreeLTEquiv F 383), LinearEquiv.finrank_eq (degreeLTEquiv F 128)]
  obtain ⟨p, hp, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (ker_ne_bot_of_finrank_lt (f := u) narrow)
  refine ⟨fun i => (p i).val, ?_, fun i => small (p i), ?_⟩
  · by_contra! h
    exact hn (funext fun i => Subtype.ext (h i))
  · exact congrArg Subtype.val (mem_ker.mp hp)

theorem weighted {I J : Type} [Fintype I] [Fintype J] (h : F[X]) (p : I → F[X])
    (d : I → J → F[X]) (w : J → F[X]) :
    (∑ i, ∑ j, h * p i * w j * d i j) =
      h * ∑ i, p i * ∑ j, w j * d i j := by
  simp only [Finset.mul_sum, mul_assoc]

theorem moved (h p : F[X]) (hh : h.natDegree ≤ 127) (hp : p.natDegree ≤ 127) :
    (h * p).natDegree ≤ 254 := natDegree_mul_le.trans (Nat.add_le_add hh hp)

theorem paired :
    ((4294967197 : ℕ)^128 + (3^219)^7 * 4294967197^12) * (2^170)^2 <
       4294967197^128 * 4294967197^12 := by decide

end PooledCost.ThreeSlots
