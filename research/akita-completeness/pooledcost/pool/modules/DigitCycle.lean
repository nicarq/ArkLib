import Pool.HalvedComponent
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free

namespace PooledCost.DigitCycle

open Polynomial Module LinearMap

variable {F : Type} [Field F]

theorem phase (r s : ℕ) (hr : 66 ≤ r) (hs : 66 ≤ s)
    (hrs : r ≤ s) (hd : s < r + 11)
    (he : (256*r-16768)%11 = (256*s-16768)%11) : r = s := by omega

theorem relation (D : (Fin 22 → degreeLT F 98) →ₗ[F] (Fin 2048 → F))
    (Z : Fin 22 → F[X]) (hZ : ∀ i, (Z i).natDegree ≤ 2047)
    (compat : ∀ f, D f = 0 → (∑ i, (f i).val * Z i).degree < ↑(2048 : ℕ) →
      (∑ i, (f i).val * Z i) = 0) :
    ∃ f, f ≠ 0 ∧ D f = 0 ∧ (∑ i, (f i).val * Z i) = 0 := by
  let A : (Fin 22 → degreeLT F 98) →ₗ[F] F[X] := {
    toFun := fun f => ∑ i, (f i).val * Z i
    map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro a f; simp [Finset.smul_sum] }
  let B : F[X] →ₗ[F] (Fin 97 → F) := {
    toFun := fun p i => p.coeff (2048+i.val)
    map_add' := by intro v w; ext i; simp
    map_smul' := by intro a f; ext i; simp }
  let u := D.prod (B.comp A)
  let _ : FiniteDimensional F (degreeLT F 98) := Module.Finite.equiv (degreeLTEquiv F 98).symm
  have narrow : finrank F ((Fin 2048 → F) × (Fin 97 → F)) <
      finrank F (Fin 22 → degreeLT F 98) := by
    rw [finrank_prod]
    simp [finrank_pi_fintype, LinearEquiv.finrank_eq (degreeLTEquiv F 98)]
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (ker_ne_bot_of_finrank_lt (f := u) narrow)
  have hD : D f = 0 := congrArg Prod.fst (mem_ker.mp hf)
  have hA : B (A f) = 0 := congrArg Prod.snd (mem_ker.mp hf)
  refine ⟨f, hn, hD, compat f hD ?_⟩
  apply (degree_lt_iff_coeff_zero (A f) 2048).mpr
  intro m hm
  by_cases h : m < 2145
  · have h' : m = 2048 + (⟨m-2048, by omega⟩ : Fin 97).val := by simp; omega
    rw [h']
    exact congrFun hA _
  apply coeff_eq_zero_of_natDegree_lt
  have short (i : Fin 22) : (f i).val.natDegree ≤ 97 := by
    by_cases hz : (f i).val = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp (f i).property))
  have size : (A f).natDegree ≤ 2144 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact natDegree_mul_le.trans (Nat.add_le_add (short i) (hZ i))
  omega

theorem moved (h f : F[X]) (hh : h.natDegree ≤ 158) (hf : f.natDegree ≤ 97) :
    (h * f).natDegree ≤ 255 := natDegree_mul_le.trans (Nat.add_le_add hh hf)

theorem pair :
    ((4294967197 : ℕ)^256 + (3^43)^119 * 4294967197^12) * (2^40)^2 <
       4294967197^256 * 4294967197^12 ∧
    ((4294967197 : ℕ)^159 + (3^99)^31 * 4294967197^8) * (2^111)^2 <
       4294967197^159 * 4294967197^8 := by decide

theorem price (joint v c m : ℚ)
    (loss : joint ≤ 9800/10^9 + 200/199/65536 + v)
    (retry : 316682331443/127142400000*v ≤
      200/199*m + 1355/602*(19190611/32000000*v+c))
    (covered : c ≤ 218015649/10^9*v + 79581322/10^12)
    (mean : m ≤ 919375/10^9) : joint ≤ 1721682/10^9 := by
  linarith only [loss, retry, covered, mean]

end PooledCost.DigitCycle
