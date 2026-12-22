import Pool.AnchorChunk
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Free

namespace PooledCost.TwentySlots

open Module Polynomial LinearMap

variable {F : Type} [Field F]

theorem relation {d t : ℕ} (size : d < 19 * (t + 1))
    (Z : Fin 20 → F[X]) (degree : ∀ i, (Z i).natDegree ≤ d) :
    ∃ f : Fin 20 → F[X], (∃ i, f i ≠ 0) ∧ (∀ i, (f i).natDegree ≤ t) ∧
      ∑ i, f i * Z i = 0 := by
  let U : (Fin 20 → degreeLT F (t+1)) →ₗ[F] F[X] := {
    toFun := fun p => ∑ i, (p i).val * Z i
    map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro a p; simp [Finset.smul_sum] }
  have small (v : degreeLT F (t+1)) : v.val.natDegree ≤ t := by
    by_cases h : v.val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp v.property))
  have fit (p : Fin 20 → degreeLT F (t+1)) : U p ∈ degreeLT F (t+d+1) := by
    by_cases h : U p = 0
    · exact h.symm ▸ (degreeLT F (t+d+1)).zero_mem
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt h).mp
    apply Nat.lt_succ_of_le
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact natDegree_mul_le.trans (Nat.add_le_add (small (p i)) (degree i))
  let u := U.codRestrict (degreeLT F (t+d+1)) fit
  let _ : FiniteDimensional F (degreeLT F (t+1)) :=
    Module.Finite.equiv (degreeLTEquiv F (t+1)).symm
  let _ : FiniteDimensional F (degreeLT F (t+d+1)) :=
    Module.Finite.equiv (degreeLTEquiv F (t+d+1)).symm
  have narrow : finrank F (degreeLT F (t+d+1)) < finrank F (Fin 20 → degreeLT F (t+1)) := by
    rw [finrank_pi_fintype]
    simp only [LinearEquiv.finrank_eq (degreeLTEquiv F (t+d+1)),
      LinearEquiv.finrank_eq (degreeLTEquiv F (t+1)), Module.finrank_pi, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨p, hp, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (ker_ne_bot_of_finrank_lt (f := u) narrow)
  refine ⟨fun i => (p i).val, ?_, fun i => small (p i), ?_⟩
  · by_contra! h
    exact hn (funext fun i => Subtype.ext (h i))
  · exact congrArg Subtype.val (mem_ker.mp hp)

theorem budget (d t L c : ℕ) (hd : d ≤ 2047) (ht : t = d/19) (hL : L+t = 256)
    (pivot : c ≤ 1790) (all : c+d+L ≤ 3069) :
    d < 19*(t+1) ∧ t < 128 ∧ 149 ≤ L ∧ 70000+317*c ≤ 3200*L := by omega

theorem price (joint v c m : ℚ)
    (loss : joint ≤ 9803/10^9 + 200/199/65536 + v)
    (retry : 1408296267/430000000*v ≤
      200/199*m + 9607221/3010000*(19190611/32000000*v+c))
    (covered : c ≤ 173235438/10^9*v + 16568328/10^12)
    (mean : m ≤ 919375/10^9) : joint ≤ 1234061/10^9 := by
  linarith only [loss, retry, covered, mean]

end PooledCost.TwentySlots
