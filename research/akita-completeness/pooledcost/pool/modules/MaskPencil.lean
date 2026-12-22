import Pool.TwentySlots

namespace PooledCost.MaskPencil

open Polynomial LinearMap Module

variable {F : Type} [Field F]

theorem pencil {r t d : ℕ}
    (A : Fin (r+1) → Fin r → F[X]) (aff : ∀ i j, (A i j).natDegree ≤ 1)
    (Y : Fin (r+1) → Fin t → F) (n : Fin t → F[X]) (b : Fin r → F[X])
    (pencilEq : ∀ i, ∑ k, C (Y i k) * n k = ∑ j, A i j * b j)
    (full : ∀ v : Fin (r+1) → F[X], (∀ j, ∑ i, v i * A i j = 0) →
      (∀ k, ∑ i, v i * C (Y i k) = 0) → v = 0)
    (independent : ∀ u : Fin t → F[X], (∀ k, (u k).natDegree ≤ d) →
      ∑ k, u k * n k = 0 → u = 0) : d+1 ≤ r := by
  let U : (Fin (r+1) → degreeLT F (d+1)) →ₗ[F] (Fin r → F[X]) := {
    toFun := fun v j => ∑ i, (v i).val * A i j
    map_add' := by intro u v; ext j; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro c v; ext j; simp [Finset.smul_sum] }
  have small (v : degreeLT F (d+1)) : v.val.natDegree ≤ d := by
    by_cases h : v.val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp v.property))
  have fit (v : Fin (r+1) → degreeLT F (d+1)) (j : Fin r) :
      U v j ∈ degreeLT F (d+2) := by
    by_cases h : U v j = 0
    · exact h.symm ▸ (degreeLT F (d+2)).zero_mem
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt h).mp
    apply Nat.lt_succ_of_le
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    exact natDegree_mul_le.trans (Nat.add_le_add (small (v i)) (aff i j))
  let L : (Fin (r+1) → degreeLT F (d+1)) →ₗ[F] (Fin r → degreeLT F (d+2)) := {
    toFun := fun v j => ⟨U v j, fit v j⟩
    map_add' := by intro u v; funext j; apply Subtype.ext; exact congrFun (U.map_add u v) j
    map_smul' := by intro c v; funext j; apply Subtype.ext; exact congrFun (U.map_smul c v) j }
  have trivial (v) (hv : L v = 0) : v = 0 := by
    let w : Fin (r+1) → F[X] := fun i => (v i).val
    have a (j : Fin r) : ∑ i, w i * A i j = 0 := congrArg Subtype.val (congrFun hv j)
    let u : Fin t → F[X] := fun k => ∑ i, w i * C (Y i k)
    have deg (k : Fin t) : (u k).natDegree ≤ d := by
      refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
      apply natDegree_mul_le.trans
      simpa only [natDegree_C, Nat.add_zero] using small (v i)
    have eq : ∑ k, u k * n k = 0 := by
      simp only [u, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, pencilEq]
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, a, zero_mul, Finset.sum_const_zero]
    have z := full w a (fun k => congrFun (independent u deg eq) k)
    exact funext fun i => Subtype.ext (congrFun z i)
  have inj : Function.Injective L := by
    intro u v h
    apply sub_eq_zero.mp
    exact trivial _ (by rw [L.map_sub,h,sub_self])
  let _ : FiniteDimensional F (degreeLT F (d+1)) :=
    Module.Finite.equiv (degreeLTEquiv F (d+1)).symm
  let _ : FiniteDimensional F (degreeLT F (d+2)) :=
    Module.Finite.equiv (degreeLTEquiv F (d+2)).symm
  have count := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype,finrank_pi_fintype] at count
  simp only [LinearEquiv.finrank_eq (degreeLTEquiv F (d+1)),
    LinearEquiv.finrank_eq (degreeLTEquiv F (d+2)), Module.finrank_pi, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at count
  nlinarith

theorem trade (e r d : ℕ)
    (packed : d+e+r ≤ 13043) (joint : 14336 ≤ e+8*r) :
    9000+50*d ≤ 319*r := by omega

theorem exposure : 4*3^31*2^77 < (2:ℕ)^129 ∧
    2*462*((2:ℕ)^210)^3 < (4^64)^5 := by decide

end PooledCost.MaskPencil
