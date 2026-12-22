import Pool.SliceGrid
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PooledCost.WindowPivots

open Module Submodule

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]

theorem residual [FiniteDimensional K V] (S H : Submodule K V) :
    finrank K S ≤ finrank K (S.map H.mkQ) + finrank K H := by
  have rank := (H.mkQ.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ker_mkQ,
    ← finrank_map_subtype_eq, map_comap_subtype] at rank
  exact rank.symm.le.trans (Nat.add_le_add_left
    (finrank_mono (show S ⊓ H ≤ H from inf_le_right)) _)

theorem extract [Fintype I] [FiniteDimensional K V] (A : I → V) (H : Submodule K V)
    (n : ℕ) (gap : finrank K H + n ≤ finrank K (span K (Set.range A))) :
    ∃ p : Fin n → I, Function.Injective p ∧
      LinearIndependent K (fun j => H.mkQ (A (p j))) := by
  classical
  let v : I → V ⧸ H := H.mkQ ∘ A
  obtain ⟨J, f, hf, he, hi⟩ := exists_linearIndependent' K v
  let _ := Finite.of_injective f hf
  let _ := Fintype.ofFinite J
  have b := residual (span K (Set.range A)) H
  have dim := finrank_span_eq_card hi
  rw [he] at dim
  rw [map_span, ← Set.range_comp] at b
  change _ ≤ finrank K (span K (Set.range v)) + _ at b
  rw [dim] at b
  have hn : n ≤ Fintype.card J := by omega
  let c := (Fintype.equivFin J).symm ∘ Fin.castLE hn
  have hc : Function.Injective c := (Fintype.equivFin J).symm.injective.comp
    (Fin.castLE_injective hn)
  exact ⟨f ∘ c, hf.comp hc, hi.comp c hc⟩

theorem recover {n : ℕ} (a : Fin n → V) (H : Submodule K V)
    (hi : LinearIndependent K (fun j => H.mkQ (a j)))
    (x y : Fin n → K) (b : V)
    (hx : b + ∑ j, x j • a j ∈ H) (hy : b + ∑ j, y j • a j ∈ H) : x = y := by
  have zero := H.sub_mem hx hy
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at zero
  have h := (Submodule.Quotient.mk_eq_zero H).mpr zero
  rw [← H.mkQ_apply, map_sum] at h
  simp only [← sub_smul, LinearMap.map_smul] at h
  exact funext fun i => sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp hi (fun j => x j - y j) h i)

theorem count {n : ℕ} {X C : Type} [Fintype C]
    (a : Fin n → V) (H : Submodule K V)
    (hi : LinearIndependent K (fun j => H.mkQ (a j)))
    (S : Finset X) (code : X → C) (z : X → Fin n → K) (b : C → V)
    (hit : ∀ x ∈ S, b (code x) + ∑ j, z x j • a j ∈ H)
    (decode : ∀ x ∈ S, ∀ y ∈ S, code x = code y → z x = z y → x = y) :
    S.card ≤ Fintype.card C := by
  classical
  refine (Finset.card_le_card_of_injOn code (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
  intro x hx y hy eq
  refine decode x hx y hy eq (recover a H hi (z x) (z y) (b (code y)) ?_ (hit y hy))
  rw [← eq]
  exact hit x hx

end PooledCost.WindowPivots
