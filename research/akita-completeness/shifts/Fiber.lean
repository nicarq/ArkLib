import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open Module Finset

namespace FoldWindow

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]

theorem preimageBound (f : V →ₗ[K] W) (L : Submodule K W) [FiniteDimensional K W] :
    finrank K (L.comap f) ≤ finrank K L + finrank K (LinearMap.ker f) := by
  let U := L.comap f
  let g := f.domRestrict U
  have le : LinearMap.range g ≤ L := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have sub : (LinearMap.ker g).map U.subtype ≤ LinearMap.ker f := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have rk := (Submodule.equivSubtypeMap U (LinearMap.ker g)).finrank_eq
  calc
    _ = finrank K (LinearMap.range g) + finrank K (LinearMap.ker g) :=
      g.finrank_range_add_finrank_ker.symm
    _ ≤ _ := Nat.add_le_add (Submodule.finrank_mono le) (by
      rw [rk]
      exact Submodule.finrank_mono sub)

theorem incidenceDimension (f : V →ₗ[K] W) (L : Submodule K W) [FiniteDimensional K W]
    (j w d : ℕ) (kernel : finrank K (LinearMap.ker f) ≤ j)
    (parameters : d + j < w) :
    d + finrank K (L.comap f) ≤ w - 1 + finrank K L := by
  have h := preimageBound f L
  omega

omit [FiniteDimensional K V] in
theorem rankLoss (obs : V →ₗ[K] W) (f : V →ₗ[K] K)
    (bad : LinearMap.ker obs ≤ LinearMap.ker f) :
    ∃ h : LinearMap.range obs →ₗ[K] K, ∀ x, f x = h (obs.rangeRestrict x) := by
  let e := LinearMap.quotKerEquivRange obs
  let h := (LinearMap.ker obs).liftQ f bad
  refine ⟨h.comp e.symm.toLinearMap, fun x => ?_⟩
  change f x = h (e.symm (e ((LinearMap.ker obs).mkQ x)))
  rw [e.symm_apply_apply]
  rfl

variable {A : Type*}

theorem gridSections [DecidableEq A] (m : ℕ) (ok : ℕ → ℕ → Finset A → Prop)
    (base : ∀ d s, ok 0 d s → s.card ≤ d)
    (cut : ∀ k d s, ok (k+1) d s → ∃ (i : A → Fin m), ∀ c,
      ∃ (t : Finset (Finset A)) (fee : Finset A → ℕ),
        s.filter (fun x => i x = c) ⊆ t.biUnion id ∧
        (∀ a ∈ t, ok k (fee a) a) ∧ ∑ a ∈ t, fee a ≤ d)
    (k d : ℕ) (s : Finset A) (hs : ok k d s) :
    s.card ≤ d*m^k := by
  induction k generalizing s d with
  | zero => simpa using base d s hs
  | succ k ih =>
    obtain ⟨i,hi⟩ := cut k d s hs
    calc
      s.card = ∑ c : Fin m, #{x ∈ s | i x = c} :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ ≤ ∑ _c : Fin m, d*m^k := by
        apply sum_le_sum
        intro c _
        obtain ⟨t,fee,sub,good,cost⟩ := hi c
        calc
          _ ≤ (t.biUnion id).card := card_le_card sub
          _ ≤ ∑ a ∈ t, a.card := card_biUnion_le
          _ ≤ ∑ a ∈ t, fee a*m^k := sum_le_sum fun a ha => ih _ _ (good a ha)
          _ ≤ d*m^k := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ cost
      _ = _ := by simp [pow_succ]; ring

end FoldWindow
