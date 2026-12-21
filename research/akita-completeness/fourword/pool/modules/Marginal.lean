import Pool.ColumnWeights
import Pool.HingeBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.EquivFin

namespace FourWord.Hinge

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {k : ℕ}

theorem marginal (p : Ω → ℚ) (hp : ∑ a, p a = 1) (s : Finset ι)
    (f : (s → Ω) → ℚ) :
    (∑ z : ι → Ω, (∏ j, p (z j)) * f (fun j => z j)) =
      ∑ y : s → Ω, (∏ j, p (y j)) * f y := by
  let J := {j : ι // j ∉ s}
  have hJ : (∑ u : J → Ω, ∏ j, p (u j)) = 1 := by
    rw [← Fintype.prod_sum (fun _ : J => p)]
    simp [hp]
  let g := fun q : (s → Ω) × (J → Ω) =>
    ((∏ j, p (q.1 j)) * ∏ j, p (q.2 j)) * f q.1
  calc
    _ = ∑ q, g q := by
      refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Ω)) _ _ fun z => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ s) (fun j => p (z j))]
      unfold g
      congr 4
      exact Subsingleton.elim _ _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [g]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hJ, mul_one]

theorem subset_sum (p : Ω → ℚ) (hp : ∑ a, p a = 1) (R : ℕ → Ω → ℚ)
    (t : ℚ) (x : ι → ℕ) (s : Finset ι) (e : Fin k ≃ s) :
    (∑ z : ι → Ω, (∏ j, p (z j)) * max (∑ j ∈ s, (R (x j) (z j) - t)) 0) =
      (k : ℚ) * iid p R t (fun i => x (e i)) := by
  let f := fun y : s → Ω => max (∑ j : s, (R (x j) (y j) - t)) 0
  calc
    _ = ∑ y : s → Ω, (∏ j, p (y j)) * f y := by
      rw [← marginal p hp s f]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold f
      rw [Finset.sum_coe_sort s (fun j => R (x j) (z j) - t)]
    _ = _ := by
      rw [iid_sum]
      refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Ω)) _ _ fun y => ?_
      simp only [f, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply]
      rw [Equiv.prod_comp e (fun j => p (y j)), Equiv.sum_comp e (fun j => R (x j) (y j) - t)]

theorem weighted_iid (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (t : ℚ) (x : ι → ℕ)
    (w : ι → ℚ) (k : ℕ) (b : ℚ) (hp : ∀ a, 0 ≤ p a) (hone : ∑ a, p a = 1)
    (hR : ∀ a, Monotone fun n => R n a) (hk : 0 < k) (hn : k ≤ Fintype.card ι)
    (hb : 0 ≤ b) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ b) (hm : ∑ j, w j = k * b) :
    (∑ z : ι → Ω, (∏ j, p (z j)) * max (∑ j, w j * (R (x j) (z j) - t)) 0) ≤
      ∑ j, w j * iid p R t (fun _ : Fin k => x j) := by
  refine Weights.hinge w (fun j => iid p R t (fun _ : Fin k => x j))
    (fun (z : ι → Ω) j => R (x j) (z j) - t) (fun z => ∏ j, p (z j)) k b hk hn hb hw hm
    (fun z => Finset.prod_nonneg fun j _ => hp (z j)) ?_
  intro s hs
  let e := (Finset.equivFinOfCardEq hs).symm
  rw [subset_sum p hone R t x s e]
  refine (iid_bound p R hp hR t (fun i => x (e i))).trans_eq ?_
  rw [Equiv.sum_comp e (fun j => iid p R t (fun _ : Fin k => x j))]
  exact Finset.sum_coe_sort s (fun j => iid p R t (fun _ : Fin k => x j))

theorem weighted_comparison (p : Ω → ℚ) (R : ℕ → Ω → ℚ) (upper : ℕ → ℚ)
    (t ρ ε : ℚ) (x : ι → ℕ) (w : ι → ℚ) (k : ℕ) (b : ℚ)
    (hp : ∀ a, 0 ≤ p a) (hone : ∑ a, p a = 1) (hR : ∀ a, Monotone fun n => R n a)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hk : 0 < k) (hn : k ≤ Fintype.card ι)
    (hb : 0 ≤ b) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ b) (hm : ∑ j, w j = k * b) :
    ρ * (∑ z : ι → Ω, (∏ j, p (z j)) * max (∑ j, w j * (R (x j) (z j) - t)) 0) +
      ε * max (∑ j, w j * (upper (x j) - t)) 0 ≤
      ∑ j, w j * (ρ * iid p R t (fun _ : Fin k => x j) + ε * max (upper (x j) - t) 0) := by
  have hdet : max (∑ j, w j * (upper (x j) - t)) 0 ≤ ∑ j, w j * max (upper (x j) - t) 0 := by
    apply max_le
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw j).1
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j).1 (le_max_right _ _)
  have h := weighted_iid p R t x w k b hp hone hR hk hn hb hw hm
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ((mul_le_mul_of_nonneg_left h hρ).trans_eq ?_)
    ((mul_le_mul_of_nonneg_left hdet hε).trans_eq ?_)
  all_goals
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end FourWord.Hinge
