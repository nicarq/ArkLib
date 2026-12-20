import Mathlib

open Finset Polynomial
open scoped Matrix

namespace AkitaCompletion

variable {Ω Z K : Type*} [Fintype Z] [Field K]

theorem slotRoots (bad : Finset Ω) (tag : Ω → Z) (entry : Ω → K)
    (decode : Function.Injective fun w => (tag w, entry w))
    (p : Z → K[X]) (d : ℕ) (degree : ∀ z, (p z).natDegree ≤ d)
    (live : ∀ w ∈ bad, p (tag w) ≠ 0)
    (zero : ∀ w ∈ bad, (p (tag w)).eval (entry w) = 0) :
    bad.card ≤ Fintype.card Z * d := by
  classical
  let out (z : Z) := (p z).roots.toFinset.image fun x => (z, x)
  have small (z : Z) : (out z).card ≤ d :=
    card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' (p z)).trans (degree z)))
  have sub : bad.image (fun w => (tag w, entry w)) ⊆ univ.biUnion out := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    refine mem_biUnion.mpr ⟨tag w, mem_univ _, mem_image.mpr ⟨entry w, ?_, rfl⟩⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (live w hw)).mpr (zero w hw))
  rw [← card_image_of_injective bad decode]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun z _ => small z)

theorem firstZero (n : ℕ) (g : ℕ → K) (start : g 0 ≠ 0) (finish : g n = 0) :
    ∃ i ∈ range n, g i ≠ 0 ∧ g (i+1) = 0 := by
  induction n with
  | zero => exact (start finish).elim
  | succ n ih =>
    by_cases h : g n = 0
    · obtain ⟨i, hi, hbad⟩ := ih h
      exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self n)), hbad⟩
    · exact ⟨n, mem_range.mpr (Nat.lt_succ_self _), h, finish⟩

theorem dependentMinor [Fintype Ω] (n d : ℕ) (tag : ℕ → Ω → Z)
    (entry : ℕ → Ω → K) (p : ℕ → Z → K[X]) (g : ℕ → Ω → K)
    (start : ∀ w, g 0 w ≠ 0)
    (decode : ∀ i < n, Function.Injective fun w => (tag i w, entry i w))
    (degree : ∀ i < n, ∀ z, (p i z).natDegree ≤ d)
    (prior : ∀ i < n, ∀ w, g i w ≠ 0 → p i (tag i w) ≠ 0)
    (step : ∀ i < n, ∀ w, g (i+1) w = (p i (tag i w)).eval (entry i w))
    (bad : Finset Ω) (zero : ∀ w ∈ bad, g n w = 0) :
    bad.card ≤ n * (Fintype.card Z * d) := by
  classical
  let loss (i : ℕ) := univ.filter fun w => g i w ≠ 0 ∧ g (i+1) w = 0
  have sub : bad ⊆ (range n).biUnion loss := by
    intro w hw
    obtain ⟨i, hi, he⟩ := firstZero n (fun i => g i w) (start w) (zero w hw)
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have bound (i : ℕ) (hi : i ∈ range n) : (loss i).card ≤ Fintype.card Z * d := by
    have lt := mem_range.mp hi
    refine slotRoots _ (tag i) (entry i) (decode i lt) (p i) d (degree i lt) ?_ ?_
    · exact fun w hw => prior i lt w (mem_filter.mp hw).2.1
    · exact fun w hw => (step i lt w).symm.trans (mem_filter.mp hw).2.2
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum bound

theorem boundedCompletions {A : Type*} [Fintype A]
    (bad : Finset Ω) (tag : Ω → Z) (digits : Ω → A)
    (determined : ∀ x ∈ bad, ∀ y ∈ bad, tag x = tag y → digits x = digits y → x = y) :
    bad.card ≤ Fintype.card Z * Fintype.card A := by
  have hi : Function.Injective (fun x : bad => (tag x, digits x)) := by
    intro x y h
    exact Subtype.ext (determined x x.property y y.property (congrArg Prod.fst h)
      (congrArg Prod.snd h))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hi

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem missingDirection (W : Submodule K V) (base e : V) (x y : K)
    (he : e ∉ W) (hx : base + x • e ∈ W) (hy : base + y • e ∈ W) : x = y := by
  by_contra h
  have hz := W.sub_mem hx hy
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hz
  have h' := W.smul_mem (x-y)⁻¹ hz
  rw [inv_smul_smul₀ (sub_ne_zero.mpr h)] at h'
  exact he h'

theorem oneExtra (L B T : Submodule K V)
    (check : ¬T ≤ L → ∃ z ∈ T, z ∉ L ⊔ B) (full : T ≤ L ⊔ B) :
    L ⊔ T = L := by
  apply sup_eq_left.mpr
  by_contra h
  obtain ⟨z, hz, outside⟩ := check h
  exact outside (full hz)

theorem preserve (L B : Submodule K V) (z : V)
    (live : z ∉ L) (clean : Disjoint (L ⊔ Submodule.span K {z}) B) :
    z ∉ L ⊔ B := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
  have hm : z ∈ L ⊔ Submodule.span K {z} :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))
  have h0 : y = 0 := by
    refine Submodule.disjoint_def.mp clean y ?_ hy
    rw [show y = z-x by rw [← hxy]; abel]
    exact Submodule.sub_mem _ hm (Submodule.mem_sup_left hx)
  rw [h0, add_zero] at hxy
  exact live (hxy ▸ hx)

theorem cyclicWitness {n : ℕ} (roots : Fin n → K) (distinct : Function.Injective roots)
    (directions : Fin n → V) (indep : LinearIndependent K directions) :
    LinearIndependent K (fun j : Fin n => ∑ i, (roots i)^j.val • directions i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp_rw [Finset.smul_sum, smul_smul] at hg
  rw [sum_comm] at hg
  simp_rw [← sum_smul] at hg
  have mv : Matrix.vandermonde roots *ᵥ g = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using
      (Fintype.linearIndependent_iff.mp indep _ hg i)
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))
  have e := Matrix.mulVec_injective_of_isUnit unit (mv.trans (Matrix.mulVec_zero _).symm)
  exact fun i => congrFun e i

end AkitaCompletion
