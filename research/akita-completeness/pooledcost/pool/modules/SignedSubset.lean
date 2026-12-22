import Pool.FinitePopulation

namespace PooledCost.SignedSubset

open Finset FinitePopulation

variable {ι : Type} [DecidableEq ι]

noncomputable def touch (v : ι → ℝ) (i : ι) (x : ℝ) : ι → ℝ :=
  fun j => if j = i then x else v j

noncomputable def product (s : Finset ι) (a b : ℝ) (v : ι → ℝ) : ℝ :=
  ∏ j ∈ s, (a + b * v j)

noncomputable def price (s : Finset ι) (p δ C : ℝ) (v : ι → ℝ) : ℝ :=
  C * (product s (1-p) p v + product s (1-p) (-p) v + δ)

theorem step (s : Finset ι) (v : ι → ℝ) (i : ι) (hi : i ∈ s) (k : ℕ) (x : ℝ) :
    total (touch v i x) s (k+1) = total v (s.erase i) (k+1) + x * total v (s.erase i) k := by
  have fixed : ∀ r, total (touch v i x) (s.erase i) r = total v (s.erase i) r := by
    intro r
    unfold total
    refine sum_congr rfl fun u hu => prod_congr rfl fun j hj => ?_
    simp only [touch, ite_eq_right (mem_erase.mp ((mem_powersetCard.mp hu).1 hj)).1]
  rw [← remove _ s (k+1) i, includeOne _ s k hi, fixed (k+1), fixed k]
  simp [touch, add_comm]

theorem line (s : Finset ι) (v : ι → ℝ) (i : ι) (hi : i ∈ s) (a b x : ℝ) :
    product s a b (touch v i x) = (a+b*x) * product (s.erase i) a b v := by
  unfold product
  rw [← mul_prod_erase s _ hi]
  have same : ∀ j ∈ s.erase i, (a + b * touch v i x j) = a + b * v j :=
    fun j hj => by simp [touch, (mem_erase.mp hj).1]
  rw [prod_congr (s₁ := s.erase i) rfl same]
  simp [touch]

theorem single (s : Finset ι) (v : ι → ℝ) (i : ι) (hi : i ∈ s)
    (k : ℕ) (p δ C : ℝ) (hr : -1 ≤ v i ∧ v i ≤ 1)
    (h : ∀ x : ℝ, x = 1 ∨ x = -1 →
      |total (touch v i x) s (k+1)| ≤ price s p δ C (touch v i x)) :
    |total v s (k+1)| ≤ price s p δ C v := by
  have plus := abs_le.mp (h 1 (Or.inl rfl))
  have minus := abs_le.mp (h (-1) (Or.inr rfl))
  have eq : touch v i (v i) = v := by
    ext j
    by_cases hj : j = i
    · simp [touch,hj]
    · simp [touch,hj]
  rw [← eq]
  unfold price at plus minus ⊢
  rw [step s v i hi, line s v i hi, line s v i hi] at plus minus ⊢
  have h₁ : 0 ≤ 1 + v i := by linarith only [hr.1]
  have h₂ : 0 ≤ 1 - v i := by linarith only [hr.2]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left plus.1 h₁, mul_le_mul_of_nonneg_left minus.1 h₂]
  · nlinarith only [mul_le_mul_of_nonneg_left plus.2 h₁, mul_le_mul_of_nonneg_left minus.2 h₂]

theorem vertices (s : Finset ι) (k : ℕ) (p δ C : ℝ)
    (test : ∀ z : ι → ℝ, (∀ i ∈ s, z i = 1 ∨ z i = -1) →
      |total z s (k+1)| ≤ price s p δ C z)
    (v : ι → ℝ) (hv : ∀ i ∈ s, -1 ≤ v i ∧ v i ≤ 1) :
    |total v s (k+1)| ≤ price s p δ C v := by
  suffices proof : ∀ u : Finset ι, u ⊆ s → ∀ w : ι → ℝ,
      (∀ i ∈ s, -1 ≤ w i ∧ w i ≤ 1) → (∀ i ∈ s, i ∉ u → w i = 1 ∨ w i = -1) →
        |total w s (k+1)| ≤ price s p δ C w from
    proof s (Subset.refl s) v hv (fun _ hi h => (h hi).elim)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _ w _ hw
    exact test w fun i hi => hw i hi (notMem_empty i)
  | @insert i u hi ih =>
    intro sub w hw outside
    have his := sub (mem_insert_self i u)
    apply single s w i his k p δ C (hw i his)
    intro x hx
    apply ih (fun j hj => sub (mem_insert_of_mem hj))
    · intro j hj
      by_cases eq : j = i
      · rcases hx with rfl | rfl <;> norm_num [touch,eq]
      · simpa [touch,eq] using hw j hj
    · intro j hj hj'
      by_cases eq : j = i
      · simpa [touch,eq] using hx
      · simpa [touch,eq] using outside j hj (by simp [eq,hj'])

end PooledCost.SignedSubset
