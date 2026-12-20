import Mathlib

open Finset

namespace AkitaMiddle

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def AffineSites (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) i, F x = (1-x i)*F (Function.update x i 0) +
    x i*F (Function.update x i 1)

theorem corners (f g : (ι → ℝ) → ℝ) (hf : AffineSites f) (hg : AffineSites g)
    (binary : ∀ x, (∀ i, x i = 0 ∨ x i = 1) → f x ≤ g x)
    (x : ι → ℝ) (unit : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : f x ≤ g x := by
  suffices ∀ s : Finset ι, ∀ y : ι → ℝ, (∀ i, y i ∈ Set.Icc (0:ℝ) 1) →
      (∀ i ∉ s, y i = 0 ∨ y i = 1) → f y ≤ g y by
    exact this univ x unit (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun y _ h => binary y (fun i => h i (notMem_empty i))
  | @insert i s _ ih =>
    intro y hy h
    have step (b : ℝ) (hb : b = 0 ∨ b = 1) :
        f (Function.update y i b) ≤ g (Function.update y i b) := by
      apply ih
      · intro j
        by_cases e : j = i
        · rcases hb with rfl|rfl <;> simp [e]
        · simpa [Function.update_of_ne e] using hy j
      · intro j hj
        by_cases e : j = i
        · simpa [e] using hb
        · simpa [Function.update_of_ne e] using h j (by simp [e, hj])
    rw [hf y i, hg y i]
    exact add_le_add (mul_le_mul_of_nonneg_left (step 0 (.inl rfl)) (sub_nonneg.mpr (hy i).2))
      (mul_le_mul_of_nonneg_left (step 1 (.inr rfl)) (hy i).1)

omit [Fintype ι] in
theorem productAffine (s : Finset ι) (p : ι → ℝ) :
    AffineSites (fun x => ∏ j ∈ s, (1-p j+p j*x j)) := by
  intro x i
  by_cases hi : i ∈ s
  · have same (b : ℝ) : (∏ j ∈ s.erase i, (1-p j+p j*Function.update x i b j)) =
        ∏ j ∈ s.erase i, (1-p j+p j*x j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [← mul_prod_erase _ _ hi, Function.update_self, same]
    ring
  · have same (b : ℝ) : (∏ j ∈ s, (1-p j+p j*Function.update x i b j)) =
        ∏ j ∈ s, (1-p j+p j*x j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [same]
    ring

theorem avoidance {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (S : Ω → Finset ι) (p : ι → ℝ)
    (bound : ∀ A : Finset ι, (∑ ω, if Disjoint (S ω) A then w ω else 0) ≤
      ∏ i ∈ A, (1-p i))
    (x : ι → ℝ) (unit : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    (∑ ω, w ω * ∏ i ∈ S ω, x i) ≤ ∏ i, (1-p i+p i*x i) := by
  apply corners _ _ _ (productAffine univ p) _ x unit
  · intro v i
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro ω _
    have h := productAffine (S ω) (fun _ => 1) v i
    simp only [sub_self, zero_add, one_mul] at h
    linear_combination w ω * h
  · intro v hv
    let A := univ.filter (fun i => v i = 0)
    have outside (i : ι) (hi : i ∉ A) : v i = 1 :=
      (hv i).resolve_left (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩))
    refine le_trans ?_ ((bound A).trans ?_)
    · apply sum_le_sum
      intro ω _
      split_ifs with h
      · rw [prod_eq_one (fun i hi => outside i (disjoint_left.mp h hi)), mul_one]
      · obtain ⟨i,hi,ha⟩ := not_disjoint_iff.mp h
        rw [prod_eq_zero hi (mem_filter.mp ha).2, mul_zero]
    · refine le_of_eq ?_
      calc
        _ = ∏ i ∈ A, (1-p i+p i*v i) := by
          exact prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]; ring)
        _ = _ := prod_subset (subset_univ A) (fun i _ hi => by rw [outside i hi]; ring)

end AkitaMiddle
