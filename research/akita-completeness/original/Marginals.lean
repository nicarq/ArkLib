import First
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]

def imageMass (w : X → ℝ) (g : X → Y) (y : Y) : ℝ :=
  ∑ x, if g x = y then w x else 0

theorem imageMass_eval (w : X → ℝ) (g : X → Y) (f : Y → ℝ) :
    ∑ y, imageMass w g y * f y = ∑ x, w x * f (g x) := by
  simp only [imageMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

def discardedFraction (a b : ℝ) : ℝ := if b < a then (a - b) / a else 0

theorem discardedFraction_bounds {a b : ℝ} (hb : 0 ≤ b) :
    0 ≤ discardedFraction a b ∧ discardedFraction a b ≤ 1 := by
  unfold discardedFraction
  split
  · rename_i h
    exact ⟨div_nonneg (sub_nonneg.mpr h.le) (hb.trans h.le),
      (div_le_one (hb.trans_lt h)).mpr (sub_le_self _ hb)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem discardedFraction_eq {a b : ℝ} (hb : 0 ≤ b) :
    a * discardedFraction a b = if b < a then a - b else 0 := by
  unfold discardedFraction
  split
  · rename_i h
    exact mul_div_cancel₀ _ (hb.trans_lt h).ne'
  · exact mul_zero _

theorem imageMass_trim (w : X → ℝ) (g : X → Y) (ν : Y → ℝ) (ε : ℝ)
    (hν : ∀ y, 0 ≤ ν y)
    (h : ∀ f : Y → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∑ x, w x * f (g x) ≤ ∑ y, ν y * f y + ε) :
    ∑ x, w x * discardedFraction (imageMass w g (g x)) (ν (g x)) ≤ ε := by
  let f : Y → ℝ := fun y => if ν y < imageMass w g y then 1 else 0
  have e := h f (by intro y; unfold f; split <;> simp)
  rw [← imageMass_eval w g f, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib] at e
  rw [← imageMass_eval w g (fun y => discardedFraction (imageMass w g y) (ν y))]
  refine le_trans (Finset.sum_le_sum ?_) e
  intro y _
  rw [discardedFraction_eq (hν y)]
  unfold f
  split <;> simp

theorem common_marginals {A : I → Type} [∀ i, Fintype (A i)]
    (w : X → ℝ) (g : ∀ i, X → A i) (ν : ∀ i, A i → ℝ) (ε : I → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hν : ∀ i y, 0 ≤ ν i y)
    (h : ∀ i (f : A i → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∑ x, w x * f (g i x) ≤ ∑ y, ν i y * f y + ε i) :
    ∃ k : X → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ 1) ∧
      (∀ x z, (∀ i, g i x = g i z) → k x = k z) ∧
      (∑ x, w x * (1 - k x)) ≤ ∑ i, ε i ∧
      ∀ i (f : A i → ℝ), (∀ y, 0 ≤ f y) →
        ∑ x, w x * k x * f (g i x) ≤ ∑ y, ν i y * f y := by
  let loss (i : I) (y : A i) := discardedFraction (imageMass w (g i) y) (ν i y)
  have bounds (i : I) (y : A i) : 0 ≤ loss i y ∧ loss i y ≤ 1 :=
    discardedFraction_bounds (hν i y)
  let k := fun x => max 0 (1 - ∑ i, loss i (g i x))
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le zero_le_one
      (sub_le_self _ (Finset.sum_nonneg fun i _ => (bounds i (g i x)).1))⟩
  · intro x z he
    simp only [k, he]
  · calc
      _ ≤ ∑ x, w x * ∑ i, loss i (g i x) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
        exact sub_le_comm.mp (le_max_right _ _)
      _ = ∑ i, ∑ x, w x * loss i (g i x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => imageMass_trim w (g i) (ν i) (ε i) (hν i) (h i)
  · intro i f hf
    calc
      _ ≤ ∑ x, w x * ((1 - loss i (g i x)) * f (g i x)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hf _)
        apply mul_le_mul_of_nonneg_left _ (hw x)
        refine max_le (sub_nonneg.mpr (bounds i _).2) (sub_le_sub_left ?_ _)
        exact Finset.single_le_sum (f := fun j => loss j (g j x))
          (fun j _ => (bounds j _).1) (mem_univ i)
      _ = ∑ y, imageMass w (g i) y * ((1 - loss i y) * f y) :=
        (imageMass_eval w (g i) (fun y => (1 - loss i y) * f y)).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hf y)
        unfold loss
        rw [mul_sub, mul_one, discardedFraction_eq (hν i y)]
        split <;> linarith

theorem shared_exponential_bound {A : I → Type} [∀ i, Fintype (A i)]
    (w : X → ℝ) (g : ∀ i, X → A i) (ν : ∀ i, A i → ℝ) (ε : I → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hν : ∀ i y, 0 ≤ ν i y)
    (h : ∀ i (f : A i → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∑ x, w x * f (g i x) ≤ ∑ y, ν i y * f y + ε i)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (price : ∀ i, A i → ℝ)
    (hprice : ∀ i, ∑ y, ν i y * Real.exp (price i y) ≤ 1)
    (f : X → ℝ) (hf : ∀ x, f x ≤ 1) (t : ℝ) (ht : 0 ≤ t)
    (hmajor : ∀ x, f x ≤ t * Real.exp (∑ i, a i * price i (g i x))) :
    ∑ x, w x * f x ≤ (∑ i, ε i) + t := by
  obtain ⟨k,hk,_,hdiscard,hkeep⟩ := common_marginals w g ν ε hw hν h
  let P := fun i x => Real.exp (price i (g i x))
  have e (x : X) : f x ≤ t * ∑ i, a i * P i x := by
    apply (hmajor x).trans
    apply mul_le_mul_of_nonneg_left _ ht
    have j := convexOn_exp.map_sum_le (fun i _ => ha i) hs
      (fun i _ => Set.mem_univ (price i (g i x)))
    simpa only [smul_eq_mul] using j
  calc
    _ ≤ ∑ x, (w x * (1 - k x) + t * ∑ i, a i * (w x * k x * P i x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h₁ := mul_le_mul_of_nonneg_left (hf x)
        (mul_nonneg (hw x) (sub_nonneg.mpr (hk x).2))
      have h₂ := mul_le_mul_of_nonneg_left (e x) (mul_nonneg (hw x) (hk x).1)
      have r : ∑ i, a i * (w x * k x * P i x) = w x * k x * ∑ i, a i * P i x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      rw [r]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := univ) (t := univ)]
      refine add_le_add hdiscard ?_
      have upper : ∑ i, ∑ x, a i * (w x * k x * P i x) ≤ ∑ i, a i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.mul_sum]
        have r := (hkeep i (fun y => Real.exp (price i y))
          (fun y => (Real.exp_pos _).le)).trans (hprice i)
        exact mul_le_of_le_one_right (ha i) r
      rw [hs] at upper
      exact mul_le_of_le_one_right ht upper

end AkitaOriginal.Stock
