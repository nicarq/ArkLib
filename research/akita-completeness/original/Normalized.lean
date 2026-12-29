import Marginals
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def pooled (a b : I → ℝ) : ℝ := ∑ i, a i * b i

def normalizedPrice (a b z : I → ℝ) (keep : I → Prop) (i : I) : ℝ :=
  if keep i then Real.exp (pooled a b + (z i - b i)) else 0

theorem pooled_exp (a b z : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i = 1) :
    Real.exp (pooled a z) ≤
      ∑ i, a i * Real.exp (pooled a b + (z i - b i)) := by
  have e : pooled a z = ∑ i, a i * (pooled a b + (z i - b i)) := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [← sum_mul, hs]
    unfold pooled
    ring
  rw [e]
  have j := convexOn_exp.map_sum_le (fun i _ => ha i) hs
    (fun i _ => Set.mem_univ (pooled a b + (z i - b i)))
  simpa only [smul_eq_mul] using j

theorem normalized_grid (a b : I → ℝ) (z : Y → I → ℝ) (keep : Y → I → Prop)
    (p : Y → ℝ) (i : I) (P : ℝ)
    (h : ∑ y, p y * (if keep y i then Real.exp (z y i) else 0) ≤ Real.exp (b i) * P) :
    ∑ y, p y * normalizedPrice a b (z y) (keep y) i ≤ Real.exp (pooled a b) * P := by
  calc
    _ = Real.exp (pooled a b - b i) *
        ∑ y, p y * (if keep y i then Real.exp (z y i) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold normalizedPrice
      split
      · rw [show pooled a b + (z y i - b i) = pooled a b - b i + z y i by ring,
          Real.exp_add, mul_left_comm]
      · simp
    _ ≤ _ := by
      have u := mul_le_mul_of_nonneg_left h (Real.exp_pos (pooled a b - b i)).le
      rwa [← mul_assoc, ← Real.exp_add, sub_add_cancel] at u

theorem normalized_event (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1)
    (z : X → Y → I → ℝ) (b : X → I → ℝ) (keep : X → Y → I → Prop)
    (bad : X → Prop) (t K : ℝ)
    (hcut : ∀ x, bad x → ∀ y i, keep x y i)
    (hbad : ∀ x, bad x → t ≤ ∑ y, p y * pooled a (z x y))
    (hprice : ∀ i, ∑ x, w x * ∑ y, p y * normalizedPrice a (b x) (z x y) (keep x y) i ≤ K) :
    (∑ x, if bad x then w x else 0) ≤ Real.exp (-t) * K := by
  let g := fun x y i => normalizedPrice a (b x) (z x y) (keep x y) i
  have e (x : X) : (if bad x then Real.exp t else 0) ≤
      ∑ y, p y * ∑ i, a i * g x y i := by
    split
    · rename_i h
      have j := convexOn_exp.map_sum_le (fun y _ => hp y) ht
        (fun y _ => Set.mem_univ (pooled a (z x y)))
      simp only [smul_eq_mul] at j
      refine (Real.exp_le_exp.mpr (hbad x h)).trans (j.trans ?_)
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp y)
      simpa only [g, normalizedPrice, ite_eq_left (hcut x h y _)] using
        pooled_exp a (b x) (z x y) ha hs
    · refine Finset.sum_nonneg fun y _ => mul_nonneg (hp y) ?_
      refine Finset.sum_nonneg fun i _ => mul_nonneg (ha i) ?_
      unfold g normalizedPrice
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = ∑ x, w x * (if bad x then Real.exp t else 0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by split <;> simp
    _ ≤ ∑ x, w x * ∑ y, p y * ∑ i, a i * g x y i :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (e x) (hw x)
    _ = ∑ i, a i * ∑ x, w x * ∑ y, p y * g x y i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i x =>
        ∑ y, a i * (w x * (p y * g x y i)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ i, a i * K := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hprice i) (ha i)
    _ = K := by rw [← Finset.sum_mul, hs, one_mul]

end AkitaOriginal.Stock
