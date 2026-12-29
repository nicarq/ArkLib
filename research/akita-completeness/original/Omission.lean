import Normalized
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

variable {I X Y J : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]

def chargedMaximum (f h : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => f j - h j)

theorem chargedMaximum_bound (f h : J → ℝ) (j : J) :
    f j ≤ chargedMaximum f h + h j := by
  rw [← sub_le_iff_le_add]
  exact Finset.le_sup' (s := Finset.univ) (fun j => f j - h j) (Finset.mem_univ j)

theorem charged_event (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1)
    (z h : X → Y → I → J → ℝ) (pick : X → Y → I → J)
    (b : X → I → ℝ) (keep : X → Y → I → Prop)
    (bad : X → Prop) (t d K : ℝ)
    (hcut : ∀ x, bad x → ∀ y i, keep x y i)
    (hbad : ∀ x, bad x → t ≤ ∑ y, p y * pooled a (fun i => z x y i (pick x y i)))
    (hdebit : ∀ x, bad x → ∑ y, p y * pooled a (fun i => h x y i (pick x y i)) ≤ d)
    (hprice : ∀ i, ∑ x, w x * ∑ y, p y * normalizedPrice a (b x)
      (fun k => chargedMaximum (z x y k) (h x y k)) (keep x y) i ≤ K) :
    (∑ x, if bad x then w x else 0) ≤ Real.exp (-(t - d)) * K := by
  refine normalized_event a ha hs w hw p hp ht
    (fun x y i => chargedMaximum (z x y i) (h x y i)) b keep bad (t - d) K
    hcut ?_ hprice
  intro x hx
  rw [sub_le_iff_le_add]
  refine (hbad x hx).trans ((le_trans ?_ (add_le_add le_rfl (hdebit x hx))))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hp y)
  unfold pooled
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (chargedMaximum_bound _ _ _) (ha i)

theorem diagonal_choice :
    ∀ j : Bool, (∑ i : Bool, if i = j then (1 : ℝ) else 0) <
      ∑ _i : Bool, (1 : ℝ) := by
  intro j
  simp

end AkitaOriginal.Stock
