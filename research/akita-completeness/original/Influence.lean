import PaperLib.Probability.Concentration.ProductEfronStein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset PaperLib.Probability.Concentration

noncomputable section

namespace AkitaOriginal

variable {n : ℕ} {α : Type*} [Fintype α]

abbrev Tape (n : ℕ) (α : Type*) := Fin n → α

def redraw (w : Fin n → α → ℝ) (i : Fin n) (F : Tape n α → ℝ) (x : Tape n α) : ℝ :=
  ∑ a, w i a * F (Function.update x i a)

def change (w : Fin n → α → ℝ) (i : Fin n) (F : Tape n α → ℝ) (x : Tape n α) : ℝ :=
  ∑ a, w i a * (F x - F (Function.update x i a)) ^ 2

def cost (w : Fin n → α → ℝ) (F : Tape n α → ℝ) : ℝ :=
  ∑ i, finExpect w (change w i F) / 2

variable (w : Fin n → α → ℝ) (i : Fin n) (F : Tape n α → ℝ)

theorem redraw_update (x : Tape n α) (a : α) :
    redraw w i F (Function.update x i a) = redraw w i F x := by
  simp only [redraw, Function.update_idem]

private def exchange (i : Fin n) : Tape n α × α ≃ Tape n α × α :=
  Function.Involutive.toPerm
    (fun x => (Function.update x.1 i x.2, x.1 i)) (by
      intro x
      simp [Function.update_idem])

omit [Fintype α] in
private theorem exchange_weight (x : Tape n α) (a : α) :
    (∏ j, w j (x j)) * w i a =
      (∏ j, w j ((Function.update x i a) j)) * w i (x i) := by
  have e : (∏ j ∈ univ.erase i, w j ((Function.update x i a) j)) =
      ∏ j ∈ univ.erase i, w j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ (fun j => w j (x j)) (mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => w j ((Function.update x i a) j)) (mem_univ i),
    e, Function.update_self]
  ring

theorem redraw_mean (hs : ∀ j, ∑ a, w j a = 1) :
    finExpect w (redraw w i F) = finExpect w F := by
  let weight (x : Tape n α) := ∏ j, w j (x j)
  calc
    _ = ∑ p : Tape n α × α, weight p.1 * w i p.2 * F (Function.update p.1 i p.2) := by
      simp only [finExpect, redraw, Fintype.sum_prod_type, weight, Finset.mul_sum, mul_assoc]
    _ = ∑ p : Tape n α × α, weight p.1 * w i p.2 * F p.1 := by
      refine Fintype.sum_equiv (exchange i) _ _ ?_
      intro p
      exact congrArg (· * F (Function.update p.1 i p.2)) (exchange_weight w i p.1 p.2)
    _ = finExpect w F := by
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one,
        finExpect, weight]

theorem redraw_orthogonal (hs : ∀ j, ∑ a, w j a = 1) (G : Tape n α → ℝ)
    (hG : ∀ x a, G (Function.update x i a) = G x) :
    finExpect w (fun x => (F x - redraw w i F x) * G x) = 0 := by
  have e : (fun x => redraw w i (fun y => F y * G y) x) =
      fun x => redraw w i F x * G x := by
    funext x
    simp only [redraw, hG, Finset.sum_mul, mul_assoc]
  have h := redraw_mean w i (fun y => F y * G y) hs
  change finExpect w (fun x => redraw w i _ x) = _ at h
  rw [e] at h
  simp only [sub_mul, finExpect_sub, h, sub_self]

theorem redraw_optimal (hw : ∀ j a, 0 ≤ w j a) (hs : ∀ j, ∑ a, w j a = 1)
    (G : Tape n α → ℝ) (hG : ∀ x a, G (Function.update x i a) = G x) :
    finExpect w (fun x => (F x - redraw w i F x) ^ 2) ≤
      finExpect w (fun x => (F x - G x) ^ 2) := by
  have h := redraw_orthogonal w i F hs (fun x => redraw w i F x - G x)
    (fun x a => by rw [redraw_update, hG])
  have e : (fun x => (F x - G x) ^ 2) = fun x =>
      (F x - redraw w i F x) ^ 2 + (redraw w i F x - G x) ^ 2 +
      2 * ((F x - redraw w i F x) * (redraw w i F x - G x)) := by
    funext x
    ring
  rw [e, finExpect_add, finExpect_add, finExpect_mul_left, h, mul_zero, add_zero]
  exact le_add_of_nonneg_right (finExpect_nonneg hw fun _ => sq_nonneg _)

theorem change_half (hs : ∀ j, ∑ a, w j a = 1) :
    finExpect w (change w i F) / 2 =
      finExpect w (fun x => (F x - redraw w i F x) ^ 2) := by
  have e : change w i F = fun x => F x ^ 2 + redraw w i (fun y => F y ^ 2) x -
      2 * (F x * redraw w i F x) := by
    funext x
    have h : ∀ a : α, w i a * (F x - F (Function.update x i a)) ^ 2 =
        w i a * F x ^ 2 + w i a * F (Function.update x i a) ^ 2 -
        2 * (F x * (w i a * F (Function.update x i a))) := by
      intro a
      ring
    simp only [change, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hs, one_mul, redraw]
  have t : (fun x => (F x - redraw w i F x) ^ 2) = fun x =>
      (F x ^ 2 - F x * redraw w i F x) - (F x - redraw w i F x) * redraw w i F x := by
    funext x
    ring
  have m := redraw_orthogonal w i F hs (redraw w i F) (redraw_update w i F)
  rw [e, finExpect_sub, finExpect_add, redraw_mean _ _ _ hs, finExpect_mul_left,
    t, finExpect_sub, finExpect_sub, m]
  ring

theorem variance_le_cost (hw : ∀ j a, 0 ≤ w j a) (hs : ∀ j, ∑ a, w j a = 1) :
    finVar w F ≤ cost w F := by
  refine (finVar_le_sum_asymmetric hw hs F (fun j => redraw w j F)
    (fun j => redraw_update w j F)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => (change_half w j F hs).symm

theorem positive_change (hs : ∀ j, ∑ a, w j a = 1) :
    finExpect w (fun x => ∑ a, w i a * max (F x - F (Function.update x i a)) 0 ^ 2) =
      finExpect w (fun x => (F x - redraw w i F x) ^ 2) := by
  let step (p : Tape n α × α) := F p.1 - F (Function.update p.1 i p.2)
  let wt (p : Tape n α × α) := (∏ j, w j (p.1 j)) * w i p.2
  have hp : (∑ p, wt p * max (step p) 0 ^ 2) = ∑ p, wt p * max (-step p) 0 ^ 2 := by
    refine Fintype.sum_equiv (exchange i) _ _ ?_
    intro p
    have e : step (exchange i p) = -step p := by
      simp [step, exchange, Function.Involutive.toPerm, Function.update_idem]
    have he : wt p = wt (exchange i p) := exchange_weight w i p.1 p.2
    rw [he, e, neg_neg]
  rw [← change_half w i F hs, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  change finExpect w (fun x => ∑ a, w i a * max (step (x,a)) 0 ^ 2) * 2 = _
  have h₁ : finExpect w (fun x => ∑ a, w i a * max (step (x,a)) 0 ^ 2) =
      ∑ p, wt p * max (step p) 0 ^ 2 := by
    simp only [finExpect, wt, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have h₂ : finExpect w (change w i F) = ∑ p, wt p * step p ^ 2 := by
    simp only [finExpect, wt, step, Fintype.sum_prod_type, change, Finset.mul_sum, mul_assoc]
  rw [h₁, h₂, mul_two]
  conv_lhs => rhs; rw [hp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases le_total 0 (step p) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

theorem cost_eq_degree_mul (hs : ∀ j, ∑ a, w j a = 1) {d : ℝ}
    (hd : ∀ x, (∑ j, (F x - redraw w j F x)) = d * (F x - finExpect w F)) :
    cost w F = d * finVar w F := by
  have p : ∀ j, finExpect w (change w j F) / 2 =
      finExpect w (fun x => (F x - redraw w j F x) * (F x - finExpect w F)) := by
    intro j
    have h := redraw_orthogonal w j F hs (fun x => redraw w j F x - finExpect w F)
      (fun x a => by rw [redraw_update])
    have q : (fun x => (F x - redraw w j F x) * (F x - finExpect w F)) =
        fun x => (F x - redraw w j F x) ^ 2 +
          (F x - redraw w j F x) * (redraw w j F x - finExpect w F) := by
      funext x
      ring
    rw [change_half w j F hs, q, finExpect_add, h, add_zero]
  simp only [cost, p]
  rw [← finExpect_sum, finVar, ← finExpect_mul_left]
  congr 1
  funext x
  rw [← Finset.sum_mul, hd]
  ring

end AkitaOriginal
