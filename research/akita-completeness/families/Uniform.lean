import Mathlib

open Finset

namespace EarlierSetup

theorem shiftsFit (k d : ℕ) (hk : k ≤ 16) (hd : d < 112) :
    k+d < 128 ∧ 16 ≤ 127-d := by omega

theorem pairedPeriods (h : ℕ) (hh : h < 256) :
    640 ≤ h+880 ∧ h+880 < 1408 ∧ (h+880)%5 = h%5 ∧
    ((h+880)/5)%88 = (h/5)%88 ∧
    8*(h+880) = 8*h+80*88 ∧ 8*(h+880) = 8*h+640*11 := by omega

theorem upperPeriods (h : ℕ) (hh : 256 ≤ h) (hl : h < 640) :
    640 ≤ h+440 ∧ h+440 < 1408 ∧ (h+440)%5 = h%5 ∧
    ((h+440)/5)%88 = (h/5)%88 ∧
    8*(h+440) = 8*h+40*88 ∧ 8*(h+440) = 8*h+320*11 := by omega

theorem rectangle (i j : ℕ)
    (ij : (16 ≤ i ∧ i < 40 ∧ j = i+120) ∨ (128 ≤ i ∧ i < 138 ∧ j = i+30)) :
    16 ≤ i ∧ i < i+88 ∧ i+88 < 256 ∧ 128 ≤ j ∧ j+88 < 256 ∧
    i%30 = j%30 ∧ (i+88)%30 = (j+88)%30 ∧
    (i+88)%88 = i%88 ∧ (j+88)%88 = j%88 ∧ (i+88 < 128 ↔ i < 128) := by omega

theorem cancellation {R : Type*} [Ring R] (x y z w a : R)
    (h : x+w = y+z) : x*a-y*a-z*a+w*a = 0 := by
  have h' := congrArg (fun r ↦ r*a) h
  simp only [add_mul] at h'
  rw [show x*a-y*a-z*a+w*a = (x*a+w*a)-(y*a+z*a) by abel,h',sub_self]

theorem fillCoordinates {V W P : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup P] (tail : V →+ W) (extra : P →+ V) (basic : V → Prop)
    (h : ∀ z, tail z = 0 → basic z)
    (onto : Function.Surjective (fun p ↦ tail (extra p))) (x : V) :
    ∃ z p, basic z ∧ z + extra p = x := by
  obtain ⟨p,hp⟩ := onto (tail x)
  change tail (extra p) = tail x at hp
  exact ⟨x-extra p,p,h _ (by rw [map_sub, hp, sub_self]),sub_add_cancel _ _⟩

theorem liftToFiber {V U W : Type*} [AddCommGroup V] [AddCommGroup U]
    [AddCommGroup W] (obs : V →+ U) (out : V →+ W) (a : U)
    (free : ∀ w, ∃ x, obs x = 0 ∧ out x = w) (w : W) :
    ∃ e : {x // obs x = a} ≃ {x // obs x = a},
      ∀ x, out (e x).val = out x.val + w := by
  obtain ⟨v,hv,hw⟩ := free w
  let e : {x // obs x = a} ≃ {x // obs x = a} := {
    toFun := fun x ↦ ⟨x.val+v,by rw [map_add,x.property,hv,add_zero]⟩
    invFun := fun x ↦ ⟨x.val-v,by rw [map_sub,x.property,hv,sub_zero]⟩
    left_inv := fun x ↦ Subtype.ext (by dsimp; abel)
    right_inv := fun x ↦ Subtype.ext (sub_add_cancel _ _)
  }
  refine ⟨e, fun x ↦ ?_⟩
  change out (x.val+v) = _
  rw [map_add,hw]

theorem uniformGroup {Ω G : Type*} [Fintype Ω] [Fintype G] [AddCommGroup G]
    (f : Ω → G) (weight : Ω → ℝ)
    (hm : ∀ t : G, ∃ e : Ω ≃ Ω, ∀ x, weight (e x) = weight x ∧ f (e x) = f x+t)
    (cost : G → ℝ) :
    (Fintype.card G : ℝ)*(∑ x, weight x*cost (f x)) =
      (∑ x, weight x)*(∑ z, cost z) := by
  have same (t : G) : (∑ x, weight x*cost (f x)) = ∑ x, weight x*cost (f x+t) := by
    obtain ⟨e,h⟩ := hm t
    symm
    refine Fintype.sum_equiv e _ _ (fun x ↦ ?_)
    rw [(h x).1,(h x).2]
  calc
    _ = ∑ t : G, ∑ x, weight x*cost (f x+t) := by simp_rw [← same]; simp
    _ = _ := by
      rw [sum_comm,sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft (f x)) _ _ (fun _ ↦ rfl)

theorem badMass {Ω : Type*} [Fintype Ω] (w p b : Ω → ℝ) (good : Ω → Prop)
    [DecidablePred good] (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, p x ≤ 1)
    (ok : ∀ x, good x → p x ≤ b x) :
    ∑ x, w x * p x ≤ (∑ x, if good x then w x*b x else 0) +
      ∑ x, if good x then 0 else w x := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases h : good x
  · simp [h]; exact mul_le_mul_of_nonneg_left (ok x h) (hw x)
  · simp [h]; exact mul_le_of_le_one_right (hw x) (hp x)

end EarlierSetup
