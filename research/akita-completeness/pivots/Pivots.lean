import Retained
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open OAI.RyserCoveringCounterexample.FiniteLaw
open scoped Classical

namespace AkitaPivots

variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R]

def images (a : I → J → R) : (J → R) →+ (I → R) where
  toFun x i := ∑ j, a i j * x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add, sum_add_distrib]

structure Columns (a : I → J → R) (seen : Set J) where
  slot : I → J
  fresh : ∀ i, slot i ∉ seen
  unit : ∀ i, IsUnit (a i (slot i))
  last : I
  triangular : ∀ i k, k ≠ last → k ≠ i → a k (slot i) = 0

theorem Columns.shift {a : I → J → R} {seen : Set J} (c : Columns a seen)
    (y : I → R) : ∃ v, images a v = y ∧ ∀ j ∈ seen, v j = 0 := by
  choose u hu using fun i => (c.unit i).exists_right_inv
  let move (i : I) (j : J) := if j = c.slot i then u i * y i else 0
  let v := ∑ i, move i
  let topup (j : J) := if j = c.slot c.last then
      u c.last * (y c.last - images a v c.last) else 0
  refine ⟨v + topup, ?_, ?_⟩
  · rw [map_add]
    ext k
    have paid : images a topup k = a k (c.slot c.last) *
        (u c.last * (y c.last - images a v c.last)) := by
      simp [images, topup, mul_ite]
    rw [Pi.add_apply, paid]
    by_cases hk : k = c.last
    · subst k
      rw [← mul_assoc, hu, one_mul, add_sub_cancel]
    rw [c.triangular c.last k hk hk, zero_mul, add_zero]
    unfold v
    rw [map_sum]
    simp only [Finset.sum_apply]
    have step (i : I) : images a (move i) k = a k (c.slot i) * (u i * y i) := by
      simp [images, move, mul_ite]
    simp_rw [step]
    rw [sum_eq_single k]
    · rw [← mul_assoc, hu, one_mul]
    · intro i _ h
      rw [c.triangular i k hk (Ne.symm h), zero_mul]
    · simp
  · intro j hj
    have skip : topup j = 0 := by
      have h : j ≠ c.slot c.last := fun e => c.fresh c.last (e ▸ hj)
      simp [topup, h]
    rw [Pi.add_apply, skip, add_zero]
    unfold v
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    exact fun e => c.fresh i (e ▸ hj)

theorem Columns.uniformImages [Fintype R] {a : I → J → R} {seen : Set J}
    (c : Columns a seen) (old : J → R)
    [Nonempty {x : J → R // ∀ j ∈ seen, x j = old j}] :
    (uniform {x : J → R // ∀ j ∈ seen, x j = old j}).map (fun x => images a x.val) =
      uniform (I → R) := by
  apply AkitaReach.translationLaw
  intro y
  obtain ⟨v,hv,h⟩ := c.shift y
  exact ⟨v,hv,fun x => ⟨fun hx j hj => by simpa [h j hj] using hx j hj,
    fun hx j hj => by simp [h j hj, hx j hj]⟩⟩

end AkitaPivots
