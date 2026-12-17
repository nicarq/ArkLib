import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace AkitaResponse

theorem liftInverse {R : Type*} [CommRing R] (a b u : R)
    (h : a*b = 1+2*u) (hc : (16 : R) = 0) :
    a * (b * (1 - 2*u + (2*u)^2 - (2*u)^3)) = 1 := by
  rw [← mul_assoc, h]
  calc
    _ = 1 - 16*u^4 := by ring
    _ = 1 := by rw [hc, zero_mul, sub_zero]

theorem recoverLow {R : Type*} [CommRing R] (a b u x y : R)
    (h : a*b = 1+2*u) (hc : (16 : R) = 0) (eq : a*x = a*y) : x = y := by
  let t := b * (1 - 2*u + (2*u)^2 - (2*u)^3)
  have ht : t*a = 1 := (mul_comm _ _).trans (liftInverse a b u h hc)
  have hh := congrArg (fun z => t*z) eq
  simpa only [← mul_assoc, ht, one_mul] using hh

theorem packedUnit {K : Type*} [Field K] (a b i : K) (hi : i*i = -1)
    (hab : a^2+b^2 ≠ 0) : a+i*b ≠ 0 := by
  intro h
  apply hab
  calc
    _ = (a-i*b)*(a+i*b) + (i*i+1)*b^2 := by ring
    _ = 0 := by rw [h, hi]; ring

theorem pivotCard {S V W : Type*} [Fintype S] [Fintype W] {k : ℕ}
    (image : S → V) (hi : Function.Injective image) (answers : S → Fin k → W)
    (determine : ∀ p q, answers p = answers q → image p = image q) :
    Fintype.card S ≤ Fintype.card W ^ k := by
  have h : Function.Injective answers := fun _ _ he => hi (determine _ _ he)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective answers h

theorem isolatedCoefficient {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (a b : I → K) (i : I) (h : ∑ j, a j * b j = 0)
    (e : a i ≠ 0) :
    b i = - (a i)⁻¹ * ∑ j ∈ univ.erase i, a j * b j := by
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have h' : ∑ j ∈ univ.erase i, a j * b j = -(a i*b i) := by
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  rw [h', neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ e, one_mul]

theorem compensate {L H Y : Type*} [AddCommGroup Y] (low : L → Y) (high : H → Y)
    (full : Function.Surjective high) (v w : L) (z : H) :
    ∃ u, low v + high u = low w + high z := by
  obtain ⟨u, hu⟩ := full (low w + high z - low v)
  exact ⟨u, by rw [hu, add_comm, sub_add_cancel]⟩

theorem anchorWeights (x y w : ℚ) (h : 4*x+y+w=1) :
    3*x + 3*(y/4) + w = 1-y/4-x ∧
    4*x + 3*(y/4) + w = 1-y/4 := by
  constructor <;> linarith

theorem budget (x h c v : ℕ) (hx : x ≤ 17480000) (hh : h ≤ 1300000)
    (hc : c ≤ 49152) (hv : v ≤ 6120848) : x+h+c+v ≤ 24950000 := by omega

#print axioms liftInverse
#print axioms recoverLow
#print axioms packedUnit
#print axioms pivotCard
#print axioms isolatedCoefficient
#print axioms compensate
#print axioms anchorWeights
#print axioms budget
end AkitaResponse
