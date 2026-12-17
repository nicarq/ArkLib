import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace AkitaRank

theorem exceptionalMass {ι : Type*} (s : Finset ι) (f p : ι → ℝ) (u q : ℝ)
    (hp : ∀ i ∈ s, 0 < p i)
    (ht : ∀ i ∈ s, u < f i)
    (hav : q < ∑ i ∈ s, p i → (∑ i ∈ s, p i * f i) ≤ (∑ i ∈ s, p i) * u)
    (hq : 0 ≤ q) :
    (∑ i ∈ s, p i) ≤ q := by
  by_contra! h
  have hn : s.Nonempty := by
    by_contra! hs
    rw [hs, sum_empty] at h
    exact (not_lt_of_ge hq) h
  have hu : (∑ i ∈ s, p i) * u < ∑ i ∈ s, p i * f i := by
    rw [sum_mul]
    obtain ⟨i, hi⟩ := hn
    exact sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (ht j hj).le (hp j hj).le)
      ⟨i, hi, mul_lt_mul_of_pos_left (ht i hi) (hp i hi)⟩
  exact (not_lt_of_ge (hav h)) hu

theorem restrictedMoment {ι : Type*} (s : Finset ι) (weight band : ι → ℝ) (q M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i) (hb : ∀ i ∈ s, band i ≤ q)
    (hq : 0 ≤ q) (hm : ∑ i ∈ s, weight i ≤ M) :
    ∑ i ∈ s, weight i * band i ≤ M * q := by
  calc
    _ ≤ ∑ i ∈ s, weight i * q :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm hq

theorem twoAdicLift {R : Type*} [CommRing R] (a b c h : R) (ha : a * b = 2)
    (hc : a * c = 16 * h) : 2 * c = 16 * (b * h) := by
  calc
    _ = (a * b) * c := by rw [ha]
    _ = b * (a * c) := by ring
    _ = _ := by rw [hc]; ring

theorem compressedBudget (u h t p z : ℝ) (hu : u ≤ 17800000) (hh : h ≤ 2875037)
    (ht : t ≤ 2240000 + 160 * 3072) (hp : p ≤ 2 * 344960) (hz : z ≤ 49152) :
    u + h + t + p + z ≤ 24200000 := by
  linarith

theorem replaceSigned (f : ℝ → ℝ) (x a b q : ℝ)
    (hc : ∀ y z : ℝ, f (q * y + (1-q) * z) ≤ q * f y + (1-q) * f z)
    (ha : a = (2*q - 1) * b) :
    f (x+a) + f (x-a) ≤ f (x+b) + f (x-b) := by
  have plus : x+a = q*(x+b)+(1-q)*(x-b) := by rw [ha]; ring
  have minus : x-a = q*(x-b)+(1-q)*(x+b) := by rw [ha]; ring
  rw [plus, minus]
  linarith only [hc (x+b) (x-b),hc (x-b) (x+b)]

theorem supportBudget (z t p c : ℝ) (hz : z ≤ 102 * 114688)
    (ht : t ≤ 4 * 8 * 344960) (hp : p ≤ 4 * 344960) (hc : c ≤ 49152) :
    z + t + p + c ≤ 24200000 := by
  linarith

#print axioms replaceSigned
#print axioms supportBudget
#print axioms exceptionalMass
#print axioms restrictedMoment
#print axioms twoAdicLift
#print axioms compressedBudget
end AkitaRank
