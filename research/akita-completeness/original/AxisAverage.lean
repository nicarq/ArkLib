import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

noncomputable section

namespace AkitaOriginal.Stock.AxisAverage

abbrev Law (X : Type) := (X → ℝ) →ₗ[ℝ] ℝ

variable {I X : Type}

structure Projections (I X : Type) where
  avg : I → (X → ℝ) →ₗ[ℝ] (X → ℝ)
  twice : ∀ i f, avg i (avg i f) = avg i f
  exchange : ∀ i j f, avg i (avg j f) = avg j (avg i f)
  bounded : ∀ i (f : X → ℝ) B, (∀ x, |f x| ≤ B) → ∀ x, |avg i f x| ≤ B

variable (P : Projections I X)

def Classified (s : Finset I) (f : X → ℝ) : Prop :=
  ∀ i, i ∉ s → P.avg i f = f ∨ P.avg i f = 0

theorem expand (L : Law X) (ε : ℝ)
    (h : ∀ (f : X → ℝ) B, 0 ≤ B → (∀ x, |f x| ≤ B) →
      Classified P ∅ f → |L f| ≤ B * ε)
    (s : Finset I) (f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (hc : Classified P s f) :
    |L f| ≤ B * ε * 3 ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing B f with
  | empty => simpa using h f B hB hf hc
  | @insert i s hi ih =>
    have ha := P.bounded i f B hf
    have ca : Classified P s (P.avg i f) := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Or.inl (P.twice i f)
      rw [P.exchange j i]
      rcases hc j (by simp [hji, hj]) with he | he
      · exact Or.inl (by rw [he])
      · exact Or.inr (by rw [he, map_zero])
    have cb : Classified P s (f - P.avg i f) := by
      intro j hj
      rw [map_sub]
      by_cases hji : j = i
      · subst j
        exact Or.inr (by rw [P.twice, sub_self])
      rw [P.exchange j i]
      rcases hc j (by simp [hji, hj]) with he | he
      · exact Or.inl (by rw [he])
      · exact Or.inr (by rw [he, map_zero, sub_zero])
    have hb : ∀ x, |(f - P.avg i f) x| ≤ B + B :=
      fun x => (abs_sub _ _).trans (add_le_add (hf x) (ha x))
    calc
      |L f| = |L (P.avg i f) + L (f - P.avg i f)| := by rw [← map_add, add_sub_cancel]
      _ ≤ |L (P.avg i f)| + |L (f - P.avg i f)| := abs_add_le _ _
      _ ≤ B * ε * 3 ^ s.card + (B + B) * ε * 3 ^ s.card :=
        add_le_add (ih _ _ hB ha ca) (ih _ _ (add_nonneg hB hB) hb cb)
      _ = B * ε * 3 ^ (insert i s).card := by
        rw [card_insert_of_notMem hi, pow_succ]
        ring

def IgnoresOutside (s : Finset I) (f : X → ℝ) : Prop :=
  ∀ i, i ∉ s → P.avg i f = f

def FreeOnSubsets [Fintype I] (μ : Law X) (ε : ℝ) : Prop :=
  ∀ s : Finset I, s.Nonempty → ∃ w : I → Law X,
    (∀ i, i ∈ s → ∀ f, w i (P.avg i f) = w i f) ∧
    ∀ (f : X → ℝ) B, 0 ≤ B → (∀ x, |f x| ≤ B) →
      IgnoresOutside P s f → |μ f - ∑ i ∈ s, w i f| ≤ B * ε

theorem joint [Fintype I] (μ ν : Law X) (ε : ℝ) (hε : 0 ≤ ε)
    (marginal : ∀ f, (∀ i, P.avg i f = f) → μ f = ν f)
    (fresh : ∀ i f, ν (P.avg i f) = ν f)
    (localLaw : FreeOnSubsets P μ ε)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |μ f - ν f| ≤ ε * 3 ^ Fintype.card I := by
  classical
  have step : ∀ (g : X → ℝ) B, 0 ≤ B → (∀ x, |g x| ≤ B) →
      Classified P ∅ g → |(μ - ν) g| ≤ B * ε := by
    intro g B hB hg hc
    let s := univ.filter fun i => P.avg i g = 0
    have fixed : IgnoresOutside P s g := by
      intro i hi
      exact (hc i (notMem_empty _)).resolve_right fun e =>
        hi (mem_filter.mpr ⟨mem_univ _, e⟩)
    have killed (i : I) (hi : i ∈ s) : P.avg i g = 0 := (mem_filter.mp hi).2
    rw [LinearMap.sub_apply]
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw, h⟩ := localLaw s hs
      obtain ⟨i, hi⟩ := hs
      have hν : ν g = 0 := by rw [← fresh i, killed i hi, map_zero]
      have hz : ∑ j ∈ s, w j g = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [← hw j hj, killed j hj, map_zero]
      rw [hν, ← hz]
      exact h g B hB hg fixed
    · rw [marginal g (fun j => fixed j fun hj => hs ⟨j, hj⟩), sub_self, abs_zero]
      exact mul_nonneg hB hε
  have h := expand P (μ - ν) ε step univ f 1 zero_le_one hf
    (fun i hi => False.elim (hi (mem_univ _)))
  simpa only [card_univ, one_mul, LinearMap.sub_apply] using h

end AkitaOriginal.Stock.AxisAverage
