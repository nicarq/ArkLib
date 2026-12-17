import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AkitaLaw

theorem linearZeros {K : Type*} [Field K] [DecidableEq K] (s : Finset K) (a b : K)
    (ha : a ≠ 0) : (s.filter (fun x => a*x+b=0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply mul_left_cancel₀ ha
  exact add_right_cancel (((Finset.mem_filter.mp hx).2).trans (Finset.mem_filter.mp hy).2.symm)

theorem countStep {ι K : Type*} [Field K] [DecidableEq K]
    (s : Finset ι) (t : Finset K) (a b : ι → K) :
    ∑ i ∈ s, (t.filter (fun x => a i*x+b i=0)).card ≤
      s.card + (s.filter (fun i => a i = 0)).card * t.card := by
  calc
    _ ≤ ∑ i ∈ s, (1 + if a i = 0 then t.card else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : a i = 0
      · rw [ite_eq_left h]
        exact (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
      · rw [ite_eq_right h, add_zero]
        exact linearZeros t _ _ h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp

theorem rankBudget (p cost d : ℝ) (hd : 0 < d)
    (hp : p ≤ cost*(12*6+4*7)/(2^7*d))
    (hc : cost ≤ 1001/1000) : p < 1/d := by
  refine lt_of_le_of_lt hp ?_
  rw [← div_div]
  apply div_lt_div_of_pos_right _ hd
  linarith

theorem packedPair (a b : ℝ) : (a+b)^2+(b-a)^2=2*(a^2+b^2) := by ring

theorem firstHit (q p x y : ℝ) (hq : 0 ≤ q) (hr : q<1)
    (hy : y ≤ p/(1-q)) (hx : x ≤ p+q*y) :
    x ≤ p/(1-q) := by
  have h := mul_le_mul_of_nonneg_left hy hq
  have f : (1-q)*(p/(1-q))=p :=
    mul_div_cancel₀ _ (by linarith : (1-q) ≠ 0)
  linarith

theorem cantelliPoint (x d t : ℝ) (hd : d > 0) (ht : t ≥ 0) (hx : d ≤ x) :
    (d+t)^2 ≤ (x+t)^2 := by nlinarith

theorem pairMoment (u v : ℝ) : 2*u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v)]

theorem highBound (w u h c : ℝ) (hw : w ≤ 1122345803) (hu : u ≤ 10600000)
    (hc : c^2 ≤ w*u) (hpos : 0 ≤ u) (he : 1024*h=w+u+2*c) : h ≤ 1320000 := by
  have hu' := mul_le_mul_of_nonneg_right hw hpos
  have hl : c ≤ 109300000 := by nlinarith
  linarith

theorem totalBudget (u h t p b : ℝ) (hu : u ≤ 10600000) (hh : h ≤ 1320000)
    (ht : t ≤ 11260000) (hp : p ≤ 1670000) (hb : b ≤ 49152) :
    u+h+t+p+b ≤ 24899152 := by linarith

theorem joint (bad raw low images partials retries aux : ℝ)
    (h : bad ≤ raw+low+images+partials+retries+aux)
    (hr : raw ≤ 4674/1000000) (hl : low ≤ 8/1000000)
    (hi : images ≤ 4/1000000) (hp : partials ≤ 2139/1000000)
    (ht : retries ≤ 2/1000000) (ha : aux ≤ 1/2^74) :
    1-bad > 993/1000 := by linarith

end AkitaLaw
#print axioms AkitaLaw.linearZeros
#print axioms AkitaLaw.countStep
#print axioms AkitaLaw.rankBudget
#print axioms AkitaLaw.packedPair
#print axioms AkitaLaw.firstHit
#print axioms AkitaLaw.cantelliPoint
#print axioms AkitaLaw.pairMoment
#print axioms AkitaLaw.highBound
#print axioms AkitaLaw.totalBudget
#print axioms AkitaLaw.joint
