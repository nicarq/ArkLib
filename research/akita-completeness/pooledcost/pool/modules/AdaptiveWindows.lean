import Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.AdaptiveWindows

open Finset

variable {ι Y : Type} [DecidableEq ι]

def interaction (s : Finset ι) (f : Finset ι → ℚ) : ℚ :=
  (-1)^s.card * ∑ t ∈ s.powerset, (-1)^t.card * f t

theorem insert_interaction {s : Finset ι} {i : ι} (hi : i ∉ s) (f : Finset ι → ℚ) :
    interaction (insert i s) f = interaction s (fun t => f (insert i t)) - interaction s f := by
  unfold interaction
  rw [card_insert_of_notMem hi, pow_succ, sum_powerset_insert hi]
  have neg : (∑ t ∈ s.powerset, (-1 : ℚ)^(insert i t).card * f (insert i t)) =
      -(∑ t ∈ s.powerset, (-1 : ℚ)^t.card * f (insert i t)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi), pow_succ]
    ring
  rw [neg]
  ring

theorem decomposition (s : Finset ι) (f : Finset ι → ℚ) :
    (∑ t ∈ s.powerset, interaction t f) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [interaction]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have expand : (∑ t ∈ s.powerset, interaction (insert i t) f) =
        ∑ t ∈ s.powerset, (interaction t (fun u => f (insert i u)) - interaction t f) :=
      sum_congr rfl fun _ ht => insert_interaction (notMem_mono (mem_powerset.mp ht) hi) f
    rw [expand, sum_sub_distrib, ih, ih]
    ring

theorem local_bound {s : Finset ι} (f : Finset ι → ℚ) (e : ℚ)
    (free : ∃ i ∈ s, ∀ t ⊆ s.erase i, |f (insert i t) - f t| ≤ e) :
    2 * |interaction s f| ≤ 2^s.card * e := by
  obtain ⟨i,hi,step⟩ := free
  let a := s.erase i
  have ha : i ∉ a := notMem_erase i s
  have ins : insert i a = s := insert_erase hi
  rw [← ins, insert_interaction ha, card_insert_of_notMem ha]
  unfold interaction
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have ub := abs_sum_le_sum_abs (fun t : Finset ι =>
    (-1 : ℚ)^t.card * f (insert i t) - (-1 : ℚ)^t.card * f t) a.powerset
  have he : (∑ t ∈ a.powerset, |(-1 : ℚ)^t.card * f (insert i t) - (-1 : ℚ)^t.card * f t|) ≤
      ∑ _t ∈ a.powerset, e := by
    refine sum_le_sum fun t ht => ?_
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact step t (mem_powerset.mp ht)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [pow_succ]
  linarith only [ub.trans he]

variable [Fintype Y]

theorem joint (s : Finset ι) (f : Finset ι → ℚ)
    (mass : Finset ι → Y → Finset ι → ℚ) (error : Finset ι → Y → ℚ)
    (mix : ∀ a ⊆ s, ∀ t ⊆ a, ∑ y, mass a y t = f t)
    (free : ∀ a ⊆ s, a.Nonempty → ∀ y, ∃ i ∈ a, ∀ t ⊆ a.erase i,
      |mass a y (insert i t) - mass a y t| ≤ error a y) :
    2 * |f s - f ∅| ≤
      ∑ a ∈ s.powerset.erase ∅, 2^a.card * ∑ y, error a y := by
  have total : (∑ a ∈ s.powerset.erase ∅, interaction a f) = f s - f ∅ := by
    have h := sum_erase_add s.powerset (fun a => interaction a f) (a := ∅)
      (mem_powerset.mpr (empty_subset s))
    rw [decomposition] at h
    exact eq_sub_of_add_eq (by simpa [interaction] using h)
  rw [← total]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℚ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hne,hsub⟩ := mem_erase.mp ha
  have sub := mem_powerset.mp hsub
  have split : interaction a f = ∑ y, interaction a (mass a y) := by
    unfold interaction
    rw [← mul_sum, sum_comm]
    refine congrArg _ (sum_congr rfl fun t ht => ?_)
    rw [← mul_sum, mix a sub t (mem_powerset.mp ht)]
  rw [split]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℚ) ≤ 2)).trans ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun y _ => local_bound _ _ (free a sub (nonempty_iff_ne_empty.mpr hne) y)

theorem weights (s : Finset ι) :
    (∑ t ∈ s.powerset, (2 : ℚ)^t.card) = 3^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, pow_succ]
    have expand : (∑ t ∈ s.powerset, (2 : ℚ)^(insert i t).card) =
        ∑ t ∈ s.powerset, (2 : ℚ)^t.card * 2 := by
      refine sum_congr rfl fun t ht => ?_
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi), pow_succ]
    rw [expand, ← sum_mul, ih]
    ring

theorem common (s : Finset ι) (f : Finset ι → ℚ)
    (mass : Finset ι → Y → Finset ι → ℚ) (error : Finset ι → Y → ℚ) (p : ℚ)
    (mix : ∀ a ⊆ s, ∀ t ⊆ a, ∑ y, mass a y t = f t)
    (free : ∀ a ⊆ s, a.Nonempty → ∀ y, ∃ i ∈ a, ∀ t ⊆ a.erase i,
      |mass a y (insert i t) - mass a y t| ≤ error a y)
    (bound : ∀ a ⊆ s, a.Nonempty → ∑ y, error a y ≤ p) :
    2 * |f s - f ∅| ≤ (3^s.card - 1) * p := by
  refine (joint s f mass error mix free).trans ?_
  have c := sum_erase_add s.powerset (fun a => (2 : ℚ)^a.card) (a := ∅)
    (mem_powerset.mpr (empty_subset s))
  rw [weights, card_empty, pow_zero] at c
  rw [← eq_sub_of_add_eq c, sum_mul]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hne,hsub⟩ := mem_erase.mp ha
  exact mul_le_mul_of_nonneg_left
    (bound a (mem_powerset.mp hsub) (nonempty_iff_ne_empty.mpr hne)) (by positivity)

end PooledCost.AdaptiveWindows
