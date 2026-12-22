import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace PooledCost.FinitePopulation

open Finset

variable {ι : Type} [DecidableEq ι] (v : ι → ℝ)

noncomputable def total (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, v i

noncomputable def selected (s : Finset ι) (k : ℕ) (i : ι) : ℝ :=
  ∑ t ∈ s.powersetCard k with i ∈ t, ∏ j ∈ t, v j

theorem remove (s : Finset ι) (k : ℕ) (i : ι) :
    selected v s k i + total v (s.erase i) k = total v s k := by
  have eq : (s.erase i).powersetCard k = (s.powersetCard k).filter (fun t => i ∉ t) := by
    ext t
    simp only [mem_powersetCard, mem_filter, subset_erase]
    tauto
  unfold selected total
  rw [eq]
  exact sum_filter_add_sum_filter_not _ (fun t => i ∈ t) _

theorem includeOne (s : Finset ι) (k : ℕ) {i : ι} (hi : i ∈ s) :
    selected v s (k+1) i = v i * total v (s.erase i) k := by
  unfold selected total
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun t _ => t.erase i) (fun t _ => insert i t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hit⟩ := mem_filter.mp ht
    obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub, by rw [card_erase_of_mem hit, card, Nat.add_sub_cancel]⟩
  · intro t ht
    obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
    have absent : i ∉ t := fun h => notMem_erase _ _ (sub h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hi (sub.trans (erase_subset i s)), by rw [card_insert_of_notMem absent, card]⟩,
      mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (fun hi => notMem_erase _ _ ((mem_powersetCard.mp h).1 hi))
  · intro t ht
    exact (mul_prod_erase t v (mem_filter.mp ht).2).symm

theorem count (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, selected v s k i = (k : ℝ) * total v s k := by
  unfold selected total
  simp only [sum_filter]
  rw [sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨sub, card⟩ := mem_powersetCard.mp ht
  rw [sum_ite_mem s t (fun _ => ∏ i ∈ t, v i), inter_eq_right.mpr sub, sum_const, card, nsmul_eq_mul]

theorem step (s : Finset ι) (k : ℕ) :
    ((k : ℝ) + 1) * total v s (k+1) =
      (∑ i ∈ s, v i) * total v s k - ∑ i ∈ s, v i * selected v s k i := by
  rw [← Nat.cast_succ, ← count, Finset.sum_mul, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [includeOne v s k hi, ← mul_sub, sub_eq_of_eq_add' (remove v s k i).symm]

theorem exchange (s : Finset ι) (k : ℕ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    selected v s (k+1) i - selected v s (k+1) j =
      (v i - v j) * total v ((s.erase i).erase j) k := by
  by_cases h : i = j
  · simp [h]
  rw [includeOne v s k hi, includeOne v s k hj]
  cases k with
  | zero => simp [total]
  | succ k =>
    rw [← remove v (s.erase i) (k+1) j, ← remove v (s.erase j) (k+1) i,
      includeOne v _ k (mem_erase.mpr ⟨Ne.symm h, hj⟩),
      includeOne v _ k (mem_erase.mpr ⟨h, hi⟩), erase_right_comm (a := j) (b := i)]
    ring


omit [DecidableEq ι] in
theorem covariance (s : Finset ι) (w : ι → ℝ) (same :
    ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (v i - v j) * (w i - w j)) :
    (∑ i ∈ s, v i) * (∑ i ∈ s, w i) ≤ (s.card : ℝ) * ∑ i ∈ s, v i * w i := by
  have nonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (v i - v j) * (w i - w j) :=
    Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (same i hi))
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at nonneg
  linarith only [nonneg]

theorem recurrence (s : Finset ι) (k : ℕ) (a : ℝ)
    (lower : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      a ≤ total v ((s.erase i).erase j) k) :
    (s.card : ℝ) * ((k : ℝ)+2) * total v s (k+2)
      ≤ ((s.card : ℝ) - ((k : ℝ)+1)) * (∑ i ∈ s, v i) * total v s (k+1)
         - a * ((s.card : ℝ) * (∑ i ∈ s, v i * v i) - (∑ i ∈ s, v i)^2) := by
  have h := covariance v s (fun i => selected v s (k+1) i - a * v i) (by
    intro i hi j hj
    by_cases hit : i = j
    · simp [hit]
    have pos := mul_nonneg (sq_nonneg (v i - v j)) (sub_nonneg.mpr (lower i hi j hj hit))
    linarith only [pos, congrArg (fun x => (v i-v j) * x) (exchange v s k hi hj)])
  simp only [mul_sub, sum_sub_distrib, ← Finset.mul_sum, count,
    show ∀ i, v i * (a * v i) = a * (v i * v i) from fun i => by ring,
    Nat.cast_add, Nat.cast_one] at h
  have identities := step v s (k+1)
  rw [Nat.cast_add, Nat.cast_one] at identities
  linarith only [h, congrArg (fun x => (s.card : ℝ)*x) identities]


omit [DecidableEq ι] in
theorem nonnegative (s : Finset ι) (k : ℕ) (positive : ∀ i ∈ s, 0 ≤ v i) :
    0 ≤ total v s k := by
  apply Finset.sum_nonneg
  intro t ht
  exact Finset.prod_nonneg (fun i hi => positive i ((mem_powersetCard.mp ht).1 hi))

theorem upper (s : Finset ι) (k : ℕ) (positive : ∀ i ∈ s, 0 ≤ v i) :
    (s.card : ℝ) * ((k : ℝ)+1) * total v s (k+1) ≤
      ((s.card : ℝ) - k) * (∑ i ∈ s, v i) * total v s k := by
  cases k with
  | zero =>
    have h := step v s 0
    simp [selected, sum_filter] at h
    simp [h, mul_assoc]
  | succ k =>
    have h := recurrence v s k 0 (by
      intro i hi j hj _
      exact nonnegative v _ k (fun x hx =>
        positive x (mem_erase.mp (mem_erase.mp hx).2).2))
    push_cast
    linarith only [h]

theorem lower (s : Finset ι) (k : ℕ) (unit : ∀ i ∈ s, 1 ≤ v i) :
    ((s.card : ℝ) - k) * total v s k ≤ ((k : ℝ)+1) * total v s (k+1) := by
  calc
    _ = ∑ i ∈ s, (total v s k - selected v s k i) := by
      rw [sum_sub_distrib, sum_const, count, nsmul_eq_mul, sub_mul]
    _ ≤ ∑ i ∈ s, selected v s (k+1) i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [includeOne v s k hi, sub_eq_of_eq_add' (remove v s k i).symm]
      exact le_mul_of_one_le_left (nonnegative v _ k (fun x hx =>
        le_trans zero_le_one (unit x (mem_erase.mp hx).2))) (unit i hi)
    _ = _ := by rw [count, Nat.cast_succ]


theorem pair (s : Finset ι) (k : ℕ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i)
    (unit : ∀ t ∈ s, 1 ≤ v t)
    (c : ℝ) (bound : ∑ t ∈ (s.erase i).erase j, v t ≤ 124 * c)
    (card : s.card = 126) (range : k ≤ 29) :
    ((k : ℝ)+1)*(125-k)*total v s (k+1) ≤
      ((125-k)*(124-k)*c + ((k : ℝ)+1)*(125-k)*(v i+v j)
      + ((k : ℝ)+1)*k*(v i*v j)) * total v ((s.erase i).erase j) k := by
  let u := (s.erase i).erase j
  have mem : j ∈ s.erase i := mem_erase.mpr ⟨ne,hj⟩
  have siz : u.card = 124 := by
    unfold u
    rw [card_erase_of_mem mem, card_erase_of_mem hi, card]
  have units : ∀ t ∈ u, 1 ≤ v t := fun t ht =>
    unit t (mem_erase.mp (mem_erase.mp ht).2).2
  have pos : ∀ t ∈ u, 0 ≤ v t := fun t ht => zero_le_one.trans (units t ht)
  have cap : (k : ℝ) ≤ 29 := by exact_mod_cast range
  have small : ((k : ℝ)+1)*total v u (k+1) ≤ (124-k)*c*total v u k := by
    have one := upper v u k pos
    rw [siz] at one
    push_cast at one
    have two := mul_le_mul_of_nonneg_left bound (show 0 ≤ 124-(k : ℝ) by linarith)
    change (124-(k : ℝ)) * (∑ t ∈ u, v t) ≤ _ at two
    linarith only [one, mul_le_mul_of_nonneg_right two (nonnegative v u k pos)]
  have rise : (125-(k : ℝ))*selected v (s.erase i) k j ≤
      (k : ℝ)*v j*total v u k := by
    cases k with
    | zero => simp [selected, sum_filter]
    | succ r =>
      have two := lower v u r units
      rw [siz] at two
      push_cast at two
      rw [includeOne v _ r mem]
      push_cast
      change (125-((r : ℝ)+1))*(v j*total v u r) ≤ _
      linarith only [mul_le_mul_of_nonneg_left two (zero_le_one.trans (unit j hj))]
  rw [← remove v s (k+1) i, includeOne v s k hi,
      ← remove v (s.erase i) k j, ← remove v (s.erase i) (k+1) j, includeOne v _ k mem]
  change _ * (_ * (_ + total v u k) + (v j*total v u k + total v u (k+1))) ≤ _ * total v u k
  have first := mul_le_mul_of_nonneg_left small (show 0 ≤ 125-(k : ℝ) by linarith)
  have second := mul_le_mul_of_nonneg_left rise (mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity)
    (zero_le_one.trans (unit i hi)))
  linarith only [first, second]


noncomputable def denom (k a g : ℝ) := 15750*(1+a) + 252*(k+1)*g + (k+1)*k*g^2

omit [DecidableEq ι] in
theorem estimate (k a g p q : ℝ) (lo : 0 ≤ k) (hi : k ≤ 29) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hp : p ≤ 1+g) (hq : q ≤ 1+g) (pos : 0 ≤ q) :
    (125-k)*(124-k)*(1+126*a/124) + (k+1)*(125-k)*(p+q) + (k+1)*k*(p*q) ≤
      denom k a g := by
  have one := mul_le_mul_of_nonneg_left (add_le_add hp hq)
    (mul_nonneg (show 0 ≤ k+1 by linarith) (show 0 ≤ 125-k by linarith))
  have two := mul_le_mul_of_nonneg_left (mul_le_mul hp hq pos (by linarith))
    (mul_nonneg (show 0 ≤ k+1 by linarith) lo)
  have three := mul_nonneg (mul_nonneg lo (show 0 ≤ 249-k by linarith)) ha
  unfold denom
  linarith only [one,two,three,hg,mul_nonneg lo hg]

theorem penalty (s : Finset ι) (k : ℕ) (a g : ℝ)
    (card : s.card = 126) (range : k ≤ 29)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (unit : ∀ t ∈ s, 1 ≤ v t)
    (cap : ∀ t ∈ s, v t ≤ 1 + g) (sum : ∑ t ∈ s, v t ≤ 126*(1+a)) :
    126 * ((k : ℝ)+2) * total v s (k+2) ≤
      (125-(k : ℝ)) * (∑ i ∈ s, v i) * total v s (k+1)
      - (((k : ℝ)+1)*(125-k)*total v s (k+1)/denom k a g) *
      (126 * (∑ i ∈ s, v i * v i) - (∑ i ∈ s, v i)^2) := by
  have lo : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hi : (k : ℝ) ≤ 29 := by exact_mod_cast range
  have bound := recurrence v s k (((k : ℝ)+1)*(125-k)*total v s (k+1)/denom k a g)
    (by
      intro i hi' j hj ne
      have mem : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
      have first := pair v s k hi' hj (Ne.symm ne) unit (1+126*a/124)
        (by linarith only [sum,add_sum_erase _ v hi', add_sum_erase _ v mem,
          unit i hi',unit j hj]) card range
      rw [div_le_iff₀ (show 0 < denom k a g by unfold denom; positivity),mul_comm (total ..)]
      exact first.trans (mul_le_mul_of_nonneg_right
        (estimate k a g _ _ lo hi ha hg (cap i hi') (cap j hj) (zero_le_one.trans (unit j hj)))
        (nonnegative v _ k fun t ht => zero_le_one.trans (unit t
          (mem_erase.mp (mem_erase.mp ht).2).2))))
  rw [card] at bound
  push_cast at bound
  linarith only [bound]

end PooledCost.FinitePopulation
