import Pool.FinitePopulation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace PooledCost.ShiftedSubset

open Finset FinitePopulation

variable {ι : Type} [DecidableEq ι]

theorem double (v : ι → ℝ) (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i) :
    total v s 31 = total v ((s.erase i).erase j) 31 +
      (v i + v j) * total v ((s.erase i).erase j) 30 +
      v i * v j * total v ((s.erase i).erase j) 29 := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ne, hj⟩
  rw [← remove v s 31 i, includeOne v s 30 hi, ← remove v (s.erase i) 31 j,
    includeOne v _ 30 hj', ← remove v (s.erase i) 30 j, includeOne v _ 29 hj']
  ring

theorem price (v : ι → ℝ) (s : Finset ι) (d : ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i) (hs : s.card = 126)
    (h : ∀ t ∈ s, 1 ≤ v t)
    (cap : 95 * ((∑ t ∈ s, v t) - 2) ≤ 30 * 124 * d) :
    total v ((s.erase i).erase j) 30 ≤ d * total v ((s.erase i).erase j) 29 := by
  let u := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ne, hj⟩
  have hu : u.card = 124 := by
    unfold u
    rw [card_erase_of_mem hj', card_erase_of_mem hi, hs]
  have pos : ∀ t ∈ u, 0 ≤ v t := fun t ht =>
    zero_le_one.trans (h t (mem_erase.mp (mem_erase.mp ht).2).2)
  have sub : 95 * (∑ t ∈ u, v t) ≤ 30 * 124 * d := by
    rw [← add_sum_erase s v hi, ← add_sum_erase (s.erase i) v hj'] at cap
    unfold u
    linarith only [cap, h i hi, h j hj]
  have b := upper v u 29 pos
  rw [hu] at b
  norm_num at b
  change total v u 30 ≤ d * total v u 29
  linarith only [b, mul_le_mul_of_nonneg_right sub (nonnegative v u 29 pos)]

theorem fixPair (x y t d : ℝ) (hd : 0 ≤ d) (hx : 1 ≤ x) (hxt : x < t) (hty : t < y) :
    ∃ z : ℝ, 1 ≤ z ∧ t + z ≤ x + y ∧ (t+d)*(z+d) = (x+d)*(y+d) := by
  have ht : 0 < t+d := by linarith
  refine ⟨(x+d)*(y+d)/(t+d)-d, ?_, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ ht]
    exact mul_le_mul (by linarith) (by linarith) ht.le (by linarith)
  · rw [← add_sub_assoc, sub_le_iff_le_add, add_comm t, ← le_sub_iff_add_le,
      div_le_iff₀ ht]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxt.le) (sub_nonneg.mpr hty.le)]
  · rw [sub_add_cancel, mul_div_cancel₀ _ ht.ne']

theorem improves (v w : ι → ℝ) (s : Finset ι) (d : ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i) (hs : s.card = 126)
    (h : ∀ t ∈ s, 1 ≤ v t)
    (cap : 95 * ((∑ t ∈ s, v t) - 2) ≤ 30 * 124 * d)
    (same : ∀ k ∈ (s.erase i).erase j, w k = v k)
    (smaller : w i + w j ≤ v i + v j)
    (balance : (w i+d)*(w j+d) = (v i+d)*(v j+d)) :
    total v s 31 ≤ total w s 31 := by
  let u := (s.erase i).erase j
  have fixed : ∀ r, total w u r = total v u r := by
    intro r
    unfold total
    refine sum_congr rfl fun b hb => prod_congr rfl fun k hk => ?_
    exact same k ((mem_powersetCard.mp hb).1 hk)
  have val : (v i + v j - (w i + w j))*d = w i * w j - v i * v j := by
    linarith only [balance]
  have gain := mul_le_mul_of_nonneg_left (price v s d hi hj ne hs h cap)
    (sub_nonneg.mpr smaller)
  rw [← mul_assoc _ d, val] at gain
  rw [double v s hi hj ne, double w s hi hj ne, fixed 31, fixed 30, fixed 29]
  unfold u
  linarith only [gain]

omit [DecidableEq ι] in
theorem opposite (v : ι → ℝ) (s : Finset ι) (d t : ℝ) (hd : 0 ≤ d) (ht : 1 ≤ t)
    (h : ∀ i ∈ s, 1 ≤ v i)
    (logs : (∑ i ∈ s, Real.log (v i+d)) = ∑ _ ∈ s, Real.log (t+d))
    (hit : ¬∀ i ∈ s, v i = t) :
    (∃ i ∈ s, v i < t) ∧ (∃ j ∈ s, t < v j) := by
  have pos : ∀ i ∈ s, 0 < v i+d := by
    intro i hi
    linarith only [hd, h i hi]
  push Not at hit
  obtain ⟨k,hk,ne⟩ := hit
  constructor
  · by_contra! bad
    have l : ∀ i ∈ s, Real.log (t+d) ≤ Real.log (v i+d) :=
      fun i hi => Real.log_le_log (by linarith) (add_le_add_left (bad i hi) d)
    have r := Real.log_lt_log (show 0 < t+d by linarith)
      (add_lt_add_left (lt_of_le_of_ne (bad k hk) ne.symm) d)
    exact (sum_lt_sum l ⟨k, hk, r⟩).ne logs.symm
  · by_contra! bad
    have l : ∀ i ∈ s, Real.log (v i+d) ≤ Real.log (t+d) :=
      fun i hi => Real.log_le_log (pos i hi) (add_le_add_left (bad i hi) d)
    have r := Real.log_lt_log (pos k hk)
      (add_lt_add_left (lt_of_le_of_ne (bad k hk) ne) d)
    exact (sum_lt_sum l ⟨k, hk, r⟩).ne logs

theorem shifted (v : ι → ℝ) (s : Finset ι) (d t : ℝ) (hd : 0 ≤ d) (ht : 1 ≤ t)
    (hs : s.card = 126) (h : ∀ i ∈ s, 1 ≤ v i)
    (cap : 95 * ((∑ i ∈ s, v i) - 2) ≤ 30 * 124 * d)
    (logs : (∑ i ∈ s, Real.log (v i+d)) = ∑ _ ∈ s, Real.log (t+d)) :
    total v s 31 ≤ (Nat.choose s.card 31 : ℝ) * t^31 := by
  classical
  by_cases equal : ∀ i ∈ s, v i = t
  · have all : total v s 31 = ∑ _ ∈ s.powersetCard 31, t^31 := by
      unfold total
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hu
      rw [← card, ← prod_const]
      exact prod_congr rfl fun i hi => equal i (sub hi)
    rw [all, sum_const, nsmul_eq_mul, card_powersetCard]
  obtain ⟨⟨i,hi,xi⟩, ⟨j,hj,yj⟩⟩ := opposite v s d t hd ht h logs equal
  have ne : j ≠ i := fun e => (xi.trans yj).ne (congrArg v e.symm)
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ne, hj⟩
  obtain ⟨z,hz,smaller,prod⟩ := fixPair (v i) (v j) t d hd (h i hi) xi yj
  let w := fun r => if r = i then t else if r = j then z else v r
  have wi : w i = t := by simp [w]
  have wj : w j = z := by simp [w,ne]
  let u := (s.erase i).erase j
  have same : ∀ r ∈ u, w r = v r := by
    intro r hr
    simp [w, (mem_erase.mp hr).1, (mem_erase.mp (mem_erase.mp hr).2).1]
  have hw : ∀ r ∈ s, 1 ≤ w r := by
    intro r hr
    unfold w
    split
    · exact ht
    · split
      · exact hz
      · exact h r hr
  have wc : 95 * ((∑ r ∈ s, w r) - 2) ≤ 30 * 124 * d := by
    rw [← add_sum_erase s w hi, ← add_sum_erase (s.erase i) w hj', wi, wj,
      sum_congr (s₁ := u) rfl same]
    rw [← add_sum_erase s v hi, ← add_sum_erase (s.erase i) v hj'] at cap
    unfold u
    linarith only [cap, smaller]
  have wl : (∑ r ∈ s, Real.log (w r+d)) = ∑ _ ∈ s, Real.log (t+d) := by
    have eq : (∑ r ∈ u, Real.log (w r+d)) = ∑ r ∈ u, Real.log (v r+d) :=
      sum_congr rfl fun r hr => by rw [same r hr]
    rw [← logs, ← add_sum_erase s _ hi, ← add_sum_erase (s.erase i) _ hj', eq, wi, wj,
      ← add_sum_erase s (fun r => Real.log (v r+d)) hi,
      ← add_sum_erase (s.erase i) (fun r => Real.log (v r+d)) hj', ← add_assoc,
      ← Real.log_mul (by linarith) (by linarith), prod,
      Real.log_mul (by linarith [h i hi]) (by linarith [h j hj]), add_assoc]
  exact (improves v w s d hi hj ne hs h cap same (by rwa [wi,wj])
    (by rwa [wi,wj])).trans (shifted w s d t hd ht hs hw wc wl)
termination_by (s.filter fun i => v i ≠ t).card
decreasing_by
  apply card_lt_card
  have subset : (s.filter fun k => w k ≠ t) ⊆ (s.filter fun k => v k ≠ t) := by
    intro r hr
    obtain ⟨hr,neq⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hr,?_⟩
    by_cases a : r = i
    · rw [a]; exact xi.ne
    by_cases b : r = j
    · rw [b]; exact yj.ne'
    exact fun e => neq ((same r (mem_erase.mpr ⟨b, mem_erase.mpr ⟨a,hr⟩⟩)).trans e)
  exact (ssubset_iff_of_subset subset).mpr ⟨i, mem_filter.mpr ⟨hi,xi.ne⟩,
    fun a => (mem_filter.mp a).2 wi⟩

end PooledCost.ShiftedSubset
