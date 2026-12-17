import Mathlib

open Finset Real

namespace Residue

variable {ι : Type*}

noncomputable def elementary (f : ι → ℝ) (s : Finset ι) (k : ℕ) :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i

theorem nonnegative (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) (k : ℕ) :
    0 ≤ elementary f s k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hf i

variable [DecidableEq ι]

theorem adjoining (f : ι → ℝ) (s : Finset ι) (k : ℕ) (i : ι) (hi : i ∉ s) :
    elementary f (insert i s) (k+1) = elementary f s (k+1) + f i * elementary f s k := by
  have absent (t) (ht : t ∈ s.powersetCard k) : i ∉ t :=
    fun h => hi ((mem_powersetCard.mp ht).1 h)
  have disj : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    rw [disjoint_left]
    intro t ht hu
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self i u))
  have inj : Set.InjOn (insert i) (↑(s.powersetCard k) : Set (Finset ι)) := by
    intro a ha b hb e
    have eq := congrArg (fun u : Finset ι => u.erase i) e
    simpa only [erase_insert (absent a ha), erase_insert (absent b hb)] using eq
  unfold elementary
  rw [powersetCard_succ_insert hi, sum_union disj, sum_image inj, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (absent t ht)

theorem absentSum (f : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, elementary f (s.erase i) k = ((s.card-k : ℕ) : ℝ) * elementary f s k := by
  have piece (i : ι) : (s.erase i).powersetCard k =
      (s.powersetCard k).filter (fun t => i ∉ t) := by
    ext t
    simp only [mem_powersetCard, mem_filter, subset_iff]
    simp only [mem_erase]
    grind
  unfold elementary
  simp_rw [piece, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  rw [← sum_filter, show s.filter (fun i => i ∉ t) = s \ t by ext; simp, sum_const,
    nsmul_eq_mul, card_sdiff_of_subset sub, card]

theorem weightedSum (f : ι → ℝ) (s : Finset ι) (k : ℕ) (hk : k < s.card) :
    ∑ i ∈ s, f i * elementary f (s.erase i) k = (k+1:ℝ) * elementary f s (k+1) := by
  have term (i : ι) (hi : i ∈ s) : f i * elementary f (s.erase i) k =
      elementary f s (k+1) - elementary f (s.erase i) (k+1) := by
    have h := adjoining f (s.erase i) k i (notMem_erase _ _)
    rw [insert_erase hi] at h
    linarith
  rw [sum_congr rfl term, sum_sub_distrib, absentSum, sum_const, nsmul_eq_mul,
    Nat.cast_sub hk, Nat.cast_succ]
  ring

theorem anti (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) (k : ℕ)
    (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
    (f i-f j)*(elementary f (s.erase i) k-elementary f (s.erase j) k) ≤ 0 := by
  by_cases same : i = j
  · simp [same]
  cases k with
  | zero => simp [elementary]
  | succ k =>
    have a := adjoining f ((s.erase i).erase j) k j (notMem_erase _ _)
    have b := adjoining f ((s.erase j).erase i) k i (notMem_erase _ _)
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm same,hj⟩)] at a
    rw [insert_erase (mem_erase.mpr ⟨same,hi⟩), erase_right_comm] at b
    rw [a,b]
    linarith only [mul_nonneg (sq_nonneg (f i-f j)) (nonnegative f hf ((s.erase i).erase j) k)]

theorem layerStep (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) (k : ℕ) (hk : k < s.card) :
    s.card * ((k+1:ℝ) * elementary f s (k+1)) ≤
      (∑ i ∈ s, f i) * (((s.card-k : ℕ) : ℝ) * elementary f s k) := by
  let g := fun i => elementary f (s.erase i) k
  have h : ∑ i ∈ s, ∑ j ∈ s,
      (f i*g i - f i*g j - g i*f j + f j*g j) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    apply sum_nonpos
    intro j hj
    have u := anti f hf s k i j hi hj
    unfold g
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_mul] at h
  rw [← weightedSum f s k hk, ← absentSum f s k]
  change (s.card:ℝ) * ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i
  linarith only [h]

theorem maclaurin (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) (k : ℕ)
    (hk : k ≤ s.card) :
    elementary f s k ≤ (s.card.choose k:ℝ)*((∑ i ∈ s, f i) / s.card)^k := by
  induction k with
  | zero => simp [elementary]
  | succ k ih =>
    have pos : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
    have hp : (0:ℝ) < s.card * (k+1:ℝ) := by positivity
    have total := sum_nonneg (s := s) (fun i _ => hf i)
    have e : (s.card.choose (k+1):ℝ) * (k+1:ℝ) =
        (s.card.choose k:ℝ) * ((s.card-k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq s.card k
    apply le_of_mul_le_mul_left _ hp
    rw [mul_assoc]
    refine (layerStep f hf s k hk).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg (s.card-k))) total).trans ?_
    rw [pow_succ]
    field_simp
    linear_combination -((∑ i ∈ s, f i)*((∑ i ∈ s, f i)/(s.card:ℝ))^k)*e

theorem productExp (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) (k : ℕ)
    (hk : k ≤ s.card) (hn : 0 < s.card) :
    elementary f s k ≤ (s.card.choose k:ℝ) *
      exp (-(k:ℝ)/s.card * ∑ i ∈ s, (1-f i)) := by
  have h : (0:ℝ) < s.card := by exact_mod_cast hn
  apply (maclaurin f hf s k hk).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hn' := sum_nonneg (s := s) (fun i _ => hf i)
  have bound : (∑ i ∈ s, f i) / (s.card:ℝ) ≤ exp ((∑ i ∈ s, f i) / (s.card:ℝ)-1) := by
    linarith [Real.add_one_le_exp ((∑ i ∈ s, f i) / (s.card:ℝ)-1)]
  apply (pow_le_pow_left₀ (div_nonneg hn' h.le) bound k).trans
  rw [← exp_nat_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact le_of_eq (congrArg Real.exp (by field_simp; ring))

theorem layerLoss (t m a : ℝ) (ht : 0 ≤ t) (hm : m ≤ 239/1000*t) (h : m ≤ a) :
    exp m ≤ 1+239/1000*t*exp a := by
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-m)) (exp_pos m).le
  rw [← exp_add, neg_add_cancel, exp_zero] at e
  linarith only [e, mul_le_mul_of_nonneg_right hm (exp_pos m).le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (show 0 ≤ 239/1000*t by positivity)]

theorem leadingLayer (t v : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 114) (hv' : v ≤ 36/10) :
    exp (-(7/1000)*t-49/1000*v) + t/400 ≤ exp (-(49/1000)*v) := by
  have a : exp (-(7/1000)*t) + t/320 ≤ 1 := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (7/1000*t)) (exp_pos (-(7/1000)*t)).le
    rw [← exp_add, show (7:ℝ)/1000*t + -(7/1000)*t = 0 by ring, exp_zero] at e
    apply le_of_mul_le_mul_left _ (show 0 < (7:ℝ)/1000*t+1 by positivity)
    linarith only [e, mul_le_mul_of_nonneg_right ht' ht,ht]
  have b : 4/5 ≤ exp (-(49/1000)*v) := by linarith [add_one_le_exp (-(49/1000)*v)]
  rw [show -(7/1000:ℝ)*t-49/1000*v = -(7/1000)*t + -(49/1000)*v by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right a (exp_pos (-(49/1000)*v)).le,
    mul_le_mul_of_nonneg_left b ht]

theorem allLayers (t v p : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 114) (hv : 0 ≤ v) (hv' : v ≤ 36/10)
    (endpoint : 88/100*exp (-(49/1000)* (36/10)) + 12/100*exp (19/100*(36/10)) ≤ 1)
    (cost : p ≤ 88/100*exp (-(7/1000)*t-49/1000*v) + (12/100+t/6000)*exp (19/100*v)) :
    p ≤ 1 := by
  have chord (r : ℝ) : exp (r*v) ≤ (1-10*v/36) + (10*v/36)*exp (r*(36/10)) := by
    have s := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (r*(36/10)))
      (show 0 ≤ 1-10*v/36 by linarith) (show 0 ≤ 10*v/36 by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at s
    rwa [show 10*v/36*(r*(36/10)) = r*v by ring] at s
  have small : exp (19/100*v) ≤ 4 := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (-(19/100*v))) (exp_pos (19/100*v)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at e
    linarith only [e,mul_le_mul_of_nonneg_right hv' (exp_pos (19/100*v)).le, exp_pos (19/100*v)]
  linarith only [ht,cost, leadingLayer t v ht ht' hv',mul_le_mul_of_nonneg_left small ht,
    chord (-(49/1000)), chord (19/100),mul_le_mul_of_nonneg_left endpoint hv]

end Residue
