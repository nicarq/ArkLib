import OverflowLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Entropy

variable {A H : Type} [Fintype A] [Nonempty A] [Fintype H]

private theorem calibration_gap {u s : ℝ} (hu : 0 ≤ u) (hs : u < s) (hs' : s ≤ 1) :
    ∃ b r : ℝ, 0 < b ∧ 0 ≤ r ∧
      Real.log (1+b*u) < r * Real.log (1+b) ∧ b*r < b/(1+b)*s := by
  let b := (s-u)/4
  let r := (s+u)/2
  have hb : 0 < b := by unfold b; linarith
  have hr : 0 ≤ r := by unfold r; linarith
  have h₁ : u * (1+b) < r := by
    have h := mul_le_mul_of_nonneg_right (hs.le.trans hs') hb.le
    unfold r b at *
    linarith
  have h₂ : r * (1+b) < s := by
    have h := mul_le_mul_of_nonneg_right (show r ≤ 1 by unfold r; linarith) hb.le
    unfold r b at *
    linarith
  have hd : 0 < 1+b := by positivity
  refine ⟨b,r,hb,hr,?_,?_⟩
  · have ha := Real.log_le_sub_one_of_pos (show 0 < 1+b*u by positivity)
    have hc : b / (1+b) ≤ Real.log (1+b) := by
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos hd)
      field_simp
      ring
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hc hr)
    refine lt_of_le_of_lt (ha.trans (le_of_eq (by ring : 1+b*u-1 = b*u))) ?_
    rw [← mul_div_assoc, lt_div_iff₀ hd]
    nlinarith only [mul_lt_mul_of_pos_left h₁ hb]
  rw [div_mul_eq_mul_div b (1+b) s, lt_div_iff₀ hd]
  nlinarith only [mul_lt_mul_of_pos_left h₂ hb]

private theorem table_size {u s : ℝ} (hu : 0 ≤ u) (hs : u < s) (hs' : s ≤ 1)
    (k : ℕ) : ∃ (n m : ℕ) (b : ℝ), 0 < b ∧ 4 * (1 + b*u)^n ≤ (1+b)^m ∧
      (k:ℝ) * Real.exp (b*m - n*(b/(1+b)*s)) ≤ 1/2 := by
  obtain ⟨b,r,hb,hr,h₁,h₂⟩ := calibration_gap hu hs hs'
  obtain ⟨n,hn⟩ := exists_nat_gt (max
    ((Real.log 4 + Real.log (1+b)) / (r * Real.log (1+b) - Real.log (1+b*u)))
    (Real.log (2*(k+1:ℝ)) / (b/(1+b)*s - b*r)))
  obtain ⟨a,c⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (sub_pos.mpr h₁)] at a
  rw [div_lt_iff₀ (sub_pos.mpr h₂)] at c
  let m := ⌊(n:ℝ)*r⌋₊
  have low : (n:ℝ)*r < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have high : (m:ℝ) ≤ (n:ℝ)*r := Nat.floor_le (by positivity)
  refine ⟨n,m,b,hb,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have g := Real.log_pos (show 1 < 1+b by linarith)
    nlinarith only [a, mul_lt_mul_of_pos_right low g]
  have hh : b*m - n*(b/(1+b)*s) ≤ -Real.log (2*(k+1:ℝ)) := by
    nlinarith only [c, mul_le_mul_of_nonneg_left high hb.le]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (Nat.cast_nonneg k)).trans ?_
  rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem exponential_lower {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.exp (-(b*y)) ≤ 1 - b/(1+b)*y := by
  rw [Real.exp_neg]
  refine (one_div_le_one_div_of_le (by positivity : 0 < b*y+1)
    (Real.add_one_le_exp (b*y)) |>.trans ?_) |>.trans' (one_div _).symm.le
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg b) (mul_nonneg hy (sub_nonneg.mpr hy'))]

private theorem mask_tail (v : A → ℝ) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1)
    {s b : ℝ} (hs : s ≤ mean v) (hb : 0 < b) (n m : ℕ) :
    (mean fun t : Fin n → A => if (∑ i, v (t i)) < m then (1:ℝ) else 0) ≤
      Real.exp (b*m - n*(b/(1+b)*s)) := by
  let f := fun a => 1 - b/(1+b)*v a
  have hp (a : A) := (Real.exp_pos _).le.trans (exponential_lower hb (hv a).1 (hv a).2)
  have ht (t : Fin n → A) : (if ∑ i, v (t i) < m then (1:ℝ) else 0) ≤
      Real.exp (b*m) * ∏ i, f (t i) := by
    split
    next h =>
      have h' := mul_le_mul_of_nonneg_left h.le hb.le
      have e : 1 ≤ Real.exp (b*m + -(b*∑ i, v (t i))) :=
        Real.one_le_exp_iff.mpr (by linarith)
      rw [Real.exp_add, mul_sum, ← sum_neg_distrib, Real.exp_sum] at e
      exact e.trans (mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun _ _ => by positivity)
          (fun i _ => exponential_lower hb (hv _).1 (hv _).2)) (by positivity))
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => hp _)
  have h := mean_mono ht
  rw [mean_scale, mean_mul_prod] at h
  rw [sub_eq_add_neg, Real.exp_add, ← mul_neg, Real.exp_nat_mul]
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((mean_const (α := A) 0).ge.trans (mean_mono hp)) ?_ n) (by positivity))
  rw [mean_sub, mean_const, mean_scale]
  have hy := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b/(1+b))
  exact le_trans (by linarith only [hy]) (Real.add_one_le_exp _)

private theorem common_tables (v : H → A → ℝ) (hv : ∀ h a, 0 ≤ v h a ∧ v h a ≤ 1)
    {u s : ℝ} (hu : 0 ≤ u) (hs : u < s) (hs' : s ≤ 1) :
    ∃ (n m : ℕ) (b : ℝ) (density : (Fin n → A) → ℝ),
      0 < b ∧ 4 * (1+b*u)^n ≤ (1+b)^m ∧ mean density = 1 ∧
      (∀ t, 0 ≤ density t ∧ density t ≤ 2) ∧
      ∀ h, s ≤ mean (v h) → ∀ t, 0 < density t → (m:ℝ) ≤ ∑ i, v h (t i) := by
  obtain ⟨n,m,b,hb,hcal,hsmall⟩ := table_size hu hs hs' (Fintype.card H)
  let T := Fin n → A
  let hit := fun h (t : T) => if s ≤ mean (v h) ∧ ∑ i, v h (t i) < m then (1:ℝ) else 0
  let pass := fun t : T => if ∀ h, hit h t = 0 then (1:ℝ) else 0
  have upper (h : H) : mean (hit h) ≤ Real.exp (b*m - n*(b/(1+b)*s)) := by
    by_cases e : s ≤ mean (v h)
    · simpa only [hit, e, true_and] using mask_tail (v h) (hv h) e hb n m
    simp only [hit, e, false_and, ↓reduceIte, mean_const]
    positivity
  have total (t : T) : 1 - pass t ≤ ∑ h, hit h t := by
    have nn (h : H) : 0 ≤ hit h t := by unfold hit; split <;> norm_num
    unfold pass
    split
    · rw [sub_self]
      exact sum_nonneg fun h _ => nn h
    next fail =>
      push Not at fail
      obtain ⟨h,he⟩ := fail
      refine le_trans ?_ (single_le_sum (f := fun j => hit j t) (fun j _ => nn j) (mem_univ h))
      unfold hit at he ⊢
      split
      · norm_num
      next hno => simp [hno] at he
  have big : 1/2 ≤ mean pass := by
    have a := mean_mono total
    rw [mean_sub, mean_const, show (mean fun t => ∑ h, hit h t) = ∑ h, mean (hit h) by
      simp only [mean, mul_sum]; rw [sum_comm]] at a
    have e := sum_le_sum (s := univ) fun h _ => upper h
    rw [sum_const, card_univ, nsmul_eq_mul] at e
    linarith only [a,e,hsmall]
  have pos : 0 < mean pass := by linarith
  refine ⟨n,m,b,fun t => (mean pass)⁻¹ * pass t,hb,hcal,
    (mean_scale _ pass).trans (inv_mul_cancel₀ pos.ne'),?_,?_⟩
  · intro t
    have hp : 0 ≤ pass t ∧ pass t ≤ 1 := by unfold pass; split <;> norm_num
    exact ⟨mul_nonneg (by positivity) hp.1, by
      dsimp only
      rw [inv_mul_eq_div, div_le_iff₀ pos]
      linarith only [hp.2, big]⟩
  intro h hgood t ht
  by_contra! bad
  have no : ¬ ∀ h, hit h t = 0 := fun e => by
    simpa [hit,hgood,bad] using e h
  simp [pass, no] at ht

private def flagged (block : H → Prop) (p : H → Prop) :=
  mean fun h => if block h then if p h then (1:ℝ) else 0 else 0

private def reserve (block : H → Prop) :=
  mean fun h => if block h then (1:ℝ) / 2^148 else 0

private def tables (v : H → A → ℝ) (block active : H → Prop) (u : ℝ) :=
  ∃ (n m : ℕ) (b cap : ℝ) (density : (Fin n → A) → ℝ) (loss : H → (Fin n → A) → ℝ),
    0 ≤ b ∧ 0 ≤ cap ∧ 2 * cap * (1+b*u)^n ≤ (1+b)^m ∧
    mean density = 1 ∧ (∀ t, density t ≤ cap) ∧ (∀ h t, 0 ≤ loss h t) ∧
    (∀ t, (mean fun h => if block h then loss h t else 0) ≤ density t * reserve block) ∧
    ∀ h, block h → active h → ∀ t, density t ≤ loss h t ∨ (m:ℝ) ≤ ∑ i, v h (t i)

private theorem common_gap {u : ℝ} (hu : u < 1) (f : H → ℝ) :
    ∃ s, u < s ∧ s ≤ 1 ∧ ∀ h, u < f h → s ≤ f h := by
  let points := insert (1:ℝ) (univ.image fun h => if u < f h then f h else 1)
  have hp : points.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨points.min' hp, ?_, min'_le _ _ (mem_insert_self _ _), ?_⟩
  · have hm := min'_mem points hp
    rcases mem_insert.mp hm with he | he
    · exact he.symm ▸ hu
    obtain ⟨h,_,hh⟩ := mem_image.mp he
    rw [← hh]
    split <;> assumption
  intro h hh
  apply min'_le
  exact mem_insert_of_mem (mem_image.mpr ⟨h, mem_univ h, ite_eq_left hh⟩)

private theorem tables_of_quantile (v : H → A → ℝ)
    (hv : ∀ h a, 0 ≤ v h a ∧ v h a ≤ 1) (block active : H → Prop)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (budget : flagged block (fun h => active h ∧ mean (v h) ≤ u) ≤ reserve block) :
    tables v block active u := by
  obtain ⟨s,hs,hs',gap⟩ := common_gap hu' (fun h => mean (v h))
  obtain ⟨n,m,b,d,hb,cal,mass,hd,all⟩ := common_tables v hv hu hs hs'
  let bad := fun h => active h ∧ mean (v h) ≤ u
  let l := fun h t => if bad h then d t else 0
  refine ⟨n,m,b,2,d,l,hb.le,by norm_num,?_,mass,fun t => (hd t).2,?_,?_,?_⟩
  · rw [show (2:ℝ)*2=4 by norm_num]
    exact cal
  · intro h t
    unfold l
    split
    · exact (hd t).1
    exact le_rfl
  · intro t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (hd t).1)
    unfold flagged
    rw [← mean_scale]
    apply mean_mono
    intro h
    simp [l, bad, mul_ite]
  intro h _ ha t
  by_cases hc : mean (v h) ≤ u
  · left
    simp [l,bad,ha,hc]
  rcases (hd t).1.eq_or_lt with z | p
  · left
    simp [l,bad,z]
  exact Or.inr (all h (gap h (lt_of_not_ge hc)) t p)

omit [Nonempty A] in
private theorem log_score (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mass : mean w = 1) (hf : ∀ a, 0 < f a) (price : mean f ≤ 1) :
    (mean fun a => w a * Real.log (f a)) ≤ mean fun a => w a * Real.log (w a) := by
  have one (a : A) : w a * Real.log (f a) - w a * Real.log (w a) ≤ f a - w a := by
    rcases (hw a).eq_or_lt with z | pos
    · simpa [← z] using (hf a).le
    have h := Real.log_le_sub_one_of_pos (div_pos (hf a) pos)
    rw [Real.log_div (hf a).ne' pos.ne'] at h
    have hx := mul_le_mul_of_nonneg_right h pos.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ pos.ne'] at hx
    linarith only [hx]
  have h := mean_mono one
  rw [mean_sub, mean_sub, mass] at h
  linarith only [h,price]

private theorem score_factor {y u b : ℝ} (hy : 0 ≤ y ∧ y ≤ 1)
    (hu : 0 ≤ u) (hb : 0 < b) :
    Real.log (1+b) * y - Real.log (1+b*u) ≤ Real.log ((1+b*y)/(1+b*u)) := by
  have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ b) hy.1 hy.2
  rw [Real.rpow_def_of_pos (by positivity)] at h
  rw [Real.log_div (by have := hy.1; positivity) (by positivity)]
  have e := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, mul_comm y] at e
  exact sub_le_sub e le_rfl

private theorem mask_entropy_bound (v : A → ℝ) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1)
    {u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) (small : mean v ≤ u)
    (n : ℕ) (w : (Fin n → A) → ℝ) (hw : ∀ t, 0 ≤ w t) (mass : mean w = 1) :
    (mean fun t => w t * (Real.log (1+b) * (∑ i, v (t i)) - n*Real.log (1+b*u))) ≤
      mean fun t => w t * Real.log (w t) := by
  let f := fun a => (1+b*v a)/(1+b*u)
  have hf (a : A) : 0 < f a := by
    have := (hv a).1
    unfold f
    positivity
  have h : mean f ≤ 1 := by
    unfold f
    simp only [div_eq_inv_mul, mean_scale, mean_add, mean_const]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left small hb.le)
  have price : (mean fun t : Fin n → A => ∏ i, f (t i)) ≤ 1 := by
    rw [mean_mul_prod]
    exact pow_le_one₀ ((mean_const (α := A) 0).ge.trans (mean_mono fun a => (hf a).le)) h
  refine le_trans (mean_mono ?_) (log_score w _ hw mass
    (fun t => prod_pos fun _ _ => hf _) price)
  intro t
  apply mul_le_mul_of_nonneg_left _ (hw t)
  rw [Real.log_prod (fun i _ => (hf (t i)).ne')]
  have hs := sum_le_sum (s := univ) fun i _ => score_factor (hv (t i)) hu hb
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

private theorem mask_entropy_iff (v : A → ℝ) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    u < mean v ↔ ∃ (n : ℕ) (b : ℝ) (w : (Fin n → A) → ℝ),
      0 < b ∧ (∀ t, 0 ≤ w t) ∧ mean w = 1 ∧
      (mean fun t => w t * Real.log (w t)) <
      mean fun t => w t * (Real.log (1+b) * (∑ i, v (t i)) - n*Real.log (1+b*u)) := by
  constructor
  · intro hs
    have h := (mean_mono fun a => (hv a).2).trans_eq (mean_const _)
    obtain ⟨b,r,hb,_,left,right⟩ := calibration_gap hu hs h
    have hr : r < mean v := by
      apply lt_of_mul_lt_mul_left _ hb.le
      exact right.trans_le (mul_le_mul_of_nonneg_right
        (div_le_self hb.le (by linarith)) (hu.trans hs.le))
    refine ⟨1,b,fun _ => 1,hb,fun _ => zero_le_one,mean_const _,?_⟩
    have e : (mean fun t : Fin 1 → A => v (t 0)) = mean v := by
      simpa only [Fin.prod_univ_one, pow_one] using mean_mul_prod 1 v
    simp only [Real.log_one, one_mul, Fin.sum_univ_one, Nat.cast_one,
      mean_sub, mean_scale, e, mean_const]
    exact sub_pos.mpr (left.trans_le (by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left hr.le (Real.log_nonneg (by linarith))))
  rintro ⟨n,b,w,hb,hw,mass,hit⟩
  exact lt_of_not_ge fun small => hit.not_ge (mask_entropy_bound v hv hu hb small n w hw mass)

end AkitaOriginal.Stock.Entropy
