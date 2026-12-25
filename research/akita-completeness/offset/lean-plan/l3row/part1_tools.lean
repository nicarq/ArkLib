import L3RowPrelude

/-! ## Tools: tails of polynomials, the hazard step (hr.md Lemma 3.3), joint laws, domination -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

theorem coeff_smul_r (c : ℝ) (P : ℝ[X]) (n : ℕ) : (c • P).coeff n = c * P.coeff n := by simp

theorem coeff_fsum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by simp

/-! ### Upper and lower tails of a polynomial with real coefficients

A law on the integers is a polynomial: the weight of the value `v` is the coefficient of
`X ^ (v + shift)`. Sums of independent values are products. -/

/-- The weight of the exponents `≥ t`. -/
def upR (P : ℝ[X]) (t : ℕ) : ℝ := ∑ n ∈ P.support with t ≤ n, P.coeff n

/-- The weight of the exponents `≤ t`. -/
def loR (P : ℝ[X]) (t : ℕ) : ℝ := ∑ n ∈ P.support with n ≤ t, P.coeff n

theorem upR_eq (P : ℝ[X]) (t : ℕ) {s : Finset ℕ} (hs : P.support ⊆ s) :
    upR P t = ∑ n ∈ s with t ≤ n, P.coeff n := by
  unfold upR
  refine sum_subset (filter_subset_filter _ hs) fun n hn hn' => ?_
  rw [mem_filter] at hn hn'
  exact notMem_support_iff.mp fun h => hn' ⟨h, hn.2⟩

theorem loR_eq (P : ℝ[X]) (t : ℕ) {s : Finset ℕ} (hs : P.support ⊆ s) :
    loR P t = ∑ n ∈ s with n ≤ t, P.coeff n := by
  unfold loR
  refine sum_subset (filter_subset_filter _ hs) fun n hn hn' => ?_
  rw [mem_filter] at hn hn'
  exact notMem_support_iff.mp fun h => hn' ⟨h, hn.2⟩

theorem upR_add (P Q : ℝ[X]) (t : ℕ) : upR (P + Q) t = upR P t + upR Q t := by
  rw [upR_eq (P + Q) t (s := P.support ∪ Q.support) support_add,
    upR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    upR_eq Q t (s := P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  simp only [coeff_add]

theorem loR_add (P Q : ℝ[X]) (t : ℕ) : loR (P + Q) t = loR P t + loR Q t := by
  rw [loR_eq (P + Q) t (s := P.support ∪ Q.support) support_add,
    loR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    loR_eq Q t (s := P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  simp only [coeff_add]

theorem upR_zero (t : ℕ) : upR 0 t = 0 := by simp [upR]

theorem loR_zero (t : ℕ) : loR 0 t = 0 := by simp [loR]

/-- `upR · t` as an additive map. -/
def upHom (t : ℕ) : ℝ[X] →+ ℝ := AddMonoidHom.mk' (fun P => upR P t) fun P Q => upR_add P Q t

/-- `loR · t` as an additive map. -/
def loHom (t : ℕ) : ℝ[X] →+ ℝ := AddMonoidHom.mk' (fun P => loR P t) fun P Q => loR_add P Q t

theorem upR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℕ) :
    upR (∑ i ∈ s, f i) t = ∑ i ∈ s, upR (f i) t := map_sum (upHom t) f s

theorem loR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℕ) :
    loR (∑ i ∈ s, f i) t = ∑ i ∈ s, loR (f i) t := map_sum (loHom t) f s

theorem upR_smul (c : ℝ) (P : ℝ[X]) (t : ℕ) : upR (c • P) t = c * upR P t := by
  rw [upR_eq (c • P) t (support_smul c P), upR, mul_sum]
  simp only [coeff_smul_r]

theorem loR_smul (c : ℝ) (P : ℝ[X]) (t : ℕ) : loR (c • P) t = c * loR P t := by
  rw [loR_eq (c • P) t (support_smul c P), loR, mul_sum]
  simp only [coeff_smul_r]

theorem support_X_pow_sub (n : ℕ) : ((X : ℝ[X]) ^ n).support ⊆ {n} := by
  rw [support_X_pow]

theorem upR_X_pow (n t : ℕ) : upR ((X : ℝ[X]) ^ n) t = if t ≤ n then 1 else 0 := by
  rw [upR_eq _ t (support_X_pow_sub n), sum_filter, sum_singleton, coeff_X_pow_self]

theorem loR_X_pow (n t : ℕ) : loR ((X : ℝ[X]) ^ n) t = if n ≤ t then 1 else 0 := by
  rw [loR_eq _ t (support_X_pow_sub n), sum_filter, sum_singleton, coeff_X_pow_self]

theorem support_mul_X_pow_sub (P : ℝ[X]) (j : ℕ) :
    (P * X ^ j).support ⊆ P.support.image (· + j) := by
  intro n hn
  rw [mem_support_iff, coeff_mul_X_pow'] at hn
  split_ifs at hn with h
  · exact mem_image.mpr ⟨n - j, mem_support_iff.mpr hn, Nat.sub_add_cancel h⟩
  · exact absurd rfl hn

theorem upR_mul_X_pow (P : ℝ[X]) (j t : ℕ) : upR (P * X ^ j) t = upR P (t - j) := by
  rw [upR_eq _ t (support_mul_X_pow_sub P j), sum_filter,
    sum_image fun a _ b _ h => Nat.add_right_cancel h, upR, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_mul_X_pow]
  simp only [Nat.sub_le_iff_le_add]

theorem loR_mul_X_pow (P : ℝ[X]) (j t : ℕ) :
    loR (P * X ^ j) t = if j ≤ t then loR P (t - j) else 0 := by
  rw [loR_eq _ t (support_mul_X_pow_sub P j), sum_filter,
    sum_image fun a _ b _ h => Nat.add_right_cancel h]
  split_ifs with h
  · rw [loR, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_mul_X_pow]
    simp only [Nat.le_sub_iff_add_le h]
  · refine sum_eq_zero fun m _ => ?_
    have hm : ¬ m + j ≤ t := by omega
    simp only [hm, ↓reduceIte]

/-- The tail of a product, by the value of the second factor. -/
theorem upR_mul (P Y : ℝ[X]) (t : ℕ) : upR (P * Y) t = Y.sum fun j a => a * upR P (t - j) := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, upR_add, hp, hq, sum_add_index] <;> intros <;> ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm P, mul_assoc, ← smul_eq_C_mul, upR_smul,
      upR_mul_X_pow, C_mul_X_pow_eq_monomial, sum_monomial_index]
    ring

theorem loR_mul (P Y : ℝ[X]) (t : ℕ) :
    loR (P * Y) t = Y.sum fun j a => if j ≤ t then a * loR P (t - j) else 0 := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, loR_add, hp, hq, sum_add_index]
    · intro i
      split_ifs <;> ring
    · intro a b₁ b₂
      split_ifs <;> ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm P, mul_assoc, ← smul_eq_C_mul, loR_smul,
      loR_mul_X_pow, C_mul_X_pow_eq_monomial, sum_monomial_index]
    · split_ifs <;> ring
    · split_ifs <;> ring

/-! ### Coefficientwise order -/

/-- Nonnegative coefficients. -/
def CN (P : ℝ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

/-- Coefficientwise `≤`. -/
def CLE (P Q : ℝ[X]) : Prop := ∀ n, P.coeff n ≤ Q.coeff n

theorem CLE.refl (P : ℝ[X]) : CLE P P := fun _ => le_rfl

theorem CLE.trans {P Q R : ℝ[X]} (h1 : CLE P Q) (h2 : CLE Q R) : CLE P R :=
  fun n => (h1 n).trans (h2 n)

theorem CN.of_le {P Q : ℝ[X]} (hP : CN P) (h : CLE P Q) : CN Q := fun n => (hP n).trans (h n)

theorem CN.zero : CN 0 := fun n => by simp

theorem CN.one : CN 1 := fun n => by
  rw [coeff_one]
  split_ifs <;> norm_num

theorem CN.X_pow (n : ℕ) : CN ((X : ℝ[X]) ^ n) := fun m => by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem CN.add {P Q : ℝ[X]} (hP : CN P) (hQ : CN Q) : CN (P + Q) := fun n => by
  rw [coeff_add]
  exact add_nonneg (hP n) (hQ n)

theorem CN.mul {P Q : ℝ[X]} (hP : CN P) (hQ : CN Q) : CN (P * Q) := fun n => by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _)

theorem CN.smul {c : ℝ} (hc : 0 ≤ c) {P : ℝ[X]} (hP : CN P) : CN (c • P) := fun n => by
  rw [coeff_smul_r]
  exact mul_nonneg hc (hP n)

theorem CN.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, CN (f i)) :
    CN (∑ i ∈ s, f i) := fun n => by
  rw [coeff_fsum]
  exact sum_nonneg fun i hi => h i hi n

theorem CN.prod {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, CN (f i)) :
    CN (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using CN.one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem CN.pow {P : ℝ[X]} (hP : CN P) (n : ℕ) : CN (P ^ n) := by
  induction n with
  | zero => simpa using CN.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem CN.ite {P : ℝ[X]} (hP : CN P) (c : Prop) [Decidable c] : CN (if c then P else 0) := by
  split_ifs
  · exact hP
  · exact CN.zero

theorem CN.natMap (q : ℕ[X]) : CN (q.map (Nat.castRingHom ℝ)) := fun n => by
  rw [coeff_map]
  exact Nat.cast_nonneg _

theorem CLE.add {P P' Q Q' : ℝ[X]} (h1 : CLE P P') (h2 : CLE Q Q') : CLE (P + Q) (P' + Q') :=
  fun n => by
    rw [coeff_add, coeff_add]
    exact add_le_add (h1 n) (h2 n)

theorem CLE.mul {P P' Q Q' : ℝ[X]} (hP : CN P) (hQ : CN Q) (h1 : CLE P P') (h2 : CLE Q Q') :
    CLE (P * Q) (P' * Q') := fun n => by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul (h1 _) (h2 _) (hQ _) ((hP _).trans (h1 _))

theorem CLE.smul {c : ℝ} (hc : 0 ≤ c) {P Q : ℝ[X]} (h : CLE P Q) : CLE (c • P) (c • Q) :=
  fun n => by
    rw [coeff_smul_r, coeff_smul_r]
    exact mul_le_mul_of_nonneg_left (h n) hc

theorem CLE.sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ[X]} (h : ∀ i ∈ s, CLE (f i) (g i)) :
    CLE (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun n => by
  rw [coeff_fsum, coeff_fsum]
  exact sum_le_sum fun i hi => h i hi n

theorem CLE.prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ[X]} (hf : ∀ i ∈ s, CN (f i))
    (h : ∀ i ∈ s, CLE (f i) (g i)) : CLE (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using CLE.refl 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact CLE.mul (hf a (mem_insert_self a s)) (CN.prod fun i hi => hf i (mem_insert_of_mem hi))
      (h a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi))

theorem CLE.pow {P Q : ℝ[X]} (hP : CN P) (h : CLE P Q) (n : ℕ) : CLE (P ^ n) (Q ^ n) := by
  induction n with
  | zero => simpa using CLE.refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact CLE.mul (hP.pow n) hP ih h

theorem upR_mono {P Q : ℝ[X]} (h : CLE P Q) (t : ℕ) : upR P t ≤ upR Q t := by
  rw [upR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    upR_eq Q t (s := P.support ∪ Q.support) subset_union_right]
  exact sum_le_sum fun n _ => h n

theorem loR_mono {P Q : ℝ[X]} (h : CLE P Q) (t : ℕ) : loR P t ≤ loR Q t := by
  rw [loR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    loR_eq Q t (s := P.support ∪ Q.support) subset_union_right]
  exact sum_le_sum fun n _ => h n

theorem upR_nonneg {P : ℝ[X]} (h : CN P) (t : ℕ) : 0 ≤ upR P t :=
  sum_nonneg fun n _ => h n

theorem loR_nonneg {P : ℝ[X]} (h : CN P) (t : ℕ) : 0 ≤ loR P t :=
  sum_nonneg fun n _ => h n

theorem eval_mono {P Q : ℝ[X]} (h : CLE P Q) {x : ℝ} (hx : 0 ≤ x) : P.eval x ≤ Q.eval x := by
  have hs : ∀ R : ℝ[X], R.support ⊆ P.support ∪ Q.support → R.eval x =
      ∑ n ∈ P.support ∪ Q.support, R.coeff n * x ^ n := by
    intro R hR
    rw [eval_eq_sum, Polynomial.sum]
    exact sum_subset hR fun n _ hn => by rw [notMem_support_iff.mp hn, zero_mul]
  rw [hs P subset_union_left, hs Q subset_union_right]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (h n) (pow_nonneg hx n)

theorem eval_nonneg {P : ℝ[X]} (h : CN P) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.eval x := by
  rw [eval_eq_sum, Polynomial.sum]
  exact sum_nonneg fun n _ => mul_nonneg (h n) (pow_nonneg hx n)

/-- The tails of a polynomial with natural coefficients are `Pi3.upN` and `Pi3.loN`. -/
theorem upR_natMap (q : ℕ[X]) (s : ℕ) : upR (q.map (Nat.castRingHom ℝ)) s = (Pi3.upN q s : ℝ) := by
  have hs : (q.map (Nat.castRingHom ℝ)).support ⊆ range (q.natDegree + 1) := fun n hn => by
    rw [mem_support_iff, coeff_map] at hn
    have h : q.coeff n ≠ 0 := fun h => hn (by rw [h]; simp)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h))
  rw [upR_eq _ s hs]
  unfold Pi3.upN
  push_cast
  exact sum_congr rfl fun n _ => by rw [coeff_map]; rfl

theorem loR_natMap (q : ℕ[X]) (s : ℕ) : loR (q.map (Nat.castRingHom ℝ)) s = (Pi3.loN q s : ℝ) := by
  have hs : (q.map (Nat.castRingHom ℝ)).support ⊆ range (q.natDegree + 1) := fun n hn => by
    rw [mem_support_iff, coeff_map] at hn
    have h : q.coeff n ≠ 0 := fun h => hn (by rw [h]; simp)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h))
  rw [loR_eq _ s hs]
  unfold Pi3.loN
  push_cast
  refine sum_congr (filter_congr fun n _ => ?_) fun n _ => by rw [coeff_map]; rfl
  simp only [id, Nat.lt_succ_iff]

/-! ### The hazard step (hr.md Lemma 3.3) -/

/-- **hr.md Lemma 3.3, upper tail.** `P` is the law of `X + U` and `Y` the (sub-probability) law
of the other rows. If the tail of `P` at every `s` is at most `C e^{-h (s - τ)}`, then the tail
of the sum at `t` is at most `C e^{-h (t - τ)} E e^{h Y}`. -/
theorem hazard_up (P Y : ℝ[X]) (hY : CN Y) {h C : ℝ} {τ : ℕ} (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hP : ∀ s : ℕ, upR P s * Real.exp (h * ((s : ℝ) - τ)) ≤ C) (t : ℕ) :
    upR (P * Y) t ≤ C * Real.exp (-(h * ((t : ℝ) - τ))) * Y.eval (Real.exp h) := by
  rw [upR_mul, eval_eq_sum, Polynomial.sum, Polynomial.sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 : upR P (t - j) ≤ C * Real.exp (-(h * (((t - j : ℕ) : ℝ) - τ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hP _
  have h2 : (t : ℝ) - j ≤ ((t - j : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    have h0 : t ≤ t - j + j := by omega
    exact_mod_cast h0
  have h3 : Real.exp (-(h * (((t - j : ℕ) : ℝ) - τ))) ≤
      Real.exp (-(h * ((t : ℝ) - τ))) * Real.exp h ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc Y.coeff j * upR P (t - j)
      ≤ Y.coeff j * (C * (Real.exp (-(h * ((t : ℝ) - τ))) * Real.exp h ^ j)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC)) (hY j)
    _ = C * Real.exp (-(h * ((t : ℝ) - τ))) * (Y.coeff j * Real.exp h ^ j) := by ring

/-- **hr.md Lemma 3.3, lower tail.** -/
theorem hazard_lo (P Y : ℝ[X]) (hY : CN Y) {h C : ℝ} {τ : ℕ} (hC : 0 ≤ C)
    (hP : ∀ s : ℕ, loR P s * Real.exp (-h * ((s : ℝ) - τ)) ≤ C) (t : ℕ) :
    loR (P * Y) t ≤ C * Real.exp (h * ((t : ℝ) - τ)) * Y.eval (Real.exp (-h)) := by
  rw [loR_mul, eval_eq_sum, Polynomial.sum, Polynomial.sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hpos : 0 ≤ C * Real.exp (h * ((t : ℝ) - τ)) * (Y.coeff j * Real.exp (-h) ^ j) :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg (hY j) (pow_pos (Real.exp_pos _) j).le)
  split_ifs with hj
  · have h1 : loR P (t - j) ≤ C * Real.exp (h * (((t - j : ℕ) : ℝ) - τ)) := by
      have := hP (t - j)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      exact this
    have h3 : Real.exp (h * (((t - j : ℕ) : ℝ) - τ)) =
        Real.exp (h * ((t : ℝ) - τ)) * Real.exp (-h) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hj]
      congr 1
      ring
    calc Y.coeff j * loR P (t - j)
        ≤ Y.coeff j * (C * (Real.exp (h * ((t : ℝ) - τ)) * Real.exp (-h) ^ j)) := by
          rw [← h3]
          exact mul_le_mul_of_nonneg_left h1 (hY j)
      _ = C * Real.exp (h * ((t : ℝ) - τ)) * (Y.coeff j * Real.exp (-h) ^ j) := by ring
  · exact hpos

/-! ### Joint laws of independent rows -/

/-- If each row has the same law under two parametrisations, so has the family of rows. -/
theorem joint_law {ι α β X : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (f : ι → α → X) (g : ι → β → X) (ca cb : ℝ)
    (h : ∀ r (F : X → ℝ), ca * ∑ a, F (f r a) = cb * ∑ b, F (g r b)) (G : (ι → X) → ℝ) :
    ca ^ Fintype.card ι * ∑ a : ι → α, G (fun r => f r (a r)) =
      cb ^ Fintype.card ι * ∑ b : ι → β, G (fun r => g r (b r)) := by
  let T : Finset (ι → X) := Fintype.piFinset fun r => univ.image (f r) ∪ univ.image (g r)
  have hG : ∀ x ∈ T, G x = ∑ t ∈ T, G t * ∏ r, (if x r = t r then (1 : ℝ) else 0) := by
    intro x hx
    rw [sum_eq_single x]
    · simp
    · intro t _ ht
      have : ∃ r, x r ≠ t r := by
        by_contra hc
        push Not at hc
        exact ht (funext fun r => (hc r).symm)
      obtain ⟨r, hr⟩ := this
      rw [prod_eq_zero (mem_univ r) (by simp only [hr, ↓reduceIte]), mul_zero]
    · exact fun hx' => absurd hx hx'
  have hf : ∀ a : ι → α, (fun r => f r (a r)) ∈ T := fun a =>
    Fintype.mem_piFinset.mpr fun r => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hg : ∀ b : ι → β, (fun r => g r (b r)) ∈ T := fun b =>
    Fintype.mem_piFinset.mpr fun r => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have key : ∀ t : ι → X,
      ca ^ Fintype.card ι * ∑ a : ι → α, ∏ r, (if f r (a r) = t r then (1 : ℝ) else 0) =
        cb ^ Fintype.card ι * ∑ b : ι → β, ∏ r, (if g r (b r) = t r then (1 : ℝ) else 0) := by
    intro t
    have e1 := prod_univ_sum (fun _ : ι => (univ : Finset α))
      (fun r a => if f r a = t r then (1 : ℝ) else 0)
    have e2 := prod_univ_sum (fun _ : ι => (univ : Finset β))
      (fun r b => if g r b = t r then (1 : ℝ) else 0)
    rw [Fintype.piFinset_univ] at e1 e2
    rw [← e1, ← e2, ← card_univ, ← prod_const, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => h r fun x => if x = t r then 1 else 0
  calc ca ^ Fintype.card ι * ∑ a : ι → α, G (fun r => f r (a r))
      = ∑ t ∈ T, G t * (ca ^ Fintype.card ι *
          ∑ a : ι → α, ∏ r, (if f r (a r) = t r then (1 : ℝ) else 0)) := by
        rw [sum_congr rfl fun a _ => hG _ (hf a), sum_comm, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]
        ring
    _ = ∑ t ∈ T, G t * (cb ^ Fintype.card ι *
          ∑ b : ι → β, ∏ r, (if g r (b r) = t r then (1 : ℝ) else 0)) := by
        simp only [key]
    _ = cb ^ Fintype.card ι * ∑ b : ι → β, G (fun r => g r (b r)) := by
        rw [sum_congr rfl fun b _ => hG _ (hg b), sum_comm, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]
        ring

/-! ### Domination of a law with bounded fibres by the uniform law -/

/-- A function of the coordinates in `R` only, summed over all coordinates. -/
theorem sum_restrict {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] (R : Finset ι)
    (H : ({i // i ∈ R} → γ) → ℝ) :
    ∑ v : ι → γ, H (fun i => v i.1) =
      (Fintype.card γ : ℝ) ^ (Fintype.card ι - #R) * ∑ v1 : {i // i ∈ R} → γ, H v1 := by
  have hcard : Fintype.card {i // i ∉ R} = Fintype.card ι - #R := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ R) fun _ => γ).symm,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v1 _ => ?_
  have : ∀ v2 : {i // i ∉ R} → γ,
      H (fun i : {i // i ∈ R} =>
        (Equiv.piEquivPiSubtypeProd (· ∈ R) fun _ => γ).symm (v1, v2) i.1) = H v1 := by
    intro v2
    congr 1
    funext i
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  rw [sum_congr rfl fun v2 _ => this v2, sum_const, card_univ, Fintype.card_fun, hcard,
    nsmul_eq_mul]
  push_cast
  rfl

/-- A function of `ι` digits that reads only the digits in `R`: under digits `φ ∘ v` of a
uniform `v`, where every digit value has at most `M` preimages, its sum is at most
`(M / card α)^#R` times the count of all digit vectors, up to the cardinalities. -/
theorem dom_sum {ι α δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype δ] [Nonempty δ]
    (φ : α → δ) (M : ℕ) (hM : ∀ e, #(univ.filter fun a => φ a = e) ≤ M)
    (F : (ι → δ) → ℝ) (hF : ∀ d, 0 ≤ F d) (R : Finset ι)
    (hR : ∀ d d' : ι → δ, (∀ i ∈ R, d i = d' i) → F d = F d') :
    (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ∑ v : ι → α, F (fun i => φ (v i)) ≤
      (M : ℝ) ^ #R * (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) * ∑ d : ι → δ, F d := by
  let d0 : δ := Classical.arbitrary δ
  let ext : ({i // i ∈ R} → δ) → ι → δ := fun d1 i => if h : i ∈ R then d1 ⟨i, h⟩ else d0
  let F' : ({i // i ∈ R} → δ) → ℝ := fun d1 => F (ext d1)
  have hF' : ∀ d : ι → δ, F d = F' fun i => d i.1 := fun d =>
    hR _ _ fun i hi => by simp [ext, hi]
  have hcard : Fintype.card {i // i ∉ R} = Fintype.card ι - #R := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have h1 : ∑ v : ι → α, F (fun i => φ (v i)) =
      (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ∑ v1 : {i // i ∈ R} → α, F' fun i => φ (v1 i) := by
    rw [← sum_restrict R fun v1 : {i // i ∈ R} → α => F' fun i => φ (v1 i)]
    exact sum_congr rfl fun v _ => hF' _
  have h2 : ∑ d : ι → δ, F d =
      (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ∑ d1 : {i // i ∈ R} → δ, F' d1 := by
    rw [← sum_restrict R F']
    exact sum_congr rfl fun d _ => hF' _
  have h3 : ∑ v1 : {i // i ∈ R} → α, F' (fun i => φ (v1 i)) ≤
      (M : ℝ) ^ #R * ∑ d1 : {i // i ∈ R} → δ, F' d1 := by
    rw [← sum_fiberwise (s := univ) (g := fun v1 : {i // i ∈ R} → α => fun i => φ (v1 i)), mul_sum]
    refine sum_le_sum fun d1 _ => ?_
    have hfib : (univ.filter fun v1 : {i // i ∈ R} → α => (fun i => φ (v1 i)) = d1) =
        Fintype.piFinset fun i => univ.filter fun a => φ a = d1 i := by
      ext v1
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
    rw [sum_congr rfl fun v1 hv => by rw [(mem_filter.mp hv).2], sum_const, hfib,
      Fintype.card_piFinset, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hF _)
    have : (∏ i : {i // i ∈ R}, #(univ.filter fun a => φ a = d1 i)) ≤ M ^ #R := by
      refine (prod_le_prod fun i _ => hM (d1 i)).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_coe]
    exact_mod_cast this
  rw [h1, h2]
  have hδ : (0 : ℝ) ≤ (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) := by positivity
  have hα : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) := by positivity
  calc (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ((Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ∑ v1 : {i // i ∈ R} → α, F' fun i => φ (v1 i))
      ≤ (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ((Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ((M : ℝ) ^ #R * ∑ d1 : {i // i ∈ R} → δ, F' d1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hα) hδ
    _ = _ := by ring

end L3Row
