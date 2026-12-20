import SharedTail

open Finset

namespace AkitaFreshRow

theorem shiftedSum {U : Type*} [Fintype U] (f : U → ℂ)
    (σ : Equiv.Perm U) (c : ℂ) (hc : c ≠ 1) (shift : ∀ u, f (σ u) = c * f u) :
    ∑ u, f u = 0 := by
  have h : c * ∑ u, f u = ∑ u, f u := by
    rw [mul_sum]
    exact (sum_congr rfl (fun u _ => (shift u).symm)).trans (Equiv.sum_comp σ f)
  exact (mul_eq_zero.mp (show (c-1)*(∑ u, f u) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hc)

theorem pairOrthogonality {U V : Type*} [Fintype U] [DecidableEq V] (z : U → V → ℂ)
    (unit : ∀ u v, z u v * star (z u v) = 1)
    (translation : ∀ v w, v ≠ w → ∃ (σ : Equiv.Perm U) (c : ℂ), c ≠ 1 ∧
      ∀ u, z (σ u) v * star (z (σ u) w) = c * (z u v * star (z u w))) (v w : V) :
    ∑ u, z u v * star (z u w) = if v = w then (Fintype.card U : ℂ) else 0 := by
  by_cases h : v = w
  · subst w
    simp only [unit, ite_true]
    simp
  · simp only [h, ite_false]
    obtain ⟨σ, c, hc, hs⟩ := translation v w h
    exact shiftedSum (fun u => z u v * star (z u w)) σ c hc hs

theorem uniqueCompatible {I R : Type*} [AddGroup R]
    (D : AddSubgroup (I → R)) (h : ℕ)
    (distance : ∀ x ∈ D, x ≠ 0 → ∀ s : Finset I, (∀ i ∉ s, x i = 0) → h ≤ s.card)
    (s : Finset I) (small : s.card < h)
    (x y : I → R) (hx : x ∈ D) (hy : y ∈ D)
    (fixed : ∀ i ∉ s, x i = y i) : x = y := by
  by_contra hne
  apply (not_le.mpr small) (distance (x-y) (D.sub_mem hx hy) (sub_ne_zero.mpr hne) s ?_)
  intro i hi
  exact sub_eq_zero.mpr (fixed i hi)

theorem offsetEnergy {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (z : U → V → ℂ)
    (orth : ∀ v w, ∑ u, z u v * star (z u w) =
      if v = w then (Fintype.card U : ℂ) else 0) :
    ∑ u, (∑ v, z u v) * star (∑ w, z u w) =
      (Fintype.card V : ℂ) * Fintype.card U := by
  simp only [star_sum, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, v]
    rw [sum_comm]
  simp only [orth]
  simp

theorem offsetBound {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (z : U → V → ℂ)
    (orth : ∀ v w, ∑ u, z u v * star (z u w) =
      if v = w then (Fintype.card U : ℂ) else 0) :
    ‖∑ u, ∑ v, z u v‖ ^ 2 ≤
      (Fintype.card U : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
  have sq : ∑ u, ‖∑ v, z u v‖ ^ 2 = (Fintype.card V : ℝ) * Fintype.card U := by
    have h := congrArg Complex.re (offsetEnergy z orth)
    rw [Complex.re_sum] at h
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm] at h ⊢
    simpa using h
  calc
    _ ≤ (∑ u, ‖∑ v, z u v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ _ : U, (1 : ℝ)^2) * ∑ u, ‖∑ v, z u v‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset U) (fun _ => (1 : ℝ))
        (fun u => ‖∑ v, z u v‖)
    _ = _ := by rw [sq]; simp; ring

theorem dualSlice {I : Type*} [Fintype I]
    (x y z : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (xnorm : ∑ i, x i ^ 2 ≤ 1) (ynorm : ∑ i, y i ^ 2 ≤ 1)
    (bound : ∀ i, z i ≤ c * (x i * y i)) : ∑ i, z i ≤ c := by
  have s := sum_mul_sq_le_sq_mul_sq univ x y
  have t := mul_le_of_le_one_right (show 0 ≤ ∑ i, x i ^ 2 from
    sum_nonneg fun _ _ => sq_nonneg _) ynorm
  have u : ∑ i, x i * y i ≤ 1 := by nlinarith [s.trans (t.trans xnorm)]
  exact (sum_le_sum (s := univ) (fun i _ => bound i)).trans (by
    rw [← mul_sum]
    exact mul_le_of_le_one_right hc u)

theorem productTail {I : Type*} [Fintype I] (x : I → ℝ) (p : ℝ) (h : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : ∑ i, x i ≤ p) :
    ∑ t ∈ (univ : Finset I).powerset.filter (fun t => h ≤ t.card),
      ∏ i ∈ t, x i ≤ 3 * p^h := by
  let y := fun i => x i / p
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx i) hp.le
  have yp : ∑ i, y i ≤ 1 := by
    unfold y
    rw [← sum_div]
    exact (div_le_one hp).mpr hs
  have major : ∏ i, (1+y i) ≤ 3 := calc
    _ ≤ Real.exp (∑ i, y i) := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun i _ => by linarith [hy i])
        (fun i _ => by linarith [Real.add_one_le_exp (y i)])
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr yp
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [prod_one_add] at major
  apply le_trans _ (mul_le_mul_of_nonneg_right major (pow_nonneg hp.le h))
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t _ _ => mul_nonneg (prod_nonneg fun i _ => hy i) (pow_nonneg hp.le _)))
  intro t ht
  have hcard := (mem_filter.mp ht).2
  calc
    _ = (∏ i ∈ t, y i) * p ^ t.card := by
      unfold y
      rw [prod_div_distrib, prod_const, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp' hcard)
      (prod_nonneg fun i _ => hy i)

theorem injectiveMass {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J) (hp : Function.Injective p) (f : J → ℝ)
    (hf : ∑ j, f j ^ 2 ≤ 1) : ∑ i, f (p i) ^ 2 ≤ 1 := by
  classical
  rw [← sum_image (f := fun j => f j ^ 2) hp.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hf

theorem restrictedAverage {I : Type*} [Fintype I] (w hit : I → ℝ)
    (total : ∑ i, w i = 1) (hw : ∀ i, 0 ≤ w i)
    (q c err : ℝ) (zero red : I → ℝ)
    (loss : ∀ i, q*hit i ≤ 1 + err + (q-1)*zero i + 12*red i) :
    ∑ i, w i * (q*hit i - (1-c)) ≤
      c + err + (q-1)*(∑ i, w i*zero i) + 12*(∑ i, w i*red i) := by
  calc
    _ ≤ ∑ i, ((c+err)*w i + (q-1)*(w i*zero i) + 12*(w i*red i)) := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (loss i) (hw i)
      linarith
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, total, mul_one]

def scoreTest (v z : ℝ) : ℝ := (z^4-6*v*z^2+3*v^2)^2

theorem scoreMajorizes (v z d : ℝ) (scale : 6*v ≤ d^2) (hd : 0 ≤ d)
    (large : d ≤ |z|) : scoreTest v d ≤ scoreTest v z := by
  have comp : d^2 ≤ z^2 := by simpa using pow_le_pow_left₀ hd large 2
  have pos : 0 ≤ d^4-6*v*d^2+3*v^2 := by
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr scale)]
  apply pow_le_pow_left₀ pos
  have sign : 0 ≤ z^2+d^2-6*v := by linarith [sq_nonneg z]
  nlinarith [mul_nonneg (sub_nonneg.mpr comp) sign]

theorem scoreIdentity (v z : ℝ) :
    scoreTest v z = z^8 - 12*v*z^6 + 42*v^2*z^4 - 36*v^3*z^2 + 9*v^4 := by
  unfold scoreTest
  ring

theorem marginalMoment {I Ω : Type*} [Fintype I] [Fintype Ω]
    (p q : Ω → ℝ) (g : I → Ω → ℝ) (k : ℕ)
    (eq : ∀ t : Fin k → I,
      ∑ w, p w * ∏ j, g (t j) w = ∑ w, q w * ∏ j, g (t j) w) :
    ∑ w, p w * (∑ i, g i w)^k = ∑ w, q w * (∑ i, g i w)^k := by
  classical
  simp only [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun t _ => eq t)

theorem sparseComparison {I Ω : Type*} [Fintype I] [Fintype Ω]
    (p q : Ω → ℝ) (g : I → Ω → ℝ) (v : ℝ) (total : ∑ w, p w = ∑ w, q w)
    (eq : ∀ (k : ℕ), k ≤ 8 → ∀ t : Fin k → I,
      ∑ w, p w * ∏ j, g (t j) w = ∑ w, q w * ∏ j, g (t j) w) :
    ∑ w, p w * scoreTest v (∑ i, g i w) = ∑ w, q w * scoreTest v (∑ i, g i w) := by
  have expand (m : Ω → ℝ) :
      ∑ w, m w * scoreTest v (∑ i, g i w) =
      (∑ w, m w * (∑ i, g i w)^8) - 12*v*(∑ w, m w * (∑ i, g i w)^6) +
        42*v^2*(∑ w, m w * (∑ i, g i w)^4) - 36*v^3*(∑ w, m w * (∑ i, g i w)^2) +
        9*v^4*(∑ w, m w) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [scoreIdentity]
    ring
  rw [expand, expand, total, marginalMoment p q g 8 (eq 8 le_rfl),
    marginalMoment p q g 6 (eq 6 (by decide)), marginalMoment p q g 4 (eq 4 (by decide)),
    marginalMoment p q g 2 (eq 2 (by decide))]

theorem reachedTail {I : Type*} [Fintype I] (p r z : I → ℝ) (good : I → Prop)
    [DecidablePred good] (v d a : ℝ) (scale : 6*v ≤ d^2) (hd : 0 ≤ d)
    (den : 0 < scoreTest v d) (raw : ∀ i, 0 ≤ p i) (transfer : ∀ i, r i ≤ a*p i)
    (ha : 0 ≤ a) :
    (∑ i ∈ univ.filter (fun i => d ≤ z i), r i) ≤
      a * ((∑ i ∈ univ.filter (fun i => ¬good i), p i) +
        (∑ i ∈ univ.filter good, p i * scoreTest v (z i)) / scoreTest v d) := by
  rw [sum_filter, sum_filter, sum_filter, sum_div, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hg : good i
  · simp only [hg, not_true_eq_false, ite_false, ite_true, zero_add]
    split
    · next h =>
      apply (transfer i).trans
      apply mul_le_mul_of_nonneg_left _ ha
      exact (le_div_iff₀ den).mpr (mul_le_mul_of_nonneg_left
        (scoreMajorizes v (z i) d scale hd (h.trans (le_abs_self _))) (raw i))
    · exact mul_nonneg ha (div_nonneg (mul_nonneg (raw i) (sq_nonneg _)) den.le)
  · simp only [hg, not_false_eq_true, ite_true, ite_false, zero_div, add_zero]
    split
    · exact transfer i
    · exact mul_nonneg ha (raw i)

end AkitaFreshRow
