import Mathlib

open Finset Polynomial

namespace AkitaAffine

variable {I K U : Type*} [Fintype I] [Fintype K] [Fintype U]

theorem sum_of_products [DecidableEq I] (f : I → K → ℂ) :
    ∑ x : I → K, ∏ i, f i (x i) = ∏ i, ∑ a, f i a :=
  (Fintype.prod_sum f).symm

theorem multiplier_bound (a b w : I → ℂ) (cut : ℝ) (hc : 0 ≤ cut)
    (left : ∑ i, ‖a i‖ ^ 2 ≤ 1) (right : ∑ i, ‖b i‖ ^ 2 ≤ 1)
    (small : ∀ i, ‖w i‖ ≤ cut) :
    ‖∑ i, a i * b i * w i‖ ≤ cut := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  have p : ∑ i, ‖a i‖ * ‖b i‖ ≤ 1 := by
    have q := mul_le_of_le_one_right (show 0 ≤ ∑ i, ‖a i‖ ^ 2 by positivity) right
    nlinarith [h.trans (q.trans left)]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i, ‖a i‖ * ‖b i‖ * cut := by
      simp only [norm_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (small i) (by positivity)
    _ ≤ cut := by rw [← sum_mul]; exact mul_le_of_le_one_left hc p

theorem pivot_bound {J : Type*} [Fintype J] [DecidableEq J]
    (a b : I → ℂ) (phase : I → J → K → ℂ) (m : J → ℝ)
    (left : ∑ i, ‖a i‖ ^ 2 ≤ 1) (right : ∑ i, ‖b i‖ ^ 2 ≤ 1)
    (small : ∀ i j, ‖∑ x, phase i j x‖ ≤ m j) (pos : ∀ j, 0 ≤ m j) :
    ‖∑ i, a i * b i * ∑ x : J → K, ∏ j, phase i j (x j)‖ ≤ ∏ j, m j := by
  apply multiplier_bound _ _ _ _ (prod_nonneg fun j _ => pos j) left right
  intro i
  rw [sum_of_products (phase i), norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => small i j

section Fourier
variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def coeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (∑ x, f x * χ (-x)) / (Fintype.card G : ℂ)

theorem invert (f : G → ℂ) (y : G) :
    ∑ χ : AddChar G ℂ, coeff f χ * χ y = f y := by
  classical
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coeff, div_mul_eq_mul_div, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
    ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero, mul_ite, mul_zero]
  simp [hn]

theorem unit_energy (f : G → ℂ) (hu : ∀ x, ‖f x‖ = 1) :
    ∑ χ : AddChar G ℂ, ‖coeff f χ‖ ^ 2 = 1 := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ χ : AddChar G ℂ, coeff f χ * star (coeff f χ) = 1 := by
    calc
      _ = (∑ χ : AddChar G ℂ, ∑ x, coeff f χ * χ x * star (f x)) /
          (Fintype.card G : ℂ) := by
        rw [sum_div]
        refine sum_congr rfl fun χ _ => ?_
        conv_lhs => arg 2; unfold coeff
        rw [star_div₀, star_sum, star_natCast, ← mul_div_assoc, mul_sum]
        refine congrArg (· / (Fintype.card G : ℂ)) (sum_congr rfl fun x _ => ?_)
        rw [star_mul, AddChar.map_neg_eq_conj]
        simp only [Complex.star_def, starRingEnd_self_apply]
        ring
      _ = 1 := by
        rw [sum_comm]
        simp only [← sum_mul, invert, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hu]
        simp [hn]
  have t := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] using t

theorem graph_bound {J : Type*} [Fintype J] [DecidableEq J]
    (f g : G → ℂ) (funit : ∀ x, ‖f x‖ = 1) (gunit : ∀ x, ‖g x‖ = 1)
    (weight : J → K → ℂ) (shift : J → K → G) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j)
    (small : ∀ (χ : AddChar G ℂ) j, ‖∑ z, weight j z * χ (shift j z)‖ ≤ m j) :
    ‖(∑ x, ∑ z : J → K, f x * g (x + ∑ j, shift j (z j)) * ∏ j, weight j (z j)) /
      (Fintype.card G : ℂ)‖ ≤ ∏ j, m j := by
  let a : AddChar G ℂ → ℂ := fun χ => coeff f (-χ)
  have ha : ∑ χ, ‖a χ‖ ^ 2 ≤ 1 := by
    unfold a
    exact (Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun χ => ‖coeff f χ‖ ^ 2)).trans_le
      (unit_energy f funit).le
  have spread (χ : AddChar G ℂ) (z : J → K) :
      χ (∑ j, shift j (z j)) = ∏ j, χ (shift j (z j)) := by
    generalize (univ : Finset J) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]
  apply le_trans _ (pivot_bound a (coeff g) (fun χ j z => weight j z * χ (shift j z))
    m ha (unit_energy g gunit).le small hm)
  apply le_of_eq
  congr 1
  calc
    _ = (∑ x, ∑ z : J → K, ∑ χ : AddChar G ℂ, f x * χ x * coeff g χ *
        ∏ j, weight j (z j) * χ (shift j (z j))) / (Fintype.card G : ℂ) := by
      refine congrArg (· / (Fintype.card G : ℂ)) (sum_congr rfl fun x _ =>
        sum_congr rfl fun z _ => ?_)
      rw [← invert g, mul_sum, sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      rw [AddChar.map_add_eq_mul, spread, prod_mul_distrib]
      ring
    _ = _ := by
      simp_rw [show ∀ x, (∑ z : J → K, ∑ χ : AddChar G ℂ, f x * χ x * coeff g χ *
        ∏ j, weight j (z j) * χ (shift j (z j))) = _ from fun x => sum_comm]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun χ _ => ?_
      simp only [a, coeff, AddChar.neg_apply, neg_neg, ← mul_sum, ← sum_mul,
        div_mul_eq_mul_div]

end Fourier

theorem peak_moment (z : U → I → ℂ) (best : U → I) (k : ℕ) (cap : ℝ)
    (bound : ∀ i, ∑ u, ‖z u i‖ ^ k ≤ cap) :
    ∑ u, ‖z u (best u)‖ ^ k ≤ Fintype.card I * cap := by
  calc
    _ ≤ ∑ u, ∑ i, ‖z u i‖ ^ k := sum_le_sum fun u _ =>
      single_le_sum (f := fun i => ‖z u i‖ ^ k) (fun _ _ => by positivity) (mem_univ _)
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s := univ) (fun i _ => bound i)

theorem product_moment [DecidableEq I] (z : I → U → ℝ) (b c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ i, ∑ u, z i u ^ 16 ≤ Fintype.card U * b) :
    ∑ x : I → U, ∏ i, (1 + c * z i (x i) ^ 16) ≤
      (Fintype.card (I → U) : ℝ) * (1 + c*b) ^ Fintype.card I := by
  rw [← Fintype.prod_sum (κ := fun _ : I => U) (fun i u => 1 + c * z i u ^ 16)]
  calc
    _ ≤ ∏ _ : I, ((Fintype.card U : ℝ) * (1 + c*b)) := by
      refine prod_le_prod₀ (fun i _ => sum_nonneg fun u _ => by positivity) ?_
      intro i _
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (bound i) hc]
    _ = _ := by rw [prod_const, card_univ, mul_pow, Fintype.card_fun, Nat.cast_pow]

theorem subset_prod (m : I → ℝ) (s : Finset I) (c : ℝ) (hc : 0 ≤ c) :
    c ^ s.card * (∏ i ∈ s, m i) ^ 16 ≤ ∏ i, (1 + c * m i ^ 16) := by
  classical
  rw [← prod_pow, ← prod_const, ← prod_mul_distrib]
  have le : ∀ i, 0 ≤ c * m i ^ 16 := fun i => by positivity
  calc
    _ ≤ ∏ i ∈ s, (1 + c * m i ^ 16) :=
      prod_le_prod₀ (fun i _ => le i) fun i _ => le_add_of_nonneg_left zero_le_one
    _ ≤ _ := by
      rw [← prod_mul_prod_compl s (fun i => 1 + c * m i ^ 16)]
      apply le_mul_of_one_le_right (prod_nonneg fun i _ => by positivity)
      simpa only [prod_const_one] using prod_le_prod₀ (s := sᶜ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (fun i _ => le_add_of_nonneg_right (le i))

theorem two_sides (a b c p : ℝ) (s t : ℕ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (left : c^s * a^16 ≤ p) (right : c^t * b^16 ≤ p) :
    c^(s+t) * (a*b)^16 ≤ p^2 := by
  rw [pow_add, mul_pow, mul_mul_mul_comm, sq]
  exact mul_le_mul left right (by positivity) hp

theorem tail (z : U → ℝ) (bad : Finset U) (p : ℝ) (hz : ∀ u, 0 ≤ z u)
    (hit : ∀ u ∈ bad, p ≤ z u) :
    bad.card * p ≤ ∑ u, z u := by
  calc
    _ = ∑ _ ∈ bad, p := by simp
    _ ≤ ∑ u ∈ bad, z u := sum_le_sum hit
    _ ≤ _ := sum_le_univ_sum_of_nonneg hz

section Endpoints
variable {F : Type*} [Field F]

theorem cross_minor (p q x y a b : F[X]) (n : ℕ)
    (degree : 2*n ≤ (p*q).natDegree) (coprime : IsCoprime p q)
    (xp : x.natDegree < n) (yp : y.natDegree < n)
    (ap : a.natDegree < n) (bp : b.natDegree < n)
    (left : p ∣ a*y-b*x) (right : q ∣ a*y-b*x) : a*y = b*x := by
  by_contra h
  have le := natDegree_le_of_dvd (coprime.mul_dvd left right) (sub_ne_zero.mpr h)
  have hi := natDegree_sub_le (a*y) (b*x)
  have u := natDegree_mul_le (p := a) (q := y)
  have v := natDegree_mul_le (p := b) (q := x)
  omega

theorem short_pair (a b x y : F[X]) (r : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (minor : a*y = b*x)
    (small : b.natDegree ≤ a.natDegree ∧ x.natDegree ≤ r ∨
      a.natDegree ≤ b.natDegree ∧ y.natDegree ≤ r) :
    x.natDegree ≤ r ∧ y.natDegree ≤ r := by
  have h := congrArg natDegree minor
  rw [natDegree_mul ha hy, natDegree_mul hb hx] at h
  omega

theorem slope_unique {L : Type*} [Field L] (x y a b : L)
    (hx : x ≠ 0) (ha : a*x = y) (hb : b*x = y) : a = b :=
  mul_right_cancel₀ hx (ha.trans hb.symm)

end Endpoints

theorem endpoint_budget (n r : ℕ) (hr : r ≤ n) (hn : 1024 ≤ n) :
    32*(2*(r+1)+(n-r)) + 8192 + 450 + 7600 ≤ 48*(n+r) := by omega

theorem rank_alternative (t f g u v d : ℕ) (parts : t = f+g+u+v)
    (ends : u ≤ 2 ∧ v ≤ 2) (slice : f+g+max u v ≤ d) (large : 9 ≤ t) :
    9 ≤ d ∨ u = 2 ∨ v = 2 ∨ (u = 1 ∧ v = 1) := by omega

theorem surplus (n d r : ℕ) (capacity : n ≤ 16384) (rank : 9216 ≤ d)
    (dependent : d+r ≤ n) : 2048 ≤ d-r := by omega

theorem slot_criterion (t b h used d n : ℕ) (occupied : used ≤ h) (observed : b ≤ t)
    (ambient : n ≤ 1024*(h-used)) (rank : 1024*(t-b) ≤ d)
    (miss : 2*d < n+1024) :
    used + 2*t ≤ h + 2*b := by omega

theorem rank_eight_slots (h used b : ℕ) (capacity : h ≤ 16)
    (total : 16 ≤ h) (covered : used+16 ≤ h+2*b) :
    h = 16 ∧ used ≤ 2*b := by omega

theorem marked_excess (n : ℕ) (q t x : ℝ) (hq : 0 ≤ q) (ht : t ≤ 1) (hx : 0 ≤ x) :
    (t-q)*max 0 (q^n + (∑ i ∈ range n, q^i)*x - t^n) ≤ x := by
  rcases le_total t q with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_max_left _ _)).trans hx
  let b := ∑ i ∈ range n, q^i
  have hb : 0 ≤ b := sum_nonneg fun i _ => by positivity
  have mass : (1-q)*b = 1-q^n := by
    unfold b
    linarith [geom_sum_mul q n]
  have pay : (t-q)*b ≤ 1 := by
    calc
      _ ≤ (1-q)*b := mul_le_mul_of_nonneg_right (by linarith) hb
      _ ≤ 1 := mass.trans_le (sub_le_self _ (by positivity))
  have cap : max 0 (q^n+b*x-t^n) ≤ b*x :=
    max_le (mul_nonneg hb hx) (by linarith [pow_le_pow_left₀ hq h n])
  refine (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr h)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hx pay

theorem marked_proposal (price cost : I → ℝ) (s q t a x y : ℝ)
    (hs : 0 ≤ s) (hy : 0 ≤ y) (hy1 : y ≤ 1) (mark : (t-q)*y ≤ x)
    (bound : s*q ≤ ∑ i, cost i) :
    (s*t - a*∑ i, price i)*y ≤ (∑ i, max 0 (cost i - a*price i)) + s*x := by
  have h : s*q - a*∑ i, price i ≤ ∑ i, max 0 (cost i - a*price i) := by
    refine (sub_le_sub bound le_rfl).trans ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have charge : 0 ≤ ∑ i, max 0 (cost i - a*price i) :=
    sum_nonneg fun _ _ => le_max_left _ _
  have paid := (mul_le_mul_of_nonneg_right h hy).trans (mul_le_of_le_one_right charge hy1)
  linarith only [paid, mul_le_mul_of_nonneg_left mark hs]

end AkitaAffine
