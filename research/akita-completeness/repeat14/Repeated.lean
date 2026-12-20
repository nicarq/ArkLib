import FreshRow

open Finset

namespace AkitaRepeated

variable {X B T V : Type*} [Fintype X] [Fintype B] [Fintype T] [DecidableEq V]

def pairs (read : X → V) : ℝ :=
  ∑ x, ∑ y, if read x = read y then (1 : ℝ) else 0

theorem gram (z : X → B → ℂ) :
    ∑ b, ‖∑ x, z x b‖ ^ 2 =
      ∑ x, ∑ y, (∑ b, z x b * star (z y b)).re := by
  have h : ∑ b, (∑ x, z x b) * star (∑ y, z y b) =
      ∑ x, ∑ y, ∑ b, z x b * star (z y b) := by
    simp only [star_sum]
    conv_lhs =>
      enter [2, b]
      rw [sum_mul]
      simp only [mul_sum]
    rw [sum_comm]
    conv_lhs =>
      enter [2, x]
      rw [sum_comm]
  have k := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.sq_norm] at k ⊢
  exact k

theorem oneLabel (read : X → V) (z : X → B → ℂ)
    (unit : ∀ x b, ‖z x b‖ = 1)
    (cancel : ∀ x y, read x ≠ read y → ∑ b, z x b * star (z y b) = 0) :
    ∑ b, ‖∑ x, z x b‖ ^ 2 ≤ Fintype.card B * pairs read := by
  rw [gram, pairs, mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases h : read x = read y
  · simp only [h, ite_true, mul_one]
    apply le_trans (Complex.re_le_norm _)
    apply le_trans (norm_sum_le _ _)
    simp [unit]
  · rw [cancel x y h]
    simp [h]

theorem labelBound (read : X → V) (label : B → T) (z : T → X → B → ℂ)
    (unit : ∀ t x b, ‖z t x b‖ = 1)
    (cancel : ∀ t x y, read x ≠ read y → ∑ b, z t x b * star (z t y b) = 0) :
    ‖∑ b, ∑ x, z (label b) x b‖ ^ 2 ≤
      (Fintype.card B : ℝ)^2 * Fintype.card T * pairs read := by
  have h : ∑ b, ‖∑ x, z (label b) x b‖ ^ 2 ≤
      ∑ t, ∑ b, ‖∑ x, z t x b‖ ^ 2 := by
    rw [sum_comm (s := (univ : Finset T))]
    exact sum_le_sum fun b _ =>
      single_le_sum (f := fun t => ‖∑ x, z t x b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ (label b))
  have h' := h.trans (sum_le_sum (fun t _ => oneLabel read (z t) (unit t) (cancel t)))
  calc
    _ ≤ (∑ b, ‖∑ x, z (label b) x b‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ _ : B, (1 : ℝ)^2) * ∑ b, ‖∑ x, z (label b) x b‖^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset B) (fun _ => (1 : ℝ))
        (fun b => ‖∑ x, z (label b) x b‖)
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left h' (sum_nonneg (fun _ _ => sq_nonneg _)))
      simp
      exact le_of_eq (by ring)

theorem conditionalBias (read : X → V) (label : B → T) (z : T → X → B → ℂ)
    (unit : ∀ t x b, ‖z t x b‖ = 1)
    (cancel : ∀ t x y, read x ≠ read y → ∑ b, z t x b * star (z t y b) = 0)
    (small : pairs read ≤ (Fintype.card X : ℝ)^2 / 2^512)
    (labels : (Fintype.card T : ℝ) ≤ 2^256) :
    ‖∑ b, ∑ x, z (label b) x b‖ ≤ (Fintype.card B : ℝ) * Fintype.card X / 2^128 := by
  have bound := labelBound read label z unit cancel
  have h := bound.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have k := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left labels (sq_nonneg _)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply k.trans_eq
  rw [show (2:ℝ)^512 = (2^256)^2 by rw [← pow_mul], div_pow,
    show ((2:ℝ)^128)^2 = 2^256 by rw [← pow_mul]]
  generalize hu : (2:ℝ)^256 = u
  have pos : 0 < u := hu ▸ by positivity
  field_simp

theorem fourthPowerBias (read : X → V) (label : B → T) (z : T → X → B → ℂ)
    (unit : ∀ t x b, ‖z t x b‖ = 1)
    (cancel : ∀ t x y, read x ≠ read y → ∑ b, z t x b * star (z t y b) = 0)
    (s k : ℝ) (hk : 0 ≤ k) (labels : (Fintype.card T : ℝ) ≤ k^2)
    (coll : pairs read ≤ (Fintype.card X : ℝ)^2 * s^8) :
    ‖∑ b, ∑ x, z (label b) x b‖ ≤ (Fintype.card B : ℝ) * Fintype.card X * k * s^4 := by
  have h := (labelBound read label z unit cancel).trans
    (mul_le_mul_of_nonneg_left coll (by positivity))
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left labels (sq_nonneg _)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  exact h'.trans_eq (by ring)

theorem clipFourth (m l k t s e : ℝ)
    (hm : 0 ≤ m) (hs : 0 ≤ s) (ht' : 0 ≤ t) (scale : l*k ≤ m*t^4)
    (cap : e ≤ m) (bias : e ≤ l*k*s^4) : e ≤ m*t*s := by
  by_cases h : 1 ≤ t*s
  · rw [mul_assoc]
    exact cap.trans (le_mul_of_one_le_right hm h)
  have ht : 0 ≤ t*s := mul_nonneg ht' hs
  have h4 := pow_le_of_le_one ht (le_of_not_ge h) (by decide : (4:ℕ) ≠ 0)
  calc
    _ ≤ m*t^4*s^4 := bias.trans (mul_le_mul_of_nonneg_right scale (by positivity))
    _ = m*(t*s)^4 := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hm

theorem eightGroups (c : Fin 8 → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∏ i, c i ≤ (∑ i, c i)^8 := by
  calc
    _ ≤ ∏ _ : Fin 8, ∑ i, c i :=
      prod_le_prod₀ (fun i _ => hc i) (fun i _ =>
        single_le_sum (f := c) (fun j _ => hc j) (mem_univ i))
    _ = _ := by simp

theorem projectedPair {K P : Type*} [Field K] (H : Subfield K)
    (project : K → P) (kernel : ∀ x y, project x = project y → x-y ∈ H)
    (a b u v : K) (ind : b/a ∉ H) :
    Function.Injective (fun x => (project (a*x+u), project (b*x+v))) := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hx := kernel _ _ h₁
  have hy := kernel _ _ h₂
  rw [add_sub_add_right_eq_sub, ← mul_sub] at hx hy
  by_contra ne
  have eq : b/a = b*(x-y)/(a*(x-y)) := (mul_div_mul_right b a (sub_ne_zero.mpr ne)).symm
  exact ind (eq.symm ▸ H.div_mem hy hx)

theorem projectionCost (u v w e : ℝ) (q : ℝ) (pos : 0 < q)
    (zero : u ≤ 11/q^4) (line : v ≤ q^2*(11/q^4))
    (hit : w ≤ u+v/q^2+1/q^4) (bound : e ≤ w) : e ≤ 23/q^4 := by
  apply bound.trans
  apply hit.trans
  have h := div_le_div_of_nonneg_right line (sq_nonneg q)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 pos.ne')] at h
  exact (add_le_add_left (add_le_add zero h) _).trans_eq (by ring)

theorem ordinaryPairs {F : Type*} [Field F] (a b c d x y : F)
    (ind : a*d - b*c ≠ 0) (left : a*x + b*y = 0) (right : c*x + d*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · have h : (a*d-b*c)*x = 0 := by linear_combination d * left - b * right
    exact (mul_eq_zero.mp h).resolve_left ind
  · have h : (a*d-b*c)*y = 0 := by linear_combination a * right - c * left
    exact (mul_eq_zero.mp h).resolve_left ind

theorem accumulate {n : ℕ} (price : ℕ → ℝ) (fee : ℝ)
    (step : ∀ i, i < n → price i ≤ price (i+1) + fee) :
    price 0 ≤ price n + n*fee := by
  induction n with
  | zero => simp
  | succ m ih =>
    have earlier := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step m (Nat.lt_succ_self m)
    push_cast
    linarith

theorem selectGroups {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (c : Ω → Fin 8 → ℝ)
    (e : Ω → ℝ) (m t ε : ℝ) (positive : ∀ w, 0 ≤ p w) (hm : 0 ≤ m*t)
    (cost : ∀ w, e w ≤ m*t*(∑ g, c w g))
    (mean : ∀ g, ∑ w, p w*c w g ≤ ε) :
    ∑ w, p w*e w ≤ m*t*(8*ε) := by
  calc
    _ ≤ ∑ w, p w*(m*t*(∑ g, c w g)) :=
      sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (cost w) (positive w))
    _ = m*t*(∑ g, ∑ w, p w*c w g) := by
      rw [sum_comm (s := (univ : Finset (Fin 8))), mul_sum]
      exact sum_congr rfl fun w _ => by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa using sum_le_sum (s := univ) (fun g _ => mean g)) hm

end AkitaRepeated
