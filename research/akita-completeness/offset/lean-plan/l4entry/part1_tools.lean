/-! ## Moments on a finite probability space -/

namespace Chain

namespace FinProb

section Moments

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  unfold Var
  have h : (fun ω => (X ω - P.E X) ^ 2)
      = fun ω => X ω ^ 2 + (-(2 * P.E X) * X ω + P.E X ^ 2) := by
    funext ω
    ring
  rw [h, E_add, E_add, E_const_mul, E_const]
  ring

theorem Var_nonneg (X : Ω → ℝ) : 0 ≤ P.Var X := P.E_nonneg fun _ => sq_nonneg _

/-- The variance is the least mean square deviation from a constant. -/
theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : P.Var X ≤ P.E fun ω => (X ω - c) ^ 2 := by
  have h : (fun ω => (X ω - c) ^ 2) = fun ω => X ω ^ 2 + (-(2 * c) * X ω + c ^ 2) := by
    funext ω
    ring
  rw [Var_eq, h, E_add, E_add, E_const_mul, E_const]
  nlinarith [sq_nonneg (P.E X - c)]

theorem Var_const_mul (c : ℝ) (X : Ω → ℝ) : P.Var (fun ω => c * X ω) = c ^ 2 * P.Var X := by
  have h : (fun ω => (c * X ω) ^ 2) = fun ω => c ^ 2 * X ω ^ 2 := by
    funext ω
    ring
  rw [Var_eq, Var_eq, E_const_mul, h, E_const_mul]
  ring

/-- The Cauchy–Schwarz inequality. -/
theorem E_mul_le_sqrt (X Y : Ω → ℝ) :
    P.E (fun ω => X ω * Y ω)
      ≤ Real.sqrt (P.E fun ω => X ω ^ 2) * Real.sqrt (P.E fun ω => Y ω ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω => Real.sqrt (P.w ω) * X ω)
    (fun ω => Real.sqrt (P.w ω) * Y ω)
  have e1 : ∑ ω, Real.sqrt (P.w ω) * X ω * (Real.sqrt (P.w ω) * Y ω)
      = P.E fun ω => X ω * Y ω := by
    unfold E
    refine sum_congr rfl fun ω _ => ?_
    have hs := Real.mul_self_sqrt (P.nonneg ω)
    calc Real.sqrt (P.w ω) * X ω * (Real.sqrt (P.w ω) * Y ω)
        = Real.sqrt (P.w ω) * Real.sqrt (P.w ω) * (X ω * Y ω) := by ring
      _ = P.w ω * (X ω * Y ω) := by rw [hs]
  have e2 : ∀ Z : Ω → ℝ, ∑ ω, (Real.sqrt (P.w ω) * Z ω) ^ 2 = P.E fun ω => Z ω ^ 2 := by
    intro Z
    unfold E
    exact sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  rw [e1, e2, e2] at h
  rw [← Real.sqrt_mul (P.E_nonneg fun ω => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- Minkowski's inequality for second moments. -/
theorem E_add_sq_le (X Y : Ω → ℝ) {a b : ℝ} (ha : P.E (fun ω => X ω ^ 2) ≤ a)
    (hb : P.E (fun ω => Y ω ^ 2) ≤ b) :
    P.E (fun ω => (X ω + Y ω) ^ 2) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have hX0 := P.E_nonneg fun ω => sq_nonneg (X ω)
  have hY0 := P.E_nonneg fun ω => sq_nonneg (Y ω)
  have hc := P.E_mul_le_sqrt X Y
  have h : (fun ω => (X ω + Y ω) ^ 2) = fun ω => X ω ^ 2 + (2 * (X ω * Y ω) + Y ω ^ 2) := by
    funext ω
    ring
  rw [h, E_add, E_add, E_const_mul]
  have sa := Real.sq_sqrt (hX0.trans ha)
  have sb := Real.sq_sqrt (hY0.trans hb)
  have hm : Real.sqrt (P.E fun ω => X ω ^ 2) * Real.sqrt (P.E fun ω => Y ω ^ 2)
      ≤ Real.sqrt a * Real.sqrt b :=
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  nlinarith

/-- Jensen's inequality for the square root. -/
theorem E_sqrt_le (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) :
    P.E (fun ω => Real.sqrt (Z ω)) ≤ Real.sqrt (P.E Z) := by
  have h := P.E_mul_le_sqrt (fun ω => Real.sqrt (Z ω)) (fun _ => 1)
  have e : (fun ω => Real.sqrt (Z ω) ^ 2) = Z := funext fun ω => Real.sq_sqrt (hZ ω)
  simp only [mul_one, one_pow, E_const, Real.sqrt_one] at h
  rwa [e] at h

/-- The second moment of a sum is the sum of the mixed second moments. -/
theorem E_sq_sum {κ : Type*} [Fintype κ] (X : κ → Ω → ℝ) :
    P.E (fun ω => (∑ p, X p ω) ^ 2) = ∑ p, ∑ p', P.E (fun ω => X p ω * X p' ω) := by
  have h : (fun ω => (∑ p, X p ω) ^ 2) = fun ω => ∑ p, ∑ p', X p ω * X p' ω := by
    funext ω
    rw [sq, sum_mul_sum]
  rw [h, E_sum]
  exact sum_congr rfl fun p _ => E_sum P _

theorem E_mul_sum {κ κ' : Type*} [Fintype κ] [Fintype κ'] (X : κ → Ω → ℝ) (Y : κ' → Ω → ℝ) :
    P.E (fun ω => (∑ p, X p ω) * ∑ p', Y p' ω) = ∑ p, ∑ p', P.E (fun ω => X p ω * Y p' ω) := by
  have h : (fun ω => (∑ p, X p ω) * ∑ p', Y p' ω) = fun ω => ∑ p, ∑ p', X p ω * Y p' ω := by
    funext ω
    rw [sum_mul_sum]
  rw [h, E_sum]
  exact sum_congr rfl fun p _ => E_sum P _

theorem uniform_E [Nonempty Ω] (X : Ω → ℝ) :
    (uniform Ω).E X = (∑ ω, X ω) / Fintype.card Ω := by
  simp only [E, uniform]
  rw [← mul_sum]
  ring

end Moments

/-! ### Product laws: resampling one coordinate -/

section PiTools

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Resampling one coordinate does not change an expectation under a product law. -/
theorem E_pi_resample (Q : ι → FinProb D) (j : ι) (F : (ι → D) → ℝ) :
    (pi Q).E F = (pi Q).E fun x => (Q j).E fun d => F (Function.update x j d) := by
  have hw : ∀ (x : ι → D) (d : D),
      (pi Q).w x * (Q j).w d = (pi Q).w (Function.update x j d) * (Q j).w (x j) := by
    intro x d
    simp only [pi]
    rw [← Finset.mul_prod_erase univ (fun i => (Q i).w (x i)) (mem_univ j),
      ← Finset.mul_prod_erase univ (fun i => (Q i).w (Function.update x j d i)) (mem_univ j),
      Function.update_self]
    have h : ∏ i ∈ univ.erase j, (Q i).w (Function.update x j d i)
        = ∏ i ∈ univ.erase j, (Q i).w (x i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [h]
    ring
  let e : (ι → D) × D → (ι → D) × D := fun p => (Function.update p.1 j p.2, p.1 j)
  have he : Function.Involutive e := fun p => by
    simp only [e, Function.update_idem, Function.update_eq_self, Function.update_self]
  calc (pi Q).E F = ∑ x, ∑ d, (pi Q).w x * (Q j).w d * F x := by
        simp only [E]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, ← mul_sum, sum_one, mul_one]
    _ = ∑ p : (ι → D) × D, (pi Q).w p.1 * (Q j).w p.2 * F p.1 :=
        (Fintype.sum_prod_type fun p : (ι → D) × D => (pi Q).w p.1 * (Q j).w p.2 * F p.1).symm
    _ = ∑ p : (ι → D) × D, (pi Q).w (e p).1 * (Q j).w (e p).2 * F (e p).1 :=
        (Equiv.sum_comp he.toPerm
          fun p : (ι → D) × D => (pi Q).w p.1 * (Q j).w p.2 * F p.1).symm
    _ = ∑ x, ∑ d, (pi Q).w x * ((Q j).w d * F (Function.update x j d)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
        show (pi Q).w (Function.update x j d) * (Q j).w (x j) * F (Function.update x j d) = _
        rw [← hw]
        ring
    _ = _ := by simp only [E, mul_sum]

/-- A function of coordinate `j` is independent of a function that does not read it. -/
theorem E_pi_factor (Q : ι → FinProb D) (j : ι) (f : D → ℝ) (R : (ι → D) → ℝ)
    (hR : ∀ x d, R (Function.update x j d) = R x) :
    (pi Q).E (fun x => f (x j) * R x) = (Q j).E f * (pi Q).E R := by
  rw [E_pi_resample Q j]
  have h : ∀ x : ι → D,
      (Q j).E (fun d => f (Function.update x j d j) * R (Function.update x j d))
        = (Q j).E f * R x := by
    intro x
    simp only [Function.update_self, hR]
    exact E_mul_const _ _ _
  simp only [h]
  exact E_const_mul _ _ _

theorem E_pi_centered (Q : ι → FinProb D) (j : ι) (f : D → ℝ) (hf : (Q j).E f = 0)
    (R : (ι → D) → ℝ) (hR : ∀ x d, R (Function.update x j d) = R x) :
    (pi Q).E (fun x => f (x j) * R x) = 0 := by
  rw [E_pi_factor Q j f R hR, hf, zero_mul]

theorem E_pi_eval (Q : ι → FinProb D) (j : ι) (f : D → ℝ) :
    (pi Q).E (fun x => f (x j)) = (Q j).E f := by
  have h := E_pi_factor Q j f (fun _ => 1) (fun _ _ => rfl)
  simpa [E_const] using h

theorem E_pi_two (Q : ι → FinProb D) {j l : ι} (hjl : j ≠ l) (f g : D → ℝ) :
    (pi Q).E (fun x => f (x j) * g (x l)) = (Q j).E f * (Q l).E g := by
  rw [E_pi_factor Q j f (fun x => g (x l))
    (fun x d => by rw [Function.update_of_ne hjl.symm]), E_pi_eval]

end PiTools

end FinProb

end Chain

