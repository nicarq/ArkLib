import Mathlib

open Matrix Real

noncomputable section

namespace SignEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Form (ι : Type*) := Matrix ι ι ℝ

def energy (C : Form ι) (x : ι → ℝ) : ℝ := x ⬝ᵥ (C⁻¹ *ᵥ x)

omit [DecidableEq ι] in
theorem symm {C : Form ι} (h : C.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (C *ᵥ x) := by
  rw [dotProduct_mulVec, ← h.isHermitian.isSymm.eq, vecMul_transpose,
    h.isHermitian.isSymm.eq, dotProduct_comm]

theorem solve {C : Form ι} (h : C.PosDef) (x : ι → ℝ) :
    C *ᵥ C⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv C (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec]

theorem detStep {C : Form ι} (h : C.PosDef) (a : ι → ℝ) :
    (C - vecMulVec a a).det = C.det * (1 - energy C a) := by
  have eq : C - vecMulVec a a = C * (1 - vecMulVec (C⁻¹ *ᵥ a) a) := by
    rw [mul_sub, mul_one, mul_vecMulVec, solve h]
  rw [eq, det_mul, vecMulVec_eq Unit, det_one_sub_mul_comm, det_unique (n := Unit)]
  simp [energy, Matrix.mul_apply, dotProduct]

theorem volume {C : Form ι} (h : C.PosDef) (a : ι → ℝ)
    (ok : (C - vecMulVec a a).PosDef) :
    energy C a ≤ log C.det - log (C - vecMulVec a a).det := by
  have hp := ok.det_pos
  rw [detStep h] at hp
  have hr : 0 < 1 - energy C a := pos_of_mul_pos_right hp h.det_pos.le
  rw [detStep h, Real.log_mul h.det_pos.ne' hr.ne']
  linarith [Real.log_le_sub_one_of_pos hr]

theorem variational {C : Form ι} (h : C.PosDef) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (C *ᵥ y) ≤ energy C x := by
  have hv := h.posSemidef.dotProduct_mulVec_nonneg (C⁻¹ *ᵥ x - y)
  rw [star_trivial, mulVec_sub, solve h, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    symm h, solve h, dotProduct_comm (C⁻¹ *ᵥ x) x, dotProduct_comm y x] at hv
  unfold energy
  linarith

theorem increase {C : Form ι} (h : C.PosDef) (a x : ι → ℝ)
    (ok : (C - vecMulVec a a).PosDef) :
    energy C x + (a ⬝ᵥ (C⁻¹ *ᵥ x))^2 ≤ energy (C - vecMulVec a a) x := by
  apply le_trans _ (variational ok x (C⁻¹ *ᵥ x))
  rw [sub_mulVec, solve h, vecMulVec_mulVec, dotProduct_sub, dotProduct_comm (C⁻¹ *ᵥ x) x]
  have ho (z : ℝ) : MulOpposite.op z • a = z • a := by
    ext i
    simp [mul_comm]
  rw [ho, dotProduct_smul, smul_eq_mul, dotProduct_comm (C⁻¹ *ᵥ x) a]
  unfold energy
  exact le_of_eq (by ring)

theorem oneSign {C : Form ι} (h : C.PosDef) (a x : ι → ℝ)
    (ok : (C - vecMulVec a a).PosDef) (b : ℝ) :
    (exp ((energy C (x+a) + b)/2) + exp ((energy C (x-a) + b)/2))/2 ≤
      exp ((energy (C - vecMulVec a a) x + b + log C.det -
        log (C - vecMulVec a a).det)/2) := by
  let t := a ⬝ᵥ (C⁻¹ *ᵥ x)
  let d := (energy C x + energy C a + b)/2
  have hp : (energy C (x+a) + b)/2 = d+t := by
    unfold d t energy
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, symm h.inv x a]
    ring
  have hm : (energy C (x-a) + b)/2 = d+(-t) := by
    unfold d t energy
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, symm h.inv x a]
    ring
  rw [hp, hm, exp_add, exp_add d, ← mul_add, mul_div_assoc, ← Real.cosh_eq]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (Real.exp_pos d).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold d t
  linarith [increase h a x ok, volume h a ok]

def residual (C : Form ι) : List (ι → ℝ) → Form ι
  | [] => C
  | a :: l => residual (C - vecMulVec a a) l

def average (f : (ι → ℝ) → ℝ) : List (ι → ℝ) → (ι → ℝ) → ℝ
  | [], x => f x
  | a :: l, x => average (fun z => (f (z+a) + f (z-a))/2) l x

omit [Fintype ι] [DecidableEq ι] in
theorem previous {C : Form ι} {l : List (ι → ℝ)}
    (h : (residual C l).PosDef) : C.PosDef := by
  induction l generalizing C with
  | nil => exact h
  | cons a l ih =>
    rw [residual] at h
    have ha : (vecMulVec a a).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star a
    simpa only [sub_add_cancel] using (ih h).add_posSemidef ha

theorem averageBound (l : List (ι → ℝ)) (f : (ι → ℝ) → ℝ) (C : Form ι) (b : ℝ)
    (ok : (residual C l).PosDef)
    (bound : ∀ x, f x ≤ exp ((energy C x + b)/2)) (x : ι → ℝ) :
    average f l x ≤ exp ((energy (residual C l) x + b + log C.det -
      log (residual C l).det)/2) := by
  induction l generalizing f C b with
  | nil => simpa [average, residual] using bound x
  | cons a l ih =>
    have pd := previous ok
    rw [residual] at ok
    have next := previous ok
    let g := fun z => (f (z+a) + f (z-a))/2
    let b' := b + log C.det - log (C - vecMulVec a a).det
    have step (z : ι → ℝ) : g z ≤ exp ((energy (C - vecMulVec a a) z + b')/2) := by
      apply le_trans (div_le_div_of_nonneg_right (add_le_add (bound (z+a)) (bound (z-a)))
        (by norm_num : (0:ℝ) ≤ 2))
      unfold b'
      rw [← add_sub_assoc, ← add_assoc]
      exact oneSign pd a z next b
    refine (ih g _ b' ok step).trans ?_
    rw [residual]
    apply le_of_eq
    unfold b'
    congr 1
    ring

theorem signTail (l : List (ι → ℝ)) (C : Form ι) (u budgetCap : ℝ)
    (ok : (residual C l).PosDef) (budget : log C.det - log (residual C l).det ≤ budgetCap)
    (f : (ι → ℝ) → ℝ) (bound : ∀ x, f x ≤ 1)
    (safe : ∀ x, energy C x ≤ budgetCap + 2*u → f x ≤ 0) :
    average f l 0 ≤ exp (-u) := by
  have maj (x : ι → ℝ) : f x ≤ exp ((energy C x + (-(budgetCap+2*u)))/2) := by
    by_cases small : energy C x ≤ budgetCap + 2*u
    · exact le_trans (safe x small) (Real.exp_pos _).le
    · exact le_trans (bound x) (Real.one_le_exp_iff.mpr (by linarith))
  refine le_trans (averageBound l f C _ ok maj 0) ?_
  rw [Real.exp_le_exp]
  have zero : energy (residual C l) 0 = 0 := by simp [energy]
  linarith

theorem scaleEnergy (w x : ι → ℝ) (c : ℝ) (hc : 0 < c) (hw : ∀ i, 0 < w i) :
    energy (diagonal (fun i => c / w i)) x =
      (∑ i, w i * (x i)^2) / c := by
  rw [energy, inv_diagonal, dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (hw i).ne'
  have hi' (j : ι) : c / w j ≠ 0 := div_ne_zero hc.ne' (hw j).ne'
  have hunit : IsUnit (fun j => (c:ℝ) / w j) :=
    Pi.isUnit_iff.mpr fun j => isUnit_iff_ne_zero.mpr (hi' j)
  have eq := congrFun (Ring.mul_inverse_cancel _ hunit) i
  rw [Pi.mul_apply, Pi.one_apply] at eq
  have hv : (Ring.inverse (fun j => c / w j)) i = w i / c := by
    exact (eq_div_iff hc.ne').mpr (by
      rw [div_mul_eq_mul_div, div_eq_iff hi] at eq
      linarith)
  rw [mulVec_diagonal, hv]
  ring

theorem pairTail (l : List (ι → ℝ)) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (c k : ℝ) (hc : 0 < c) (C : Form ι) (hcw : C = diagonal (fun i => c / w i))
    (ok : (residual C l).PosDef) (budget : log C.det - log (residual C l).det ≤ k) :
    average (fun x => if c*(k+52) < ∑ i, w i * (x i)^2 then 1 else 0) l 0 ≤ exp (-26) := by
  apply signTail l C 26 k ok budget
  · intro x
    split <;> norm_num
  intro x hx
  rw [hcw, scaleEnergy w x c hc hw, div_le_iff₀ hc] at hx
  split
  · exfalso
    linarith
  · exact le_rfl

end SignEnergy
