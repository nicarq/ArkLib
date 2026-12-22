import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.TiltPivots

open scoped ComplexConjugate

variable {A K T : Type} [Fintype A] [DecidableEq A] [Fintype K] [Fintype T]

def full (w : ℝ) (p : K → A → ℂ) : Prop :=
  ∀ x y, (∑ i, (w : ℂ) * p i x * conj (p i y)) = if x = y then 1 else 0

def coeff (w : ℝ) (p : K → A → ℂ) (f : A → ℂ) (i : K) : ℂ :=
  ∑ x, (w : ℂ) * f x * p i x

omit [Fintype A] in
theorem flipped {w : ℝ} {p : K → A → ℂ} (hp : full w p) :
    full w (fun i x => conj (p i x)) := by
  intro x y
  have e := congrArg (starRingEnd ℂ) (hp x y)
  simpa only [map_sum, map_mul, Complex.conj_ofReal, apply_ite, map_one, map_zero] using e

theorem invert {w : ℝ} {p : K → A → ℂ} (hp : full w p) (f : A → ℂ) (y : A) :
    ∑ i, coeff w p f i * conj (p i y) = f y := by
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have row (x : A) : ∑ i, (w : ℂ) * f x * p i x * conj (p i y) =
      if x = y then f x else 0 := by
    calc
      _ = f x * ∑ i, (w : ℂ) * p i x * conj (p i y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hp x y]; split <;> simp
  simp_rw [row]
  simp

theorem squares {w : ℝ} {p : K → A → ℂ} (hp : full w p) (f : A → ℂ) :
    ∑ i, ‖coeff w p f i‖^2 = ∑ x, w * ‖f x‖^2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  have point (i : K) : coeff w p f i * conj (coeff w p f i) =
      ∑ x, (w : ℂ) * (coeff w p f i * conj (p i x) * conj (f x)) := by
    change coeff w p f i * conj (∑ x, (w : ℂ) * f x * p i x) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [point]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← Finset.sum_mul, invert hp f x]

theorem spectrum {w : ℝ} {p : K → A → ℂ} (hp : full w p) (g h : A → ℂ)
    (hg : (∑ x, w * ‖g x‖^2) ≤ 1) (hh : (∑ x, w * ‖h x‖^2) ≤ 1) :
    (∑ i, ‖coeff w p h i * coeff w (fun j x => conj (p j x)) g i‖) ≤ 1 := by
  have row (i : K) : 2 * ‖coeff w p h i * coeff w (fun j x => conj (p j x)) g i‖ ≤
      ‖coeff w p h i‖^2 + ‖coeff w (fun j x => conj (p j x)) g i‖^2 := by
    rw [Complex.norm_mul]
    linarith only [sq_nonneg (‖coeff w p h i‖ - ‖coeff w (fun j x => conj (p j x)) g i‖)]
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, squares hp h, squares (flipped hp) g] at cap
  linarith only [cap, hg, hh]

variable [Add A]

theorem absorb {w : ℝ} {p : K → A → ℂ} (hp : full w p)
    (add : ∀ i x y, p i (x + y) = p i x * p i y) (g h : A → ℂ)
    (hg : (∑ x, w * ‖g x‖^2) ≤ 1) (hh : (∑ x, w * ‖h x‖^2) ≤ 1)
    (b : T → A) (u : T → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (tilt : ∀ i, ‖∑ t, u t * conj (p i (b t))‖ ≤ d) :
    ‖∑ t, u t * ∑ x, (w : ℂ) * g x * h (x + b t)‖ ≤ d := by
  let z := fun i => coeff w p h i * coeff w (fun j x => conj (p j x)) g i
  have shift (t : T) : ∑ x, (w : ℂ) * g x * h (x + b t) =
      ∑ i, z i * conj (p i (b t)) := by
    have expand (x : A) : h (x + b t) =
        ∑ i, coeff w p h i * conj (p i (x + b t)) := (invert hp h _).symm
    simp_rw [expand, add, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [z]
    conv_rhs => lhs; rhs; unfold coeff
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have total : ∑ t, u t * ∑ x, (w : ℂ) * g x * h (x + b t) =
      ∑ i, z i * ∑ t, u t * conj (p i (b t)) := by
    simp_rw [shift, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [total]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖z i‖ * d := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.norm_mul]
      exact mul_le_mul_of_nonneg_left (tilt i) (norm_nonneg _)
    _ ≤ d := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hd (spectrum hp g h hg hh)

end PooledCost.TiltPivots
