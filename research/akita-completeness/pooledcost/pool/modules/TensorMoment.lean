import Pool.PrefixPhase
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic

namespace PooledCost.TensorMoment

open Finset
open scoped ComplexConjugate

variable {X U B V : Type} [Fintype X] [Fintype U] [Fintype B] [Fintype V]

noncomputable def mean (w : X → ℝ) (g : X → ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * g x

noncomputable def product (g : X → ℂ) {k : ℕ} (x : Fin k → X) : ℂ :=
  ∏ i, g (x i)

noncomputable def pair (g : X → ℂ) {k : ℕ} (x y : Fin k → X) : ℝ :=
  (product g x * conj (product g y)).re

noncomputable def weight (w : X → ℝ) {k : ℕ} (x : Fin k → X) : ℝ :=
  ∏ i, w (x i)

theorem expand (k : ℕ) (w : X → ℝ) (g : X → ℂ) :
    ‖mean w g‖ ^ (2*k) =
      ∑ x : Fin k → X, ∑ y : Fin k → X, weight w x * weight w y * pair g x y := by
  have h : mean w g ^ k =
      ∑ x : Fin k → X, (weight w x : ℂ) * product g x := by
    have t := Fintype.prod_sum (fun (_ : Fin k) (x : X) => (w x : ℂ) * g x)
    simpa only [mean,weight,product,prod_const,card_univ,Fintype.card_fin,
      prod_mul_distrib,Complex.ofReal_prod] using t
  have ht : ‖mean w g‖ ^ (2*k) = (mean w g ^ k * conj (mean w g ^ k)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      norm_pow, ← pow_mul, Nat.mul_comm k]
  rw [ht, h, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm]
  simp only [pair, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

theorem compare (k : ℕ) (p : X → ℝ) (w : U → ℝ) (v : V → ℝ)
    (f : U → X → ℂ) (g : V → X → ℂ) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x y : Fin k → X,
      ∑ u, w u * pair (f u) x y ≤ ∑ z, v z * pair (g z) x y) :
    ∑ u, w u * ‖mean p (f u)‖ ^ (2*k) ≤ ∑ z, v z * ‖mean p (g z)‖ ^ (2*k) := by
  have form {I : Type} [Fintype I] (a : I → ℝ) (t : I → X → ℂ) :
      ∑ i, a i * ‖mean p (t i)‖ ^ (2*k) =
      ∑ x : Fin k → X, ∑ y : Fin k → X,
        weight p x * weight p y * ∑ i, a i * pair (t i) x y := by
    simp_rw [expand, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  rw [form w f, form v g]
  have pos (x : Fin k → X) : 0 ≤ weight p x := prod_nonneg fun i _ => hp (x i)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (pos x) (pos y))

theorem jensen (r : ℕ) (hr : 1 ≤ r) (w : U → ℝ) (t z : U → ℂ)
    (hw : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1) (ht : ∀ u, ‖t u‖ ≤ 1) :
    ‖mean w (fun u => t u * z u)‖ ^ r ≤ ∑ u, w u * ‖z u‖ ^ r := by
  have hh : ‖mean w (fun u => t u * z u)‖ ≤ ∑ u, w u * ‖z u‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw u)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (ht u)) (hw u)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh r).trans ?_
  have hc := (convexOn_rpow (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)).map_sum_le
    (p := fun u => ‖z u‖) (fun u _ => hw u) total (fun u _ => norm_nonneg (z u))
  simpa only [smul_eq_mul, Real.rpow_natCast] using hc

theorem transfer (k : ℕ) (hk : 0 < k) (p : X → ℝ) (w : U → ℝ) (v : V → ℝ)
    (choose : U → B) (t : U → ℂ) (f : B → U → X → ℂ) (g : B → V → X → ℂ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1)
    (ht : ∀ u, ‖t u‖ ≤ 1)
    (bridge : ∀ b, ∀ x y : Fin k → X,
      ∑ u, w u * pair (f b u) x y ≤ ∑ z, v z * pair (g b z) x y)
    (d : ℝ) (bound : ∀ b, ∑ z, v z * ‖mean p (g b z)‖ ^ (2*k) ≤ d) :
    ‖mean w (fun u => t u * mean p (f (choose u) u))‖ ^ (2*k) ≤
      (Fintype.card B : ℝ) * d := by
  refine (jensen (2*k) (by omega) w t (fun u => mean p (f (choose u) u)) hw total ht).trans ?_
  refine SuffixChoice.adaptive w choose (fun b u => ‖mean p (f b u)‖ ^ (2*k)) d hw
    (fun _ _ => pow_nonneg (norm_nonneg _) _) ?_
  exact fun b => (compare k p w v (f b) (g b) hp (bridge b)).trans (bound b)

end PooledCost.TensorMoment
