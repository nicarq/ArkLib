import Pool.PointBox

namespace PooledCost.PairClasses

open PrefixPhase
open scoped ComplexConjugate

variable {U M Y : Type} [Fintype U] [Fintype M] [Fintype Y]

theorem comparison (w : U → ℝ) (p : M → ℝ) (q : Y → ℝ)
    (hw : ∀ u, 0 ≤ w u) (tw : ∑ u, w u = 1)
    (hp : ∀ i, 0 ≤ p i) (tp : ∑ i, p i = 1) (hq : ∀ j, 0 ≤ q j)
    (A : U → M → ℂ) (G : U → M → Y → ℂ) (b : Y → Y → ℝ)
    (unit : ∀ u i, power (A u i) = 1)
    (bound : ∀ y z, ∑ u, w u * ∑ i, p i * paired (G u i y) (G u i z) ≤ b y z) :
    power (avg w fun u => avg p fun i => A u i * avg q (G u i)) ≤
      ∑ y, q y * ∑ z, q z * b y z := by
  have first := PointBox.average w (fun u => avg p fun i => A u i * avg q (G u i)) hw tw
  refine first.trans ?_
  have mask (u : U) :=
    PointBox.average p (fun i => A u i * avg q (G u i)) hp tp
  simp_rw [PointBox.multiply, unit, one_mul, paired_average q] at mask
  refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (mask u) (hw u)).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have reorder (f : M → U → Y → Y → ℝ) :
      (∑ i, ∑ u, ∑ y, ∑ z, f i u y z) = ∑ y, ∑ z, ∑ u, ∑ i, f i u y z := by
    conv_lhs =>
      arg 2
      ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [reorder]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  have h := mul_le_mul_of_nonneg_left (bound y z) (mul_nonneg (hq y) (hq z))
  simp only [mul_assoc] at h
  simp only [Finset.mul_sum] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)

theorem square (w : U → ℝ) (p : M → ℝ)
    (hw : ∀ u, 0 ≤ w u) (tw : ∑ u, w u = 1)
    (a b : U → ℂ) (f g : U → M → ℂ)
    (ha : ∀ u, power (a u) = 1) (hb : ∀ u, power (b u) = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (bound : ∑ u, w u * power (avg p fun i => f u i * conj (g u i)) ≤ t^2) :
    (∑ u, w u * ∑ i, p i * paired (a u * f u i) (b u * g u i)) ≤ t := by
  have h (u : U) := PointBox.remove p (f u) (g u) (a u) (b u) (ha u) (hb u)
  have upper := (real_average w
    (fun u => ∑ i, p i * paired (a u * f u i) (b u * g u i)) hw tw).trans
    ((Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (hw u)).trans bound)
  exact le_of_sq_le_sq upper ht

theorem extract (n d e r : ℚ) (loss : 8600*e ≤ 34*r)
    (deleted : r ≤ 18*(3322+1024*66)) (weighted : n ≤ d+e) :
    (7*728 ≤ d + 11/30*e → 15187 + (132/86)*n ≤ 86/10*d) ∧
    (6*785 ≤ d + 11/30*e → 12460 + (132/86)*n ≤ 86/10*d) := by
  constructor <;> intro h <;> linarith only [loss, deleted, weighted, h]

end PooledCost.PairClasses
