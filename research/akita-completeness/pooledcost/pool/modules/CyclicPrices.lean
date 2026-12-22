import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.CyclicPrices

variable {n : ℕ}

noncomputable def filterSum (n : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range n, z⁻¹ ^ j

def tilted (w : ℝ) (z : Fin n → ℂ) : Prop :=
  ∀ y : ℤ, (∑ i, z i ^ y).re = if y % (n : ℤ) = 0 then n * w ^ y else 0

theorem roots (w : ℝ) (ω : ℂ) (root : IsPrimitiveRoot ω n) :
    tilted w (fun i : Fin n => (w : ℂ) * ω ^ i.val) := by
  intro y
  have swap (m : ℕ) : (ω ^ m) ^ y = (ω ^ y) ^ m := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have sums : (∑ i : Fin n, ((w : ℂ) * ω ^ i.val) ^ y) =
      (w : ℂ) ^ y * ∑ j ∈ Finset.range n, (ω ^ y) ^ j := by
    simp only [mul_zpow, swap, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ y) ^ j)]
  rw [sums]
  have rule := (root.zpow_eq_one_iff_dvd y).trans Int.dvd_iff_emod_eq_zero
  split
  next h =>
    rw [rule.mpr h, ← Complex.ofReal_zpow]
    simp [mul_comm]
    exact Or.inl (by rw [← Complex.ofReal_zpow, Complex.ofReal_re])
  next h =>
    have cycle : (ω ^ y) ^ n = 1 := by rw [← swap, root.pow_eq_one, one_zpow]
    have vanish : (∑ j ∈ Finset.range n, (ω ^ y) ^ j) = 0 := by
      have a := geom_sum_mul (ω ^ y) n
      rw [cycle, sub_self] at a
      exact (mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr (mt rule.mp h))
    rw [vanish, mul_zero, Complex.zero_re]

def step (y : ℤ) : ℝ := if 0 ≤ y then 1 else 0

theorem one_tail (z : Fin n → ℂ) (w : ℝ) (y : ℤ)
    (hn : 0 < n) (hw : 1 ≤ w) (hz : ∀ i, z i ≠ 0) (s : tilted w z) :
    n * step y ≤ (∑ i, z i ^ y * filterSum n (z i)).re := by
  let p (j : ℕ) : ℝ := if (y - j) % (n : ℤ) = 0 then n * w ^ (y - (j : ℤ)) else 0
  have exactSum (j : ℕ) : (∑ i, z i ^ y * (z i)⁻¹ ^ j).re = p j := by
    have t (i : Fin n) : z i ^ y * (z i)⁻¹ ^ j = z i ^ (y - (j : ℤ)) := by
      rw [zpow_sub₀ (hz i), zpow_natCast, inv_pow, div_eq_mul_inv]
    simp_rw [t]
    exact s _
  have eq : (∑ i, z i ^ y * filterSum n (z i)).re = ∑ j ∈ Finset.range n, p j := by
    simp only [filterSum, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => exactSum j
  rw [eq]
  have pos (j : ℕ) (_ : j ∈ Finset.range n) : 0 ≤ p j := by
    unfold p
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by linarith) _)
    · exact le_rfl
  unfold step
  split
  next hy =>
    let j := y.toNat % n
    have hj : (j : ℤ) = y % (n : ℤ) := by
      rw [show j = y.toNat % n from rfl, Int.natCast_emod, Int.toNat_of_nonneg hy]
    have small : (j : ℤ) ≤ y := by
      calc
        _ ≤ (y.toNat : ℤ) := Int.ofNat_le.mpr (Nat.mod_le _ _)
        _ = y := Int.toNat_of_nonneg hy
    have hit : (y - j) % (n : ℤ) = 0 := by
      rw [hj, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    refine le_trans ?_ (Finset.single_le_sum pos (Finset.mem_range.mpr (Nat.mod_lt y.toNat hn)))
    change (n : ℝ) * 1 ≤ p j
    unfold p
    rw [ite_eq_left hit]
    exact mul_le_mul_of_nonneg_left (one_le_zpow₀ hw (sub_nonneg.mpr small)) (Nat.cast_nonneg _)
  next =>
    rw [mul_zero]
    exact Finset.sum_nonneg pos

noncomputable def kernel (n : ℕ) (z : ℂ) : ℂ :=
  z ^ (-496 : ℤ) * (1 + z ^ (-33 : ℤ)) * filterSum n z

theorem both (z : Fin n → ℂ) (w : ℝ) (x : ℤ) (hn : 0 < n)
    (hw : 1 ≤ w) (hz : ∀ i, z i ≠ 0) (s : tilted w z) :
    n * (step (x - 496) + step (x - 529)) ≤
      (∑ i, kernel n (z i) * z i ^ x).re := by
  have term (i : Fin n) :
      kernel n (z i) * z i ^ x = z i ^ (x - 496) * filterSum n (z i) +
        z i ^ (x - 529) * filterSum n (z i) := by
    rw [show x - 496 = x + (-496) by ring, show x - 529 = x + (-496) + (-33) by ring,
      zpow_add₀ (hz i) _ (-33), zpow_add₀ (hz i) x (-496)]
    unfold kernel
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Complex.add_re, mul_add]
  exact add_le_add (one_tail z w _ hn hw hz s) (one_tail z w _ hn hw hz s)

theorem charge {Ω : Type} [Fintype Ω] (z : Fin n → ℂ) (w : ℝ) (p : Ω → ℝ)
    (x : Ω → ℤ) (hn : 0 < n) (hw : 1 ≤ w) (hz : ∀ i, z i ≠ 0) (s : tilted w z)
    (hp : ∀ a, 0 ≤ p a) :
    n * (∑ a, p a * (step (x a - 496) + step (x a - 529))) ≤
      ∑ i, ‖kernel n (z i)‖ * ‖∑ a, (p a : ℂ) * z i ^ x a‖ := by
  have point (a : Ω) : n * (p a * (step (x a - 496) + step (x a - 529))) ≤
      (∑ i, kernel n (z i) * ((p a : ℂ) * z i ^ x a)).re := by
    have eq : (∑ i, kernel n (z i) * ((p a : ℂ) * z i ^ x a)) =
        (p a : ℂ) * (∑ i, kernel n (z i) * z i ^ x a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (both z w _ hn hw hz s) (hp a)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun a _ => point a) ?_
  rw [← Complex.re_sum, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, ← norm_mul]
  exact Complex.re_le_norm _

theorem geometric (z : ℂ) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1)
    (cycle : z⁻¹ ^ n = (u : ℂ)) :
    ‖kernel n z‖ * ‖1-z⁻¹‖ ≤ ‖z ^ (-496 : ℤ)‖ * ‖1 + z ^ (-33 : ℤ)‖ := by
  have eq : filterSum n z * (1 - z⁻¹) = ((1-u : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← cycle]
    unfold filterSum
    rw [← neg_sub, mul_neg, geom_sum_mul, neg_sub]
  have k : ‖filterSum n z‖ * ‖1-z⁻¹‖ ≤ 1 := by
    rw [← norm_mul, eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [lo]
  unfold kernel
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) k

end PooledCost.CyclicPrices
