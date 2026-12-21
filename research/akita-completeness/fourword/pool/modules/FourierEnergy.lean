import Statement
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace FourWord.Parseval

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem energy (p : G → ℝ) :
    ∑ ψ : AddChar G ℂ, ‖∑ i, (p i : ℂ) * ψ i‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ i, p i ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have pair (ψ : AddChar G ℂ) (j : G) :
      (p i : ℂ) * ψ i * ((p j : ℂ) * conj (ψ j)) =
        (p i : ℂ) * (p j : ℂ) * ψ (i - j) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ring
  simp_rw [pair, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero,
    mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq]
  ring

end FourWord.Parseval
