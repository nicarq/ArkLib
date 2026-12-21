import Statement
import Mathlib.Algebra.BigOperators.Fin

namespace PooledCost.Absolute

theorem band_sum (f : Fin 4 → ℕ) :
    ∑ j, f (band j) = 80 * f 0 + (160 * f 1 + (32 * f 2 + 240 * f 3)) := by
  rw [Fin.sum_univ_add (a := 80) (b := 432),
    Fin.sum_univ_add (a := 160) (b := 272),
    Fin.sum_univ_add (a := 32) (b := 240)]
  simp (disch := omega) [band, ite_eq_left, ite_eq_right]

end PooledCost.Absolute
