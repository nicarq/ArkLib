import Statement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace FourWord.Physical

theorem prime : Nat.Prime 4294967197 := by
  apply lucas_primality _ 6
  · reduce_mod_char
  intro q hq h
  rw [show 4294967197 - 1 = 2 * 2 * 3 * 13 * 67 * 163 * 2521 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with (((((h|h)|h)|h)|h)|h)|h <;>
    have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h <;>
    rw [e] <;> reduce_mod_char <;> decide

theorem nonsquare : ∀ x : ZMod 4294967197, x ^ 2 ≠ 2 := by
  let : Fact (Nat.Prime 4294967197) := ⟨prime⟩
  intro x h
  have sq : IsSquare (2 : ZMod 4294967197) := ⟨x, by rw [← sq, h]⟩
  have wrong := (ZMod.exists_sq_eq_two_iff (by decide : 4294967197 ≠ 2)).mp sq
  exact (by decide : ¬(4294967197 % 8 = 1 ∨ 4294967197 % 8 = 7)) wrong

end FourWord.Physical
