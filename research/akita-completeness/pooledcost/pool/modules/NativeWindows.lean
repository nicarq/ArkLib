import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

namespace PooledCost.NativeWindows

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem combine (early : A →+ B) (late : A →+ C)
    (onto : Function.Surjective early)
    (gain : ∀ c, ∃ t, early t = 0 ∧ late t = c) :
    Function.Surjective (early.prod late) := by
  rintro ⟨b, c⟩
  obtain ⟨x, hx⟩ := onto b
  obtain ⟨y, hy, hz⟩ := gain (c - late x)
  refine ⟨x + y, Prod.ext ?_ ?_⟩
  · change early (x + y) = _
    rw [map_add, hx, hy, add_zero]
  · change late (x + y) = _
    rw [map_add, hz, add_sub_cancel]

theorem shifted [Fintype A] [Fintype B] (f : A →+ B)
    (onto : Function.Surjective f) (b : B) (g : B → ℚ) :
    Fintype.card B * (∑ a, g (b + f a)) = Fintype.card A * ∑ y, g y := by
  have h (c : B) : (∑ a, g (b + f a)) = ∑ a, g (b + f a + c) := by
    obtain ⟨t, rfl⟩ := onto c
    symm
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun a => by
      change g (b + f a + f t) = g (b + f (a + t))
      rw [map_add, add_assoc]
  calc
    _ = ∑ _c : B, ∑ a, g (b + f a) := by simp [nsmul_eq_mul]
    _ = ∑ c : B, ∑ a, g (b + f a + c) := Finset.sum_congr rfl fun c _ => h c
    _ = ∑ _a : A, ∑ y, g y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft (b + f a)) g
    _ = _ := by simp [nsmul_eq_mul]

theorem projection [Fintype A] [Fintype B] [Fintype C]
    (early : A →+ B) (late : A →+ C)
    (onto : Function.Surjective early)
    (gain : ∀ c, ∃ t, early t = 0 ∧ late t = c)
    (b : B) (c : C) (g : B → C → ℚ) :
    (Fintype.card B : ℚ) * Fintype.card C * (∑ a, g (b + early a) (c + late a)) =
      Fintype.card A * ∑ y, ∑ z, g y z := by
  have h := shifted _ (combine early late onto gain) (b,c) fun x => g x.1 x.2
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at h
  exact h

theorem selected {m n k : ℕ} (d : Reached m n)
    (w : Fin k → ℚ) (h : Fin k → Reached m n) (bad : Fin k → Bool)
    (low high p : ℚ) (hl : 0 ≤ low) (hle : low ≤ high)
    (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1)
    (split : 10 ^ 9 * expected d ≤ ∑ i, w i * (10 ^ 9 * expected (h i)))
    (good : ∀ i, bad i = false → 10 ^ 9 * expected (h i) ≤ low)
    (fallback : ∀ i, bad i = true → 10 ^ 9 * expected (h i) ≤ high)
    (raw : (∑ i, w i * (if bad i then 1 else 0)) ≤ 251 / 250 * p) :
    10 ^ 9 * expected d ≤ low + (high - low) * (251 / 250 * p) := by
  refine split.trans ?_
  calc
    _ ≤ ∑ i, w i * (low + (if bad i then 1 else 0) * (high - low)) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pos i)
      cases hb : bad i
      · simpa using good i hb
      · simpa using fallback i hb
    _ = (∑ i, w i) * low + (∑ i, w i * (if bad i then 1 else 0)) * (high - low) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      have small := mul_le_mul_of_nonneg_right total hl
      have large := mul_le_mul_of_nonneg_right raw (sub_nonneg.mpr hle)
      rw [mul_comm (high - low)]
      exact add_le_add (by simpa using small) large

theorem two_groups {m n k : ℕ} (d : Reached m n)
    (w : Fin k → ℚ) (h : Fin k → Reached m n) (bad : Fin k → Bool)
    (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i ≤ 1)
    (split : 10 ^ 9 * expected d ≤ ∑ i, w i * (10 ^ 9 * expected (h i)))
    (good : ∀ i, bad i = false → 10 ^ 9 * expected (h i) ≤ 91500)
    (fallback : ∀ i, bad i = true → 10 ^ 9 * expected (h i) ≤ 6916000)
    (raw : (∑ i, w i * (if bad i then 1 else 0)) ≤ 251 / 250 * (128 / 100000)) :
    10 ^ 9 * expected d ≤ 100309 := by
  have hbound := selected d w h bad 91500 6916000 (128 / 100000)
    (by norm_num) (by norm_num) pos total split good fallback raw
  exact hbound.trans (by norm_num)

end PooledCost.NativeWindows
