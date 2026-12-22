import Pool.OpeningTranslation

namespace PooledCost.SlotProjection

open Finset

theorem weights {K : Type} [Field K] (x y a b c d : K) :
    a + b*x + c*y + d*(x*y) =
    a*((1-x)*(1-y)) + (a+b)*(x*(1-y)) + (a+c)*((1-x)*y) + (a+b+c+d)*(x*y) := by
  ring

theorem separates {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (b : ι → K) (span : ∀ z : K, ∃ a : ι → F, z = ∑ i, a i • b i)
    (l : K →ₗ[F] F) (v : K) (live : l v ≠ 0) :
    Function.Injective (fun u : K => fun i => l (b i * u)) := by
  intro x y h
  by_contra ne
  have one (i : ι) : l (b i * (x-y)) = 0 := by
    rw [mul_sub, map_sub, sub_eq_zero]
    exact congrFun h i
  obtain ⟨a,ha⟩ := span (v / (x-y))
  apply live
  calc
    l v = l (v / (x-y) * (x-y)) := by rw [div_mul_cancel₀ v (sub_ne_zero.mpr ne)]
    _ = 0 := by
      rw [ha, sum_mul, map_sum]
      simp [one]

theorem split {F : Type} [Field F] {ι : Type} [Fintype ι]
    (a x y : ι → F) (nz : (∑ i, a i * (x i - y i)) ≠ 0) :
    ∃ i, x i ≠ y i := by
  by_contra! h
  exact nz (by simp [h])

theorem loss :
    ((4294967197 : ℕ)^256 + (3^200)^24 * 3^154 * 4294967197^12) * (2^170)^2 <
      4294967197^256 * 4294967197^12 := by
  decide

theorem limits (d e n : ℕ) (hd : d ≤ 3932) (he : e ≤ 1455) (hn : 4954 ≤ n) :
    (3 : ℕ)^(1022+d) ≤ 3^n ∧ (9 : ℕ)^(1022+e) ≤ 3^n := by
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show (9 : ℕ) = 3^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exceptional (a b c d : ℕ) (budget : a+b+c+d ≤ 3) :
    (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ d ≤ 1) ∨
    (a ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1) ∨ (b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1) := by
  omega

end PooledCost.SlotProjection
