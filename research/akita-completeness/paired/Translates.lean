import Derivative

open scoped BigOperators ComplexConjugate
open Finset AkitaDerivative

namespace AkitaTranslates

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]

theorem re_average (f : I → ℂ) : (𝔼 i, f i).re = 𝔼 i, (f i).re := by
  simp [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Complex.mul_re, Complex.re_sum]

omit [Nonempty I] in
theorem conj_average (f : I → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp [Fintype.expect_eq_sum_div_card]

omit [Fintype G] in
theorem diff_comm (f : G → ℂ) (h t : G) : diff (diff f h) t = diff (diff f t) h := by
  funext x
  simp only [diff, map_mul, starRingEnd_self_apply, add_right_comm x h t]
  ring

theorem average_diff (f : G → ℂ) :
    (𝔼 h, (𝔼 x, diff f h x).re) = ‖𝔼 x, f x‖ ^ 2 := by
  rw [← re_average, expect_comm]
  have inner (x : G) : (𝔼 h, diff f h x) = f x * conj (𝔼 z, f z) := by
    simp only [diff, ← mul_expect, ← conj_average]
    congr 2
    exact Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ => rfl)
  simp only [inner, ← expect_mul, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_re]

omit [Fintype I] [Nonempty I] in
theorem translate_identity (s : I → G) (f : G → ℂ) (i j : I) :
    (𝔼 x, f (x + s i) * conj (f (x + s j))) = 𝔼 x, diff f (s j - s i) x := by
  rw [← shift (diff f (s j - s i)) (s i)]
  simp [diff, add_assoc]

omit [Fintype G] in
theorem smooth_square (s : I → G) (f : G → ℂ) (x : G) :
    ‖𝔼 i, f (x + s i)‖ ^ 2 =
      𝔼 i, 𝔼 j, (f (x + s i) * conj (f (x + s j))).re := by
  simp only [← re_average, ← mul_expect, ← expect_mul, ← conj_average, Complex.mul_conj,
    ← Complex.sq_norm, Complex.ofReal_re]

theorem averaged_difference (s : I → G) (f : G → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 i, 𝔼 j, (𝔼 x, diff f (s j - s i) x).re := by
  let g (x : G) := 𝔼 i, f (x + s i)
  have av : (𝔼 x, g x) = 𝔼 x, f x := by
    unfold g
    rw [expect_comm]
    simp only [shift, Fintype.expect_const]
  calc
    _ = ‖𝔼 x, g x‖ ^ 2 := by rw [av]
    _ ≤ (𝔼 x, ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (triangle _) 2
    _ ≤ 𝔼 x, ‖g x‖ ^ 2 := square _
    _ = _ := by
      simp only [g, smooth_square]
      rw [expect_comm]
      apply expect_congr rfl
      intro i _
      rw [expect_comm]
      simp only [← re_average, translate_identity]

theorem moment_translate (s : I → G) (f : G → ℂ) (n : ℕ) :
    moment (n + 2) f ≤ 𝔼 i, 𝔼 j, moment (n + 1) (diff f (s j - s i)) := by
  induction n generalizing f with
  | zero =>
    simp only [moment]
    refine (expect_le_expect (s := univ) (fun h _ => averaged_difference s (diff f h))).trans ?_
    rw [expect_comm]
    apply expect_le_expect
    intro i _
    rw [expect_comm]
    apply expect_le_expect
    intro j _
    simp only [diff_comm f _ (s j - s i), average_diff, le_refl]
  | succ n ih =>
    rw [moment]
    refine (expect_le_expect (s := univ) (fun h _ => ih (diff f h))).trans ?_
    rw [expect_comm]
    apply expect_le_expect
    intro i _
    rw [expect_comm]
    apply expect_le_expect
    intro j _
    simp only [diff_comm f _ (s j - s i), moment, le_refl]

omit [Fintype G] in
theorem diff_unit (f : G → ℂ) (hf : ∀ x, ‖f x‖ = 1) (h x : G) : ‖diff f h x‖ = 1 := by
  simp [diff, hf]

theorem diff_distance (f g : G → ℂ) (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1)
    (h : G) : (𝔼 x, ‖diff f h x - diff g h x‖) ≤ 2 * 𝔼 x, ‖f x - g x‖ := by
  have point (x : G) : ‖diff f h x - diff g h x‖ ≤
      ‖f x - g x‖ + ‖f (x+h) - g (x+h)‖ := by
    have id : diff f h x - diff g h x = (f x - g x) * conj (f (x+h)) +
        g x * conj (f (x+h) - g (x+h)) := by
      simp only [diff, map_sub]
      ring
    rw [id]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, RCLike.norm_conj, hf, hg, mul_one, one_mul, le_refl]
  have trans : (𝔼 x, ‖f (x+h) - g (x+h)‖) = 𝔼 x, ‖f x - g x‖ :=
    Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  refine (expect_le_expect (s := univ) (fun x _ => point x)).trans ?_
  rw [expect_add_distrib, trans, two_mul]

theorem quadratic (a b k : ℝ) (hk : 0 < k) :
    (a + b) ^ 2 ≤ (1 + 1 / k) * a ^ 2 + (k + 1) * b ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (a - k * b)]

theorem perturb (d : ℕ) (f g : G → ℂ) (p k : ℝ) (hk : 0 < k)
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1)
    (he : (𝔼 x, ‖f x - g x‖) ≤ p) :
    moment (d + 1) f ≤ (1 + 1 / k) * moment (d + 1) g + (k + 1) * (2^d * p)^2 := by
  induction d generalizing f g p with
  | zero =>
    simp only [moment, pow_zero, one_mul]
    refine le_trans ?_ (quadratic _ _ _ hk)
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h : ‖(𝔼 x, f x) - (𝔼 x, g x)‖ ≤ p := by
      rw [← expect_sub_distrib]
      exact (triangle _).trans he
    calc
      _ ≤ ‖(𝔼 x, f x) - (𝔼 x, g x)‖ + ‖𝔼 x, g x‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  | succ d ih =>
    have bound (h : G) := ih (diff f h) (diff g h) (2*p)
      (diff_unit f hf h) (diff_unit g hg h)
      ((diff_distance f g hf hg h).trans (by gcongr))
    simp only [moment]
    refine (expect_le_expect (s := univ) (fun h _ => bound h)).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, pow_succ (2 : ℝ) d, mul_assoc (2^d) 2 p]

theorem sparse_pair (s t : I → G) (f : G → ℂ) (n : ℕ) :
    moment (n+3) f ≤ 𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l,
      moment (n+1) (diff (diff f (s j-s i)) (t l-t k)) := by
  refine (moment_translate s f (n+1)).trans ?_
  apply expect_le_expect
  intro i _
  apply expect_le_expect
  intro j _
  exact moment_translate t _ n

omit [Fintype G] in
theorem character_diff (f u : G → ℂ) (hu : ∀ x, ‖u x‖ = 1)
    (add : ∀ x y, u (x+y) = u x * u y) (t : G) :
    diff (fun x => u x * f x) t = fun x => conj (u t) * diff f t x := by
  funext x
  have id : u x * conj (u x) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hu]
    norm_num
  simp only [diff, add, map_mul]
  linear_combination (f x * conj (u t) * conj (f (x+t))) * id

end AkitaTranslates
