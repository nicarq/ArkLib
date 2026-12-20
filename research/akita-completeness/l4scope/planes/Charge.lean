import Mathlib

namespace AkitaL4Charge

/-- `directl3/Direct.lean`, `exhaustionChord`, solved for the exhaustion term. -/
theorem chord (n : ℕ) (q a : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1) :
    q^n ≤ a^n + max 0 (q-a) / (1-a) := by
  have hpos : 0 < 1-a := sub_pos.mpr ha1
  have key : (1-a)*(q^n-a^n) ≤ max 0 (q-a) := by
    rcases le_total q a with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hpos.le
        (sub_nonpos.mpr (pow_le_pow_left₀ hq h n))).trans (le_max_left _ _)
    rw [max_eq_right (sub_nonneg.mpr h)]
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have hpow := pow_le_one₀ hq h1 (n := n)
      rw [pow_succ, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left ih ha,
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hpos.le (sub_nonneg.mpr h))]
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith

/-- The affine one-attempt bound of `admissionlaw/orbit.md` turned into an
exhaustion bound that is a hinge in the input energy `E`. -/
theorem energyCharge (n : ℕ) (q a g e S E Ea : ℝ)
    (hq : 0 ≤ q) (h1 : q ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1) (hg : 0 < g) (hS : 0 < S)
    (level : 31*Ea = S*(1-e-(1-a)/g))
    (attempt : q ≤ 1-g*(1-e-31*E/S)) :
    q^n ≤ a^n + 31*g/(S*(1-a)) * max 0 (E-Ea) := by
  have hpos : 0 < 1-a := sub_pos.mpr ha1
  have gap : q-a ≤ 31*g/S*(E-Ea) := by
    have hEa : 31*Ea/S = 1-e-(1-a)/g := by rw [level]; field_simp
    have h : 31*g/S*(E-Ea) = g*(31*E/S) - g*(31*Ea/S) := by ring
    have h2 : g*(1-e-(1-a)/g) = g*(1-e)-(1-a) := by field_simp
    rw [hEa, h2] at h
    linarith
  have slope : 0 ≤ 31*g/S := by positivity
  have hinge : max 0 (q-a) ≤ 31*g/S * max 0 (E-Ea) :=
    max_le (mul_nonneg slope (le_max_left _ _))
      (gap.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) slope))
  calc
    q^n ≤ a^n + max 0 (q-a)/(1-a) := chord n q a hq h1 ha ha1
    _ ≤ a^n + (31*g/S * max 0 (E-Ea))/(1-a) := by gcongr
    _ = a^n + 31*g/(S*(1-a)) * max 0 (E-Ea) := by field_simp

/-- Splitting the allowance between the response planes, the partial openings,
the images and the binary suffix. -/
theorem splitAllowance (U P T C u p t c Ea : ℝ) (suffix : C ≤ c) (room : u+p+t+c ≤ Ea) :
    max 0 (U+P+T+C-Ea) ≤ max 0 (U-u) + max 0 (P-p) + max 0 (T-t) := by
  have hU := le_max_right (0:ℝ) (U-u)
  have hP := le_max_right (0:ℝ) (P-p)
  have hT := le_max_right (0:ℝ) (T-t)
  have zU := le_max_left (0:ℝ) (U-u)
  have zP := le_max_left (0:ℝ) (P-p)
  have zT := le_max_left (0:ℝ) (T-t)
  exact max_le (by linarith) (by linarith)

/-- Hinge from a second, fourth and sixth moment about any centre. -/
theorem hingeSecond (y t : ℝ) : 4*t*max 0 (y-t) ≤ y^2 := by
  rcases le_total (y-t) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h]; nlinarith [sq_nonneg (y-2*t)]

theorem hingeFourth (y t : ℝ) (ht : 0 ≤ t) : 256*t^3*max 0 (y-t) ≤ 27*y^4 := by
  rcases le_total (y-t) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h]
    have hy : 0 ≤ y := by linarith
    have id : 27*y^4 - 256*t^3*(y-t) = (3*y-4*t)^2*(3*y^2+8*t*y+16*t^2) := by ring
    have : 0 ≤ (3*y-4*t)^2*(3*y^2+8*t*y+16*t^2) := by positivity
    linarith

theorem hingeSixth (y t : ℝ) (ht : 0 ≤ t) : 46656*t^5*max 0 (y-t) ≤ 3125*y^6 := by
  rcases le_total (y-t) 0 with h | h
  · rw [max_eq_left h, mul_zero]; positivity
  · rw [max_eq_right h]
    have hy : 0 ≤ y := by linarith
    have id : 3125*y^6 - 46656*t^5*(y-t) =
        (5*y-6*t)^2*(125*y^4+300*y^3*t+540*y^2*t^2+864*y*t^3+1296*t^4) := by ring
    have : 0 ≤ (5*y-6*t)^2*(125*y^4+300*y^3*t+540*y^2*t^2+864*y*t^3+1296*t^4) := by positivity
    linarith

/-- The identity behind the high plane: `z = 32 h + u` at one coefficient. -/
theorem highPlane (z u h : ℝ) (digits : z = 32*h+u) : 1024*h^2 = z^2+u^2-2*z*u := by
  subst digits; ring

/-- Weighted triangle inequality in the form used for `U + H`. -/
theorem highLinear (z u h θ : ℝ) (hθ : 0 < θ) (digits : z = 32*h+u) :
    1024*h^2 ≤ (1+1/θ)*z^2 + (1+θ)*u^2 := by
  rw [highPlane z u h digits]
  have h1 : 0 ≤ (z/θ+u)^2*θ := by positivity
  have h2 : (z/θ+u)^2*θ = z^2/θ + 2*z*u + θ*u^2 := by field_simp; ring
  have h3 : (1+1/θ)*z^2 = z^2 + z^2/θ := by ring
  nlinarith

/-- Section 3.3 of planes.md. Each disagreeing sign replaces +16 by -16. -/
def row16Response (s pattern : Fin 31 → Bool) : ℤ :=
  496 - 32 * ((Finset.univ.filter fun k => s k ≠ pattern k).card : ℤ)

theorem row16Digit (s pattern : Fin 31 → Bool) :
    (row16Response s pattern + 16) % 32 - 16 = -16 := by
  unfold row16Response
  omega

theorem row16Pass (s pattern : Fin 31 → Bool) :
    (-528 ≤ row16Response s pattern ∧ row16Response s pattern ≤ 495) ↔ s ≠ pattern := by
  let d := Finset.univ.filter fun k => s k ≠ pattern k
  have hcard : d.card ≤ 31 := by
    simpa using (Finset.card_le_univ d)
  have hz : d.card = 0 ↔ s = pattern := by
    rw [Finset.card_eq_zero]
    constructor
    · intro h
      funext k
      by_contra hk
      have hmem : k ∈ d := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      simp [h] at hmem
    · rintro rfl
      simp [d]
  change (-528 ≤ 496 - 32 * (d.card : ℤ) ∧ 496 - 32 * (d.card : ℤ) ≤ 495) ↔ _
  rw [ne_eq, ← not_congr hz]
  omega

/-- For fixed support in row16 the pattern depends only on the coefficient,
so the same 128 patterns apply at all 512 positions. H is high-plane energy. -/
theorem row16Excess (pattern : Fin 128 → Fin 31 → Bool) (H : (Fin 31 → Bool) → ℝ)
    (hn : ∀ s, 0 ≤ H s) (u : ℝ) (hu : u ≤ 12240062) :
    17000000 ≤ (∑ s : Fin 31 → Bool,
      if s ∈ Finset.univ.image pattern then (0 : ℝ)
      else max 0 (256 * 114688 + H s - u)) / 2^31 := by
  let bad := Finset.univ.image pattern
  have hb : bad.card ≤ 128 := by simpa using (Finset.card_image_le (f := pattern)
    (s := Finset.univ))
  have hcard : (Finset.univ \ bad).card ≥ 2^31 - 128 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.sub_le_sub_left hb _
  have hc : (2147483520 : ℝ) ≤ ((Finset.univ \ bad).card : ℝ) := by
    norm_num at hcard
    exact_mod_cast hcard
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2^31)]
  calc
    _ ≤ ((Finset.univ \ bad).card : ℝ) * 17120066 := by linarith
    _ = ∑ _s ∈ Finset.univ \ bad, (17120066 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.univ \ bad, max 0 (256 * 114688 + H s - u) := by
      exact Finset.sum_le_sum fun s _ => le_max_of_le_right (by linarith [hn s])
    _ = _ := by
      rw [show Finset.univ \ bad = Finset.univ.filter (fun s => s ∉ bad) by
        ext s; simp, Finset.sum_filter]
      simp only [bad, ite_not]

end AkitaL4Charge
