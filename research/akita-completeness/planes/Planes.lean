import Mathlib

open Finset Module

namespace ResponsePlanes

theorem shortPair {F : Type*} [Field F] (i : F) (sq : i^2 = -1)
    (a b : ℤ) (x : (a : F) + i * (b : F) = 0)
    (small : ∀ n : ℤ, 0 ≤ n → n ≤ 98 → (n : F) = 0 → n = 0)
    (ha : -7 ≤ a ∧ a ≤ 7) (hb : -7 ≤ b ∧ b ≤ 7) : a = 0 ∧ b = 0 := by
  have h : ((a^2 + b^2 : ℤ) : F) = 0 := by
    push_cast
    linear_combination ((a : F) - i*b)*x + (b : F)^2*sq
  have g := small _ (by positivity) (by nlinarith [ha.1, ha.2, hb.1, hb.2]) h
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem lowDigit (x y a b : ℤ) (ha : -4 ≤ a ∧ a ≤ 3) (hb : -4 ≤ b ∧ b ≤ 3)
    (hx : x ≡ a [ZMOD 8]) (hy : y ≡ b [ZMOD 8]) (h : x ≡ y [ZMOD 8]) : a = b := by
  have d := (hx.symm.trans h).trans hy
  unfold Int.ModEq at d
  omega

theorem rankTest {K V W T : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]
    (full : V →ₗ[K] W) (first : V →ₗ[K] T)
    (less : LinearMap.ker full ≤ LinearMap.ker first)
    (rank : finrank K full.range = finrank K first.range)
    (x y : V) (h : first x = first y) : full x = full y := by
  have a := full.finrank_range_add_finrank_ker
  have b := first.finrank_range_add_finrank_ker
  have e : full.ker = first.ker := Submodule.eq_of_le_of_finrank_eq less (by omega)
  have h' : x-y ∈ first.ker := by simp [h]
  rw [← e, LinearMap.mem_ker, map_sub, sub_eq_zero] at h'
  exact h'

theorem determine {α D K : Type*} (z : α → D) (π : D → K)
    (slot : α → Fin 6 → D) (x y : α)
    (recover : ∀ a b, slot a = slot b → z a = z b)
    (read : ∀ a b j, π (slot a j) = π (slot b j) → slot a j = slot b j)
    (rank : π (slot x 0) = π (slot y 0) → ∀ j, π (slot x j) = π (slot y j))
    (low : slot x 0 = slot y 0) : z x = z y :=
  recover x y (funext fun j => read x y j (rank (congrArg π low) j))

theorem latticeRank {V W : Type*} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (f : V →ₗ[ℤ] W) (h : Function.Injective f) : finrank ℤ V ≤ finrank ℚ W := by
  have h₁ := (finBasis ℤ V).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h)
  have h₂ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h₁
  simpa using h₂.fintype_card_le_finrank

theorem residueCover {ι : Type*} {d : ℕ} (s : Finset (ι → ℤ))
    (offset : ι → ℤ) (basis : Fin d → ι → ℤ)
    (form : ∀ x ∈ s, ∃ c : Fin d → ℤ, ∀ j, x j = offset j + 2 * ∑ i, c i * basis i j)
    (unique : ∀ x ∈ s, ∀ y ∈ s, (∀ j, x j ≡ y j [ZMOD 8]) → x = y) :
    s.card ≤ 4^d := by
  classical
  choose c hc using fun x : ↥s => form x x.property
  let code : ↥s → Fin d → ZMod 4 := fun x i => (c x i : ZMod 4)
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply unique x x.property y y.property
    intro j
    rw [hc x j, hc y j]
    apply Int.ModEq.add_left
    change _ ≡ _ [ZMOD 2*4]
    apply Int.ModEq.mul_left'
    apply Int.ModEq.sum
    intro i _
    exact ((ZMod.intCast_eq_intCast_iff _ _ 4).mp (congrFun h i)).mul_right _
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    using Fintype.card_le_of_injective code inj

theorem latticeCover {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ))
    (L : Submodule ℤ (ι → ℤ)) (offset : ι → ℤ)
    (form : ∀ x ∈ s, ∃ v : L, ∀ j, x j = offset j + 2 * v.val j)
    (unique : ∀ x ∈ s, ∀ y ∈ s, (∀ j, x j ≡ y j [ZMOD 8]) → x = y) :
    s.card ≤ 4^(finrank ℤ L) := by
  let b := finBasis ℤ L
  refine residueCover s offset (fun i => (b i).val) ?_ unique
  intro x hx
  obtain ⟨v, hv⟩ := form x hx
  refine ⟨fun i => b.repr v i, fun j => ?_⟩
  have h := congrArg (fun w : L => w.val j) (b.sum_repr v)
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul] at h
  rw [hv j, h]

theorem jointReport {ι R X : Type*} [Fintype ι] [DecidableEq ι] [Fintype R]
    (s : Finset X) (report : X → ι → R) (mass : X → ℝ) (cap : ι → R → ℝ)
    (inject : Set.InjOn report ↑s) (nonneg : ∀ i r, 0 ≤ cap i r)
    (bound : ∀ x ∈ s, mass x ≤ ∏ i, cap i (report x i)) :
    ∑ x ∈ s, mass x ≤ ∏ i, ∑ r, cap i r := by
  classical
  rw [Fintype.prod_sum]
  apply (sum_le_sum bound).trans
  rw [← sum_image (f := fun v : ι → R => ∏ i, cap i (v i)) inject]
  exact sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun i _ => nonneg i _

theorem frozen {X ι : Type*} (z : X → ι → ℤ) (s : Finset X)
    (inj : Function.Injective z)
    (same : ∀ x y j, z x j ≡ z y j [ZMOD 8])
    (decode : ∀ x ∈ s, ∀ y ∈ s, (∀ j, z x j ≡ z y j [ZMOD 8]) → z x = z y) :
    s.card ≤ 1 :=
  Finset.card_le_one.mpr fun x hx y hy => inj (decode x hx y hy (same x y))

theorem twoDigits (x y a b c d : ℤ)
    (ha : -4 ≤ a ∧ a ≤ 3) (hb : -4 ≤ b ∧ b ≤ 3)
    (hc : -4 ≤ c ∧ c ≤ 3) (hd : -4 ≤ d ∧ d ≤ 3)
    (hx : x ≡ a + 8*b [ZMOD 64]) (hy : y ≡ c + 8*d [ZMOD 64])
    (h : x ≡ y [ZMOD 64]) : a = c ∧ b = d := by
  have u := (hx.symm.trans h).trans hy
  unfold Int.ModEq at u
  omega

theorem chainHits {α : Type*} (s : Finset α) (z : α → ℤ)
    (inj : Set.InjOn z ↑s)
    (same : ∀ x ∈ s, ∀ y ∈ s, z x ≡ z y [ZMOD 4])
    (select : ∀ x ∈ s, ∀ y ∈ s, z x ≡ z y [ZMOD 64] → z x = z y) :
    s.card ≤ 16 := by
  classical
  let code : ↥s → ZMod 16 := fun x => ((z x / 4 : ℤ) : ZMod 16)
  have h : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    apply inj x.property y.property
    apply select x x.property y y.property
    have t : (z x / 4 : ℤ) ≡ z y / 4 [ZMOD 16] :=
      (ZMod.intCast_eq_intCast_iff _ _ 16).mp hxy
    have e := same x x.property y y.property
    unfold Int.ModEq at t e ⊢
    omega
  simpa only [Fintype.card_coe, ZMod.card] using Fintype.card_le_of_injective code h

theorem middleChain (n center : ℤ) (hn : 0 ≤ n) (hc : -1 ≤ center ∧ center ≤ 1) :
    ∃ start : ℤ, 0 ≤ start ∧ start + min n 15 ≤ n ∧
      ∀ j : ℤ, start ≤ j → j ≤ start + min n 15 →
        -32 ≤ center - 2*n + 4*j ∧ center - 2*n + 4*j < 32 := by
  refine ⟨max 0 ((2*n - center - 29)/4), ?_, ?_, ?_⟩
  · omega
  · omega
  · intro j hj hj'
    omega

theorem splitChain (a lo hi : ℤ) (center : lo+hi = a) (l h : ℤ)
    (left : lo ≤ l ∧ l ≤ lo+1) (right : hi-1 ≤ h ∧ h ≤ hi) :
    -1 ≤ l+h-a ∧ l+h-a ≤ 1 := by omega

theorem direction (a b t : ℤ) (mul : 32 ∣ t) (same : a ≡ b [ZMOD 2]) :
    a*t ≡ b*t [ZMOD 64] := by
  obtain ⟨d, rfl⟩ := mul
  rw [show a*(32*d) = 32*(a*d) by ring, show b*(32*d) = 32*(b*d) by ring]
  exact Int.ModEq.mul_left' (c := 32) (same.mul_right _)

theorem balancedWeights (a b n : ℕ) (total : a+b = 41*n) (even : 10*n ≤ b)
    (x y : ℚ) (hx : 1 ≤ x) (hy : x ≤ y) :
    x^(31*n) * y^(10*n) ≤ x^a * y^b := by
  have ha : 31*n = a + (b-10*n) := by omega
  have h : 0 ≤ x := by linarith
  rw [ha, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h _)
  have t := pow_le_pow_left₀ h hy (b-10*n)
  apply (mul_le_mul_of_nonneg_right t (pow_nonneg (h.trans hy) (10*n))).trans
  rw [← pow_add, Nat.sub_add_cancel even]

theorem compareSteps (a b A B u v w : ℚ)
    (ones : a ≤ A) (twos : b ≤ B) (h : v ≤ u) (g : w ≤ u) :
    (1-A-B)*u + A*v + B*w ≤ (1-a-b)*u + a*v + b*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ones) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr twos) (sub_nonneg.mpr g)]

theorem intervalStep (f : ℤ → ℚ) (r t : ℤ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (mono : ∀ i j, |i| ≤ |j| → f j ≤ f i) :
    f (t+r+1) ≤ f (t-r) := by
  apply mono
  rw [abs_of_nonneg (show 0 ≤ t+r+1 by omega), abs_le]
  constructor <;> omega

theorem shortPrefix (d : Fin 6 → ℤ)
    (range : ∀ j, -4 ≤ d j ∧ d j ≤ 3)
    (small : -292 ≤ d 0 + 8*d 1 + 64*d 2 + 512*d 3 + 4096*d 4 + 32768*d 5 ∧
      d 0 + 8*d 1 + 64*d 2 + 512*d 3 + 4096*d 4 + 32768*d 5 ≤ 219) :
    d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 0 := by
  have h0 := range 0
  have h1 := range 1
  have h2 := range 2
  have h3 := range 3
  have h4 := range 4
  omega

theorem decodeTwo {ι K : Type*} (π : (ι → ℤ) → K)
    (u v : Fin 6 → ι → ℤ)
    (shortU : ∀ j i, -4 ≤ u j i ∧ u j i ≤ 3)
    (shortV : ∀ j i, -4 ≤ v j i ∧ v j i ≤ 3)
    (read : ∀ j, π (u j) = π (v j) → u j = v j)
    (dec : π (u 0) = π (v 0) → π (u 1) = π (v 1) → ∀ j, π (u j) = π (v j))
    (same : ∀ i, u 0 i + 8*u 1 i ≡ v 0 i + 8*v 1 i [ZMOD 64]) :
    u = v := by
  have low (i : ι) := twoDigits _ _ _ _ _ _ (shortU 0 i) (shortU 1 i)
    (shortV 0 i) (shortV 1 i) (Int.ModEq.refl _) (Int.ModEq.refl _) (same i)
  have h0 : u 0 = v 0 := funext fun i => (low i).1
  have h1 : u 1 = v 1 := funext fun i => (low i).2
  exact funext fun j => read j (dec (congrArg π h0) (congrArg π h1) j)

theorem cancelPaired {K V W T : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup T] [Module K T]
    (first second : V →ₗ[K] W) (opening : V →ₗ[K] T) (output : V →ₗ[K] K)
    (b : W →ₗ[K] K) (d : T →ₗ[K] K) (x y : V)
    (left : output x = b (first x) + d (opening x))
    (right : (0 : K) = b (second y) + d (opening y))
    (same : first x = second y) :
    output x = d (opening (x-y)) := by
  rw [map_sub, map_sub, left, same]
  linear_combination -right

theorem openingPair {R : Type*} [CommRing R] (a b : R) :
    a*b + b*(-a) = 0 := by ring

theorem recombine {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (coeff raw : Fin 11 → W) (f : W →ₗ[K] K)
    (eqn : ∀ j, f (coeff j) + f (raw j) = 0) :
    f (∑ j : Fin 11, (8 : K)^j.val • coeff j) +
      f (∑ j : Fin 11, (8 : K)^j.val • raw j) = 0 := by
  simp only [map_sum, map_smul, ← sum_add_distrib, ← smul_add, eqn, smul_zero, sum_const_zero]

theorem tailSpan {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B C : Submodule K V)
    (hA : finrank K A = 256) (hB : finrank K B = 256)
    (e : ℕ) (hI : finrank K ↥(A ⊓ B) = 256-e) (le : e ≤ 255)
    (size : finrank K C = 256+e) (cover : A ⊔ B ≤ C) : A ⊔ B = C := by
  have h := A.finrank_sup_add_finrank_inf_eq B
  apply Submodule.eq_of_le_of_finrank_eq cover
  omega

theorem charge (h : ℕ) (small : 1 ≤ h ∧ h < 256) :
    13 + (h + 8*h + 2*h) ≤ 24*h ∧ 7 + (h + 8*h) ≤ 16*h ∧
    8 * 511 + 511 + 13 ≤ 24 * 256 ∧ 8 * 511 + 8 ≤ 16 * 256 := by omega

end ResponsePlanes
