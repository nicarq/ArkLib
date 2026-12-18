import Mathlib

open Finset Module LinearMap

namespace AkitaSideLaw

section Forms

variable {F K I J : Type*} [Field F] [Field K] [Algebra F K]
  [Fintype I] [Fintype J] [DecidableEq I]

theorem liftEquations (a : J → I → F)
    (span : ∀ i : I, ∃ u : J → F, ∀ j : I, ∑ k, u k * a k j = if j = i then 1 else 0)
    (z : I → K) (vanish : ∀ k, ∑ j, algebraMap F K (a k j) * z j = 0) :
    ∀ i, z i = 0 := by
  intro i
  obtain ⟨u, hu⟩ := span i
  calc
    z i = ∑ j, algebraMap F K (∑ k, u k * a k j) * z j := by
      simp [hu, apply_ite (algebraMap F K)]
    _ = ∑ k, algebraMap F K (u k) * (∑ j, algebraMap F K (a k j) * z j) := by
      simp_rw [map_sum, sum_mul, map_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = 0 := by simp [vanish]

theorem purePower {T R : Type*} (z : R → K) (x : Fin 3 → K) (n : ℕ)
    (mono : T → K) (pure : ∀ i, ∃ t, mono t = x i ^ n)
    (has : ∃ i, x i ≠ 0) (zero : ∀ t r, mono t * z r = 0) :
    ∀ r, z r = 0 := by
  obtain ⟨i, hi⟩ := has
  obtain ⟨t, ht⟩ := pure i
  intro r
  have h := zero t r
  rw [ht] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hi)

omit [DecidableEq I] in
theorem killBackground (f : I → K) (u : I → K)
    (w : I → K) (hu : ∑ i, w i * u i = 0) :
    (∑ i, w i * (f i + u i)) = ∑ i, w i * f i := by
  simp_rw [mul_add, sum_add_distrib]
  rw [hu, add_zero]

theorem multiplyEquation (x y z t a b c : K) (hz : a*x+b*y+c*z = 0) :
    a*(t*x)+b*(t*y)+c*(t*z) = 0 := by
  linear_combination t * hz

theorem recoverSingleMask (m n a fixed : K) (ha : a ≠ 0)
    (hm : m*a + fixed = 0) (hn : n*a + fixed = 0) : m = n := by
  exact mul_right_cancel₀ ha (add_right_cancel (hm.trans hn.symm))

end Forms

theorem packet (r k b : ℕ) (hb : b < 2) :
    (256*r+2*k+b)/6 = (128*r+k)/3 ∧
    (256*r+2*k+b)%6 = 2*((128*r+k)%3)+b := by omega

theorem upperLane (r k : ℕ) (hk : 112 ≤ k) (h : k < 128) (t : Fin 3) :
    110 ≤ k - t.val ∧ k - t.val < 128 ∧
    ((128*r+k)%3 = t.val → (128*r+(k-t.val))%3 = 0) := by omega

section Repair

variable {K V B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

theorem fullImage (f : V →ₗ[K] B) (g : V →ₗ[K] K)
    (v : V) (hv : f v = 0) (hn : g v ≠ 0) (b : B) (a : K) :
    (∃ u, f u = b ∧ g u = a) ↔ b ∈ LinearMap.range f := by
  constructor
  · rintro ⟨u, hu, -⟩
    exact ⟨u, hu⟩
  · rintro ⟨w, hw⟩
    refine ⟨w + ((a-g w)/g v) • v, by simp [hv, hw], ?_⟩
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
    abel

variable [FiniteDimensional K V]

theorem loseOne (f g : V →ₗ[K] B) (h : finrank K (LinearMap.range g) ≤ 1) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (f.domRestrict (LinearMap.ker g))) + 1 := by
  let i : LinearMap.ker (f.domRestrict (LinearMap.ker g)) →ₗ[K] LinearMap.ker f :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective i := by
    intro v w eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : LinearMap.ker f => a.val) eq
  have hi := LinearMap.finrank_le_finrank_of_injective hinj
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  have c := (f.domRestrict (LinearMap.ker g)).finrank_range_add_finrank_ker
  omega

theorem moduloSmallSpace (f : V →ₗ[K] B) (covered : finrank K (LinearMap.ker f) ≤ 3)
    (dim : 16 ≤ finrank K V) : 13 ≤ finrank K (LinearMap.range f) := by
  have h := f.finrank_range_add_finrank_ker
  omega

theorem residualAfterFilling (g : V →ₗ[K] B)
    (h : finrank K (LinearMap.range g) ≤ 11)
    (P : Submodule K V) : finrank K (LinearMap.range (g.domRestrict P)) ≤ 11 := by
  exact le_trans (Submodule.finrank_mono (show LinearMap.range (g.domRestrict P) ≤
    LinearMap.range g from by rintro x ⟨y,rfl⟩; exact ⟨y.val,rfl⟩)) h

end Repair

theorem removeTwo (d : ℕ) (h : d ≤ 2) (n : ℕ) (hn : 122 ≤ n) :
    28 ≤ n - 8*d - 78 := by omega

theorem hankelMargin (r gap : ℕ) (hr : 35 ≤ r) (hg : 28 ≤ gap) :
    1500 + 3 + 64*r + 832*(r-35) < 4*(8*r*gap-6904) := by
  have h : 224*r ≤ 8*r*gap := by
    convert Nat.mul_le_mul_left (8*r) hg using 1
    ring
  have sub : 224*r-6904 ≤ 8*r*gap-6904 := Nat.sub_le_sub_right h 6904
  exact lt_of_lt_of_le (by omega : 1500 + 3 + 64*r + 832*(r-35) < 4*(224*r-6904))
    (Nat.mul_le_mul_left 4 sub)

theorem lateCost (v : ℕ) (hv : 13 ≤ v) :
    1000*(40939+8*((78-v)*1024+8192)) < (20480-512)*31999 := by omega

theorem earlyCost :
    1000*(280700+8*(78*1024+764)) < ((27-12)*2048-764-1024)*31999 ∧
    1000*(280700+4*(78*2048+764)) < ((27-12)*2048-764-1024)*31999 ∧
    1000*(280700+8*(78*2048+764)) < ((54-12)*2048-764-1024)*31999 := by decide

theorem project23 :
    384^4 < 2^35 ∧ 10000*(542+4857+13*2048) + 87500 < (1024-23)*319999 := by decide

theorem finiteSlice {X Y : Type*} [Fintype X] [Fintype Y]
    (cost : X → Y → ℚ) (bad : Finset X) (δ u : ℚ)
    (nn : ∀ x y, 0 ≤ cost x y)
    (rows : ∀ x ∈ bad, δ ≤ ∑ y, cost x y)
    (cols : ∀ y, ∑ x, cost x y ≤ u) :
    (bad.card : ℚ)*δ ≤ (Fintype.card Y : ℚ)*u := by
  calc
    (bad.card : ℚ)*δ = ∑ _x ∈ bad, δ := by simp
    _ ≤ ∑ x ∈ bad, ∑ y, cost x y := sum_le_sum rows
    _ ≤ ∑ x, ∑ y, cost x y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sum_nonneg (fun y _ => nn x y))
    _ ≤ (Fintype.card Y : ℚ)*u := by
      rw [sum_comm]
      simpa using (sum_le_sum (s := univ) (fun y _ => cols y))

theorem freezeLowerPrefix (c d : ℕ) (he : c / 5 = d / 5) (hc : c < d) :
    c % 5 < 4 ∧ 6*c + 5 < 6*d := by omega

theorem allPointsBudget (w : ℕ) (hw : 256 ≤ w) :
    713 + 1 + 46 + 8 + (256+4*(5+9))*32 ≤ 42*w := by omega

theorem fixedPointBudget (w h : ℕ) (hw : 64 ≤ w) (hh : h ≤ 13) :
    137 + 1 + 46 + 8 ≤ (42-3*h)*w := by
  have h₁ : 3 ≤ 42-3*h := by omega
  have h₂ := Nat.mul_le_mul h₁ hw
  exact h₂

end AkitaSideLaw
