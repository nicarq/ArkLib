import Mathlib

open Finset Module LinearMap

namespace AkitaEleven

theorem upperDigit (x t b : ℤ) (hs : |x| ≤ 2147483598)
    (h : x = 8^10*t + b)
    (hb : -4*((8^10-1)/7) ≤ b ∧ b ≤ 3*((8^10-1)/7)) :
    -2 ≤ t ∧ t ≤ 2 := by
  rw [abs_le] at hs
  omega

theorem layerAtTop : ∀ t : Fin 8, ∃ u : Fin 11, (8*u.val+t.val)%11 = 10 := by
  decide

theorem constantOrbit {I : Type*} (d : I → ℤ) (top : I)
    (same : ∀ i j, d i = d j) (small : |d top| ≤ 2) (i : I) :
    |d i| ≤ 2 := by rw [same i top]; exact small

theorem wordBudget :
    16 * (5^8 * 2^8 : ℕ)^256 * 2^1384 < 4294967197^256 := by
  decide +kernel

theorem shiftedLayer (s : ℕ) : (8*(s+704)) / 11 = 8*s / 11 + 512 ∧
    (8*(s+704)) % 11 = 8*s % 11 := by omega

theorem secondDifferenceNorm (z : ℤ) (hz : |z| ≤ 18973^40)
    (hd : (4294967197:ℤ)^20 ∣ z) : z=0 := by
  by_contra hn
  have h : (4294967197:ℤ)^20 ∣ |z| := by
    rcases le_total 0 z with h'|h'
    · rwa [abs_of_nonneg h']
    · rwa [abs_of_nonpos h',dvd_neg]
  have hle := Int.le_of_dvd (abs_pos.mpr hn) h
  exact (not_le_of_gt (show (18973:ℤ)^40 < 4294967197^20 by norm_num)) (hle.trans hz)

theorem differenceNorm (z : ℤ) (hz : |z| ≤ 4744^40)
    (hd : (4294967197:ℤ)^20 ∣ z) : z=0 :=
  secondDifferenceNorm z (hz.trans (by norm_num)) hd

section Projection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cyclicSum (x a : ZMod 11 → K) :
    (∑ j, ∑ i, a i * x (j+i)) = (∑ i, a i) * (∑ j, x j) := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg (a i * ·) (Equiv.sum_comp (Equiv.addRight i) x)

theorem constantKernel (a : ZMod 11 → K) (h : ∀ i, a i = a 0) :
    (∑ i, a i) = 11 * a 0 := by
  calc
    _ = ∑ _i : ZMod 11, a 0 := sum_congr rfl fun i _ => h i
    _ = _ := by simp [ZMod.card]

theorem threeProbes (x y z : V →ₗ[K] K)
    (sep : ∀ v, x v = 0 → y v = 0 → z v = 0 → v = 0) :
    finrank K V ≤ 3 := by
  have inj : Function.Injective (x.prod (y.prod z)) := by
    intro a b h
    change (x a, y a, z a) = (x b, y b, z b) at h
    simp only [Prod.mk.injEq] at h
    apply sub_eq_zero.mp
    apply sep
    · rw [map_sub, h.1, sub_self]
    · rw [map_sub, h.2.1, sub_self]
    · rw [map_sub, h.2.2, sub_self]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem threeHoles (x y z pin total : V →ₗ[K] K) (s : K) (char : (11 : K) ≠ 0)
    (sums : ∀ v, x v + y v + z v = total v * s)
    (kernel : ∀ v, x v = 0 → y v = 0 → z v = 0 →
      total v = 11 * pin v ∧ (pin v = 0 → v = 0)) :
    finrank K V ≤ 3 := by
  by_cases hs : s = 0
  · apply threeProbes x y pin
    intro v hx hy hp
    have hz := sums v
    simp only [hx, hy, zero_add, hs, mul_zero] at hz
    exact (kernel v hx hy hz).2 hp
  · apply threeProbes x y z
    intro v hx hy hz
    obtain ⟨h,kill⟩ := kernel v hx hy hz
    have hh := sums v
    rw [hx,hy,hz,zero_add,zero_add,h] at hh
    exact kill ((mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hs)).resolve_left char)

theorem forcedMatch (x y : V → K) (dim : 3 < finrank K V)
    (test : finrank K V ≤ 3 ∨ ∀ v, x v = y v)
    (vanish : ∀ v, x v = 0) : ∀ v, y v = 0 := by
  intro v
  rw [← (test.resolve_left (not_le.mpr dim)) v, vanish]

theorem probeRank {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K V]
    (f : V →ₗ[K] A) (dim : 3 < finrank K V)
    (small : finrank K (LinearMap.range f) ≤ 3)
    (dichotomy : f = 0 ∨ Function.Injective f) : f = 0 := by
  rcases dichotomy with h|h
  · exact h
  have inj : Function.Injective f.rangeRestrict := by
    intro a b hab
    exact h (congrArg Subtype.val hab)
  exact (not_le.mpr dim ((LinearMap.finrank_le_finrank_of_injective inj).trans small)).elim

theorem liftedProbe {A : Type*} [AddCommGroup A] [Module K A]
    (coeff : V →ₗ[K] (ZMod 11 → K)) (f : V →ₗ[K] A)
    (recover : ∀ v, (∀ i, coeff v i = coeff v 0) → v = 0)
    (mode : ∀ v, f v = 0 → ∀ i, coeff v i = coeff v 0) :
    Function.Injective f := by
  intro a b hab
  apply sub_eq_zero.mp
  apply recover
  apply mode
  rw [map_sub, hab, sub_self]

theorem preservePair (a b c d x : K) :
    a*x - a*x + b*x - b*x + (c*x - d*x - c*x + d*x) = 0 := by ring

theorem shorterSupport {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K V]
    (f : V →ₗ[K] A) (g : V →ₗ[K] B)
    (full : finrank K (LinearMap.range f) ≤ 3 + finrank K (LinearMap.range g))
    (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    finrank K (LinearMap.range (f.domRestrict (LinearMap.ker g))) ≤ 3 := by
  let i : LinearMap.ker f →ₗ[K] LinearMap.ker (f.domRestrict (LinearMap.ker g)) :=
    { toFun := fun x => ⟨⟨x.val, hker x.property⟩, x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective i := fun _ _ e =>
    Subtype.ext (congrArg (fun z : LinearMap.ker (f.domRestrict (LinearMap.ker g)) =>
      z.val.val) e)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  have c := (f.domRestrict (LinearMap.ker g)).finrank_range_add_finrank_ker
  omega

end Projection

theorem lateBudget (r : ℕ) (small : r ≤ 84) :
    14518000 + 1000 * (1 + 8*(512*(r+32)+8192+2047)) <
      (20480-2047-512)*31999 := by omega

theorem earlyBudget (r : ℕ) (large : 85 ≤ r) :
    14518000 + 1000 * (1 + 8*(512*(r+32)+2811)) <
      ((r-66)*1024-2811-512)*31999 := by omega

theorem priceWindow (h : ℕ) (limit : h ≤ 3) :
    4857+2048*(2+h)+9+541 < (512-23)*32 := by omega

theorem priceHalf (h : ℕ) (limit : h ≤ 2) :
    4857+2048*(2+h)+3+1282 < (512-64)*32 := by omega

end AkitaEleven
