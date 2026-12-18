import Mathlib

open Finset

namespace AkitaEarlySpan

theorem panel (b x j : ℕ) (hx : x < 3) (hj : j < 256) :
    (256 * (3*b+x)+j) / 6 = 128*b + (256*x+j)/6 ∧
    (256 * (3*b+x)+j) % 6 = (256*x+j)%6 ∧ (256*x+j)/6 < 128 := by omega

theorem diagonal (s x : ℕ) (hs : s = 18 ∨ s = 132) (hx : x < 42) :
    256*x+s+2*x = 6*(43*x+s/6) ∧ s+2*x+5 < 256 := by omega

theorem earlier (s r x y : ℕ) (hs : s = 18 ∨ s = 132) (hx : x ≤ r) (hy : y ≤ r)
    (off : x ≠ r ∨ y ≠ r) : (256*x+s+2*y)/6 < 43*r+s/6 := by omega

theorem separate (i j : ℕ) (lt : i < j) (near : j ≤ i+2) : i%3 ≠ j%3 := by omega

theorem blockLabels (i u v : ℕ) : 3*u+i%3 ≠ 3*v+(i+4)%3 := by omega

theorem rotatedPair {R : Type*} [CommRing R] (a b t x x' y y' : R)
    (unit : IsUnit (b-t*a)) (pair : x+t*y = x'+t*y') (low : a*x+b*y = a*x'+b*y') :
    (x,y) = (x',y') := by
  have h : y = y' := by
    apply unit.mul_right_inj.mp
    linear_combination low - a * pair
  rw [h] at pair
  exact Prod.ext (add_right_cancel pair) h

theorem liftUnit {R : Type*} [CommRing R] (a b t : R) (eight : (8:R) = 0)
    (modTwo : a*b = 1+2*t) : IsUnit a := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨b*(1-2*t+4*t^2), ?_⟩
  rw [← mul_assoc, modTwo]
  linear_combination t^3 * eight

theorem shortMask (x y : ℤ) (xlo : -2 ≤ x) (xhi : x ≤ 2) (ylo : -2 ≤ y)
    (yhi : y ≤ 2) (same : x%8 = y%8) : x = y := by omega

theorem rootKernel {K : Type*} [Field K] {n : ℕ} (z : K) (v : Fin n → K)
    (nz : z ≠ 0) (shift : z+(n:K) ≠ 0)
    (eqs : ∀ i, z*v i + ∑ j, v j = 0) : v = 0 := by
  have all := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => eqs i)
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_zero, ← add_mul] at all
  have total := (mul_eq_zero.mp all).resolve_left shift
  funext i
  have h := eqs i
  rw [total, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nz

theorem scaledColumns {K : Type*} [Field K] {n : ℕ} (z : K) (u : Fin n → K)
    (unit : ∀ i, u i ≠ 0) (nz : z ≠ 0) (shift : z+(n:K) ≠ 0) :
    Function.Injective (fun v : Fin n → K => fun i => u i * (z*v i + ∑ j, v j)) := by
  intro v w eq
  apply sub_eq_zero.mp
  apply rootKernel z (v-w) nz shift
  intro i
  have h := mul_left_cancel₀ (unit i) (congrFun eq i)
  simp only [Pi.sub_apply, sum_sub_distrib]
  linear_combination h

theorem dependentEntry {K : Type*} [Field K] {n : ℕ}
    (z v : K) (u a b : Fin n → K) (unit : ∀ j, u j ≠ 0) (total : ∑ j, a j = 1) :
    (∑ j, v * a j / u j * (u j * (1 + z * b j))) =
      v * (1 + z * ∑ j, a j * b j) := by
  calc
    _ = ∑ j, (v*a j + v*z*(a j*b j)) := by
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, div_mul_cancel₀ _ (unit j)]
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, total]; ring

theorem topRange (word low d : ℤ) (lo : -(2^31) ≤ word) (hi : word < 2^31)
    (lowLo : -(2^30) < low) (lowHi : low < 2^30) (digit : word = low + 2^30*d) :
    -2 ≤ d ∧ d ≤ 2 := by omega

theorem topMultiplicity (low d : ℤ) (lo : -(2^30) < low) (hi : low < 2^30) :
    (-(2^31) ≤ low+2^30*d ∧ low+2^30*d < 2^31) ↔
      (if low < 0 then -1 ≤ d ∧ d ≤ 2 else -2 ≤ d ∧ d ≤ 1) := by
  split <;> omega

theorem topPivots {α : Type*} [DecidableEq α] (s t : Finset α) (pivots : s.card = 83)
    (plain : (s \ t).card ≤ 56) : 27 ≤ (s ∩ t).card := by
  have h := card_sdiff_add_card_inter s t
  omega

theorem saving : (5:ℕ)^27 * 2^18 < 8^27 := by norm_num

theorem newMargin (w : ℕ) (size : w ≤ 83) :
    42*32768 + 14 + 7000 < 512*(4677 - 24*w + 18) := by omega

theorem pairLoss : (240:ℕ) * 9^64 * 2^45 < 2^256 := by norm_num

open Module LinearMap

theorem residualRank {K P J V : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup J] [Module K J]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : P →ₗ[K] V) (g : J →ₗ[K] V) :
    ∃ c : P →ₗ[K] J, finrank K (range (f - g.comp c)) + finrank K (range g) =
      finrank K (range f ⊔ range g : Submodule K V) := by
  obtain ⟨W, hw⟩ := Submodule.exists_isCompl (range g)
  obtain ⟨r, hr⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let c := r.comp (((range g).projectionOnto W hw).comp f)
  refine ⟨c, ?_⟩
  have fix (x : P) (hx : f x ∈ range g) : g (c x) = f x := by
    have h : g.rangeRestrict (r ((range g).projectionOnto W hw (f x))) =
        (range g).projectionOnto W hw (f x) := LinearMap.congr_fun hr _
    exact congrArg Subtype.val (h.trans (Submodule.projectionOnto_apply_of_mem_left hw hx))
  have disj : range (f - g.comp c) ⊓ range g = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change f x - g (c x) ∈ range g at hx
    have mem := (range g).add_mem hx (mem_range_self g (c x))
    rw [sub_add_cancel] at mem
    change f x - g (c x) = 0
    rw [fix x mem, sub_self]
  have joined : range (f - g.comp c) ⊔ range g = range f ⊔ range g := by
    apply le_antisymm <;> refine sup_le ?_ le_sup_right
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,mem_range_self f x,_,mem_range_self g (-(c x)),
        by simp [sub_eq_add_neg]⟩
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,mem_range_self (f - g.comp c) x,_,
        mem_range_self g (c x),sub_add_cancel (f x) (g (c x))⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, joined, disj, finrank_bot, add_zero]

theorem windowsPay (cost dirs : ℕ)
    (room : (cost = 5368 ∧ dirs ≤ 18) ∨ (cost = 7415 ∧ dirs ≤ 16)) :
    cost + 1024*dirs ≤ 23800 := by omega

set_option exponentiation.threshold 24000 in
theorem narrowWindow :
    (384:ℕ) * 1009 * 2^31 * 2^23800 < 1000 * 4294967197^745 := by norm_num

end AkitaEarlySpan
