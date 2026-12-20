module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

@[expose] public section

open Polynomial

namespace AkitaShift

variable {K : Type*} [Field K] [Fintype K]

theorem cyclotomicElevenFactorDegree (hK : Fintype.card K % 11 = 3)
    {f : K[X]} (hf : Irreducible f) (hdiv : f ∣ cyclotomic 11 K) :
    f.natDegree = 5 := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have hcop : p.Coprime 11 := by
    rw [← Nat.coprime_pow_left_iff n.pos, ← hcard, Nat.coprime_comm,
      (show Nat.Prime 11 by decide).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, hK]
    decide
  have hres : (Fintype.card K : ZMod 11) = ((3 : ℕ) : ZMod 11) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hK
  rw [natDegree_of_dvd_cyclotomic_of_irreducible hcard hcop hdiv hf, ← orderOf_units,
    ZMod.coe_unitOfCoprime, ← hcard, hres]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem coprimeCyclotomicElevenOfDegreeLeFour (hK : Fintype.card K % 11 = 3)
    {P : K[X]} (hne : P ≠ 0) (hdeg : P.natDegree ≤ 4) :
    IsCoprime P (cyclotomic 11 K) := by
  classical
  refine IsRelPrime.isCoprime (WfDvdMonoid.isRelPrime_of_no_irreducible_factors
    (fun h => hne h.1) ?_)
  intro f hf hP hdiv
  have hle := (natDegree_le_of_dvd hP hne).trans hdeg
  rw [cyclotomicElevenFactorDegree hK hf hdiv] at hle
  exact (by decide : ¬5 ≤ 4) hle

variable {V : Type*} [AddCommGroup V] [Module K V] {T : Module.End K V} {z : V}

theorem fixedOfAnnihilatorDegreeLeFour (hK : Fintype.card K % 11 = 3)
    (hperiod : (T ^ 11) z = z) {P : K[X]} (hne : P ≠ 0) (hdeg : P.natDegree ≤ 4)
    (hvanish : aeval T P z = 0) : T z = z := by
  obtain ⟨a, b, hab⟩ := coprimeCyclotomicElevenOfDegreeLeFour hK hne hdeg
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hid : a * (X - 1) * P + b * (X ^ 11 - 1) = X - 1 := by
    rw [← cyclotomic_prime_mul_X_sub_one K 11, ← mul_assoc b,
      mul_right_comm a, ← add_mul, hab, one_mul]
  have heval := congrArg (fun R : K[X] => aeval T R z) hid
  simpa [mul_apply_eq_comp, hvanish, hperiod, sub_eq_zero] using heval.symm

theorem firstFiveTranslatesIndependent (hK : Fintype.card K % 11 = 3)
    (hperiod : T ^ 11 = 1) (hmoves : T z ≠ z) :
    LinearIndependent K (fun i : Fin 5 => (T ^ i.val) z) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let P := ∑ j : Fin 5, monomial j.val (a j)
  have hdeg : P.natDegree ≤ 4 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_monomial_le _).trans (by omega)
  have hvanish : aeval T P z = 0 := by
    simpa [P, aeval_monomial, LinearMap.sum_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply] using ha
  have hzero : P = 0 := by
    by_contra hne
    exact hmoves (fixedOfAnnihilatorDegreeLeFour hK (by rw [hperiod]; rfl) hne hdeg hvanish)
  have hcoeff := congrArg (fun R : K[X] => R.coeff i.val) hzero
  simp only [P, finsetSum_coeff, coeff_monomial_apply, Fin.val_inj] at hcoeff
  simpa using hcoeff

theorem largeFieldCardinalityResidue :
    ((2 ^ 32 - 99 : ℕ) ^ 1024) % 11 = 3 := by
  have split (q n a b : ℕ) (h : n = a * b) :
      q ^ n % 11 = ((q % 11) ^ a % 11) ^ b % 11 := by
    rw [Nat.pow_mod, h, pow_mul, Nat.pow_mod]
  exact (split (2 ^ 32 - 99) 1024 32 32 rfl).trans (by decide)

variable {L : ℕ}

theorem independentColumnShifts (hK : Fintype.card K = (2 ^ 32 - 99) ^ 1024)
    (hL : L = 88 ∨ L = 176) {z : ZMod L → K}
    (hmoves : ∃ c, z (c + 256) ≠ z c) :
    LinearIndependent K (fun i : Fin 5 => fun c : ZMod L => z (c + 256 * i.val)) := by
  let T := LinearMap.funLeft K K (fun c : ZMod L => c + 256)
  have hpow (n : ℕ) (f : ZMod L → K) (c : ZMod L) :
      (T ^ n) f c = f (c + 256 * n) := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp]
      simp only [T] at ih ⊢
      rw [ih, LinearMap.funLeft_apply, Nat.cast_succ, mul_add, mul_one, add_assoc]
  have hperiod : T ^ 11 = 1 := by
    ext f c
    have hmod : 256 * (↑(11 : ℕ) : ZMod L) = 0 := by
      rcases hL with rfl | rfl <;> decide
    rw [hpow, hmod, add_zero]
    rfl
  have hT : T z ≠ z := by
    obtain ⟨c, hc⟩ := hmoves
    exact fun h => hc (congrFun h c)
  have hres : Fintype.card K % 11 = 3 := by rw [hK, largeFieldCardinalityResidue]
  have h := firstFiveTranslatesIndependent hres hperiod hT
  convert h using 1
  funext i c
  exact (hpow i.val z c).symm

theorem openingCoefficientsZero (hK : Fintype.card K = (2 ^ 32 - 99) ^ 1024)
    (hL : L = 88 ∨ L = 176) {y : ZMod L → K}
    (hmoves : ∃ c, y (c + 256 + 11) - y (c + 256) ≠ y (c + 11) - y c)
    {a : Fin 5 → K}
    (hrel : ∀ c : ZMod L, ∑ i, a i * y (c + 11 + 256 * i.val) =
      ∑ i, a i * y (c + 256 * i.val)) :
    ∀ i, a i = 0 := by
  let z := fun c => y (c + 11) - y c
  have h := independentColumnShifts hK hL (z := z) hmoves
  apply Fintype.linearIndependent_iff.mp h a
  funext c
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul, z, mul_sub, Finset.sum_sub_distrib,
    add_right_comm c _ 11, hrel c, sub_self]

theorem openingCoefficientsZeroOfRelationOffOneColumn (hK : Fintype.card K = (2 ^ 32 - 99) ^ 1024)
    (hL : L = 88 ∨ L = 176) {y : ZMod L → K}
    (hmoves : ∃ c, y (c + 256 + 11) - y (c + 256) ≠ y (c + 11) - y c)
    {a : Fin 5 → K} (b : ZMod L)
    (hrel : ∀ c : ZMod L, c ≠ b → ∑ i, a i * y (c + 11 + 256 * i.val) =
      ∑ i, a i * y (c + 256 * i.val)) :
    ∀ i, a i = 0 := by
  have : NeZero L := ⟨by rcases hL with rfl | rfl <;> decide⟩
  apply openingCoefficientsZero hK hL hmoves
  intro c
  by_cases hc : c = b
  · subst c
    let x := fun d : ZMod L => ∑ i, a i * y (d + 256 * i.val)
    have hsum : ∑ d, (x (d + 11) - x d) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight 11) x
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
      (fun d _ hd => sub_eq_zero.mpr (hrel d hd))] at hsum
    exact sub_eq_zero.mp hsum
  · exact hrel c hc

theorem unsignedOpeningCoefficientsZero (hK : Fintype.card K = (2 ^ 32 - 99) ^ 1024)
    (hL : L = 88 ∨ L = 176) {y : ZMod L → K}
    (hmoves : ∃ c, y (c + 256 + 11) - y (c + 256) ≠ y (c + 11) - y c)
    {a : Fin 5 → K}
    (hrel : ∀ c : ℕ, c + 11 < 187 → c ≠ 117 → ∑ i, a i * y (c + 11 + 256 * i.val) =
      ∑ i, a i * y (c + 256 * i.val)) :
    ∀ i, a i = 0 := by
  have : NeZero L := ⟨by rcases hL with rfl | rfl <;> decide⟩
  apply openingCoefficientsZeroOfRelationOffOneColumn hK hL hmoves 117
  intro c hc
  have hsmall : c.val + 11 < 187 := by have := c.val_lt; omega
  have hne : c.val ≠ 117 := by
    intro h
    apply hc
    rw [← ZMod.natCast_zmod_val c, h, Nat.cast_ofNat]
  simpa using hrel c.val hsmall hne

theorem signedDifferenceRepresentative (s : ℕ) (r : ZMod 88) :
    ∃ c : ℕ, (c : ZMod 88) = r ∧ c + 11 < 235 ∧ c ≠ 117 ∧
      ∀ k : Fin 4, c ≠ (16768 + 11 * (s + 64 * k.val)) % 256 ∧
        c + 11 ≠ (16768 + 11 * (s + 64 * k.val)) % 256 := by
  have hr := r.val_lt
  have rep : ∃ c : ℕ, (c : ZMod 88) = r ∧ c + 11 < 235 ∧ c ≠ 117 ∧
      c % 64 ≠ (16768 + 11 * s) % 64 ∧ (c + 11) % 64 ≠ (16768 + 11 * s) % 64 := by
    by_cases h : r.val % 64 ≠ (16768 + 11 * s) % 64 ∧
        (r.val + 11) % 64 ≠ (16768 + 11 * s) % 64
    · exact ⟨r.val, ZMod.natCast_zmod_val r, by omega, by omega, h⟩
    by_cases hb : r.val + 88 = 117
    · refine ⟨r.val + 176, ?_, by omega, by omega, by omega, by omega⟩
      simp [show (176 : ZMod 88) = 0 by decide]
    · refine ⟨r.val + 88, ?_, by omega, hb, by omega, by omega⟩
      simp [show (88 : ZMod 88) = 0 by decide]
  obtain ⟨c, hc, hsmall, hb, hfirst, hlast⟩ := rep
  refine ⟨c, hc, hsmall, hb, fun k => ?_⟩
  omega

theorem signedOpeningCoefficientsZero (hK : Fintype.card K = (2 ^ 32 - 99) ^ 1024)
    (s : ℕ) {y : ZMod 88 → K}
    (hmoves : ∃ c, y (c + 256 + 11) - y (c + 256) ≠ y (c + 11) - y c)
    {a : Fin 5 → K}
    (hrel : ∀ c : ℕ, c + 11 < 235 → c ≠ 117 →
      (∀ k : Fin 4, c ≠ (16768 + 11 * (s + 64 * k.val)) % 256 ∧
        c + 11 ≠ (16768 + 11 * (s + 64 * k.val)) % 256) →
      ∑ i, a i * y (c + 11 + 256 * i.val) = ∑ i, a i * y (c + 256 * i.val)) :
    ∀ i, a i = 0 := by
  apply openingCoefficientsZero hK (.inl rfl) hmoves
  intro r
  obtain ⟨c, rfl, hsmall, hb, hvalid⟩ := signedDifferenceRepresentative s r
  exact hrel c hsmall hb hvalid

end AkitaShift
