import Mathlib.Tactic

open Finset
namespace AkitaMixed

variable {R : Type*} [CommRing R] [IsDomain R] {p : R}

theorem primeSplit (hp : Prime p) (m n : ℕ) (x y : R)
    (h : p^(m+n) ∣ x*y) : p^m ∣ x ∨ p^n ∣ y := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    by_cases hx : p ∣ x
    · obtain ⟨z,rfl⟩ := hx
      rw [Nat.succ_add, pow_succ', mul_assoc] at h
      rcases ih z ((mul_dvd_mul_iff_left hp.ne_zero).mp h) with hz|hy
      · left
        rw [pow_succ']
        exact mul_dvd_mul_left p hz
      · exact Or.inr hy
    · right
      exact (pow_dvd_pow p (by omega : n ≤ m.succ+n)).trans
        (hp.pow_dvd_of_dvd_mul_left _ hx h)

theorem primitiveProduct (hp : Prime p) (n k : ℕ) (assoc : Associated (p^n) (2:R))
    (x y : R) (hx : ¬(2:R) ∣ x) (h : (2:R)^(k+1) ∣ x*y) : (2:R)^k ∣ y := by
  have hpowers : p^(n+n*k) ∣ x*y := by
    apply dvd_trans _ h
    rw [pow_add, pow_mul, pow_succ']
    exact mul_dvd_mul assoc.dvd (pow_dvd_pow_of_dvd assoc.dvd k)
  rcases primeSplit hp n (n*k) x y hpowers with h1|h2
  · exact (hx (assoc.dvd_iff_dvd_left.mp h1)).elim
  · rw [pow_mul] at h2
    exact (pow_dvd_pow_of_dvd assoc.symm.dvd k).trans h2

theorem distinctBits {α β : Type*} (hp : Prime p) (n k : ℕ)
    (assoc : Associated (p^n) (2:R)) (x : R) (hx : ¬(2:R) ∣ x)
    (mask : α → R) (sep : ∀ a b, (2:R)^k ∣ mask a - mask b → a = b)
    (readout : α → β)
    (decode : ∀ a b, readout a = readout b → (2:R)^(k+1) ∣ x*(mask a - mask b)) :
    Function.Injective readout := by
  intro a b h
  exact sep a b (primitiveProduct hp n k assoc x _ hx (decode a b h))

theorem targetCount {α β : Type*} [Fintype α] [DecidableEq β] (readout : α → β)
    (hi : Function.Injective readout) (targets : Finset β) :
    (univ.filter fun a => readout a ∈ targets).card ≤ targets.card := by
  refine card_le_card_of_injOn readout ?_ hi.injOn
  intro a ha
  exact (mem_filter.mp ha).2

theorem sharpSplit (hp : Prime p) (m n : ℕ) (x y : R)
    (h : p^(m+n) ∣ x*y) : p^(m+1) ∣ x ∨ p^n ∣ y := by
  rcases primeSplit hp m n x y h with hx|hy
  · obtain ⟨z,rfl⟩ := hx
    by_cases hz : p ∣ z
    · left
      rw [pow_succ]
      exact mul_dvd_mul_left _ hz
    · rw [pow_add, mul_assoc] at h
      exact Or.inr (hp.pow_dvd_of_dvd_mul_left n hz
        ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h))
  · exact Or.inr hy

theorem laneCollision (hp : Prime p) (assoc : Associated (p^128) (2:R))
    (u d : R) (hu : ¬p^8 ∣ u) (h : (2:R) ∣ u*d) : p^121 ∣ d := by
  rcases sharpSplit hp 7 121 u d (assoc.dvd_iff_dvd_left.mpr h) with h1|h2
  · exact (hu h1).elim
  · exact h2

end AkitaMixed
