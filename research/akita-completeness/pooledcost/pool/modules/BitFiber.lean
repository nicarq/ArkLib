import Pool.HighFiber
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace PooledCost.BitFiber

open Module LinearMap Submodule Finset

variable {F E V : Type} [Field F] [Field E] [Module F E]
  [IsScalarTower F E E] [FiniteDimensional F E] [AddCommGroup V] [Module F V]

theorem ambiguity (C D : Submodule F E) (W : Submodule F (V × E))
    (L : E → Submodule F E) (previous : E → V)
    (inside : ∀ z, L z ≤ C)
    (possible : ∀ z a, a ∈ L z → (previous a, a * z) ∈ W)
    (expense : ∀ v, ((0 : V), v) ∈ W → v ∈ D)
    (x y : E) (different : x ≠ y) :
    finrank F (L x) + finrank F (L y) ≤ finrank F C + finrank F D := by
  let S := L x ⊓ L y
  let f := (LinearMap.mulRight F (x-y)).comp S.subtype
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr different) eq)
  have into : f.range ≤ D := by
    rintro v ⟨a, rfl⟩
    apply expense
    have h := W.sub_mem (possible x a a.property.1) (possible y a a.property.2)
    simpa [Prod.mk_sub_mk, f, mul_sub] using h
  have h1 := finrank_mono into
  rw [finrank_range_of_inj inj] at h1
  have h2 := finrank_mono (sup_le (inside x) (inside y))
  have h3 := finrank_sup_add_finrank_inf_eq (L x) (L y)
  change finrank F ↥(L x ⊓ L y) ≤ _ at h1
  omega

theorem trace (n l : ℕ) (k e m : ℕ → ℕ)
    (initial : k 0 ≤ e 0)
    (lower : ∀ i ≤ n, l ≤ k i)
    (nested : ∀ i < n, k (i+1) ≤ k i)
    (mark : ∀ i < n, m i = 0 ∨ (m i = 1 ∧ 2*k (i+1) ≤ k i + e (i+1))) :
    l * (∑ i ∈ range n, m i) + k n ≤ ∑ i ∈ range (n+1), e i := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have b := ih (fun i h => lower i (by omega))
      (fun i h => nested i (by omega)) (fun i h => mark i (by omega))
    have r := lower (n+1) le_rfl
    have t := nested n (by omega)
    rw [sum_range_succ m, sum_range_succ e (n+1), Nat.mul_add]
    rcases mark n (by omega) with a | ⟨a, d⟩
    · rw [a, Nat.mul_zero]
      omega
    · rw [a, Nat.mul_one]
      omega

theorem sparse (l t j r : ℕ) (reserve : t < 4*l)
    (lower : l ≤ r) (paid : l*j+r ≤ t) : 1+j ≤ 3 := by
  by_contra! h
  have := Nat.mul_le_mul_left l (show 3 ≤ j by omega)
  omega

theorem encode {S I A : Type} [Fintype S] [Fintype I] [Fintype A] [Nonempty A]
    (m : S → Finset I) (a : S → I → A) (b : ℕ)
    (cost : ∀ s, (m s).card ≤ b)
    (unique : ∀ s t, m s = m t → (∀ i ∈ m s, a s i = a t i) → s = t) :
    Fintype.card S ≤ 2^Fintype.card I * Fintype.card A ^ b := by
  classical
  have one (p : Finset I) : Fintype.card {s : S // m s = p} ≤ Fintype.card A ^ b := by
    let g : {s : S // m s = p} → (p → A) := fun s i => a s i
    have inj : Function.Injective g := by
      intro s t h
      refine Subtype.ext (unique s t (s.property.trans t.property.symm) ?_)
      intro i hi
      rw [s.property] at hi
      exact congrFun h ⟨i, hi⟩
    by_cases h : ∃ s, m s = p
    · obtain ⟨s, rfl⟩ := h
      have card := Fintype.card_le_of_injective g inj
      rw [Fintype.card_fun, Fintype.card_coe] at card
      exact card.trans (Nat.pow_le_pow_right Fintype.card_pos (cost s))
    · have empty : IsEmpty {s : S // m s = p} := ⟨fun s => h ⟨s, s.property⟩⟩
      rw [Fintype.card_eq_zero_iff.mpr empty]
      omega
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv m), Fintype.card_sigma]
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun p _ => one p)
  simpa using h

theorem correction {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (f : X →ₗ[F] Y) (W S : Submodule F X)
    (inside : S ≤ ker f) :
    finrank F S + finrank F W + finrank F f.range ≤
      finrank F ↥(S ⊓ W) + finrank F X + finrank F (W.map f) := by
  have dim := WidthRank.restricted W f
  have total := finrank_range_add_finrank_ker f
  have bound := finrank_mono (show S ⊔ (W ⊓ ker f) ≤ ker f from sup_le inside inf_le_right)
  have eq := finrank_sup_add_finrank_inf_eq S (W ⊓ ker f)
  rw [inf_comm W, ← inf_assoc, inf_eq_left.mpr inside] at eq
  rw [inf_comm W] at dim bound
  omega

theorem band (R r : ℕ) (span : R ≤ 8*r) (active : 2 ≤ r) :
    32*256 + 3072*R + 8192 ≤ 32768*r := by omega

theorem recovery (h y l t r : ℕ)
    (expense : t + h ≤ 7670 + y)
    (bound : 4*l ≤ t)
    (rank : y + 2048 ≤ r + l) :
    2048 + 8*h + 2128 ≤ 32*r ∧ 4096 + 4*h + 80 ≤ 32*r := by omega

end PooledCost.BitFiber
