import RowSpace
import Mathlib.Tactic

open Finset Module

namespace FoldWindow

theorem affineGrid {F A : Type*} [Field F] (f : A → Fin 128 → F)
    (s : Finset A) (L : Submodule F (Fin 128 → F)) (v : Fin 128 → F)
    (dim : finrank F L ≤ 124) (inj : Set.InjOn f (s : Set A))
    (mem : ∀ a ∈ s, f a - v ∈ L)
    (alphabet : ∀ i, ∃ b : Finset F, b.card ≤ 16 ∧ ∀ x ∈ s, f x i ∈ b) :
    s.card ≤ 16^124 := by
  apply Retained.gridCount f 16 124 (by decide) s L dim inj _ alphabet
  intro x hx y hy
  simpa using L.sub_mem (mem x hx) (mem y hy)

theorem fixedBasis {A : Type*} [Fintype A] (good : Finset A) (α : ℝ)
    (prob : (good.card : ℝ) ≤ α * Fintype.card A) :
    ((Fintype.card (Fin 32 → ↥good)) : ℝ) ≤
      α^32 * (Fintype.card (Fin 32 → A) : ℝ) := by
  classical
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) prob 32

theorem affineUnion {A : Type*} [DecidableEq A] (bad : Finset A)
    (events : Finset (Fin 64) → Finset A)
    (cover : bad ⊆ ((univ : Finset (Fin 64)).powersetCard 32).biUnion events)
    (p : ℕ) (each : ∀ I, I.card = 32 → (events I).card ≤ p) :
    bad.card ≤ Nat.choose 64 32 * p := by
  let u := (univ : Finset (Fin 64)).powersetCard 32
  calc
    bad.card ≤ (u.biUnion events).card := card_le_card cover
    _ ≤ ∑ I ∈ u, (events I).card := card_biUnion_le
    _ ≤ ∑ _I ∈ u, p := sum_le_sum fun I h => each I (mem_powersetCard.mp h).2
    _ = _ := by simp [u]

theorem restrictedMasks {A : Type*} (s t w : Finset A)
    (sub : s ⊆ t) (sub' : s ⊆ w) (a b : A → ℝ)
    (c : ℝ) (first : ∑ i ∈ t, (a i)^2 ≤ c)
    (second : ∑ i ∈ w, (b i)^2 ≤ c) :
    ∑ i ∈ s, a i * b i ≤ c := by
  have h1 : ∑ i ∈ s, (a i)^2 ≤ c :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _) first
  have h2 : ∑ i ∈ s, (b i)^2 ≤ c :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub' fun _ _ _ => sq_nonneg _) second
  have h := sum_nonneg (s := s) fun i _ => sq_nonneg (a i - b i)
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at h
  linarith

theorem pruneRows {ι : Type*} [DecidableEq ι] (R : Finset ι → ℕ) (k : ℕ) (s : Finset ι) :
    ∃ t ⊆ s, (k+1) * (s.card - t.card) + R t ≤ R s ∧
      ∀ i ∈ t, R t ≤ R (t.erase i) + k := by
  by_cases done : ∀ i ∈ s, R s ≤ R (s.erase i) + k
  · exact ⟨s,Subset.rfl,by simp,done⟩
  push Not at done
  obtain ⟨i,hi,drop⟩ := done
  obtain ⟨t,ht,cost,stop⟩ := pruneRows R k (s.erase i)
  refine ⟨t,ht.trans (erase_subset _ _), ?_, stop⟩
  have lt : t.card < s.card := lt_of_le_of_lt (card_le_card ht) (card_erase_lt_of_mem hi)
  rw [card_erase_of_mem hi] at cost
  rw [show s.card - t.card = s.card - 1 - t.card + 1 by omega, mul_add, mul_one]
  omega
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

end FoldWindow
