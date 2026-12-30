import EntropyLaw
import Mathlib.Combinatorics.SetFamily.LYM
open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock.Overflow

private theorem nine_tap_atom (a : Fin 9 → ℕ) (ha : ∀ i, a i ∈ Icc 1 16)
    (F : Finset (Finset (Fin 9))) (r : ℕ)
    (hF : ∀ S ∈ F, (∑ i ∈ S, a i) % 128 = r) : F.card ≤ 126 := by
  have hμ : ∀ S : Finset (Fin 9), ∑ i ∈ S, a i ≤ S.card * 16 := by
    intro S
    simpa using sum_le_sum (s := S) (fun i _ ↦ (mem_Icc.mp (ha i)).2)
  have hν : ∀ S : Finset (Fin 9), ∑ i ∈ S, a i ≤ ∑ i, a i := by
    intro S
    exact sum_le_sum_of_subset (subset_univ S)
  by_cases h : ∃ S ∈ F, 2 ≤ S.card ∧ S.card ≤ 7
  · obtain ⟨S,hS,h₂,h₇⟩ := h
    have hd := hμ (univ \ S)
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin] at hd
    have hs := sum_sdiff (f := a) (subset_univ S)
    have he : ∀ U ∈ F, ∑ i ∈ U, a i = ∑ i ∈ S, a i := by
      intro U hU
      have hu := hν U
      have h₁ := hF S hS
      have h₃ := hF U hU
      have h₄ := hμ S
      omega
    have hac : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 9))) := by
      intro U hU V hV hne hsub
      have hss : U ⊂ V := ⟨hsub, fun h' ↦ hne (Subset.antisymm hsub h')⟩
      have hz : 0 < ∑ i ∈ V \ U, a i :=
        sum_pos (fun i _ ↦ (mem_Icc.mp (ha i)).1) (Finset.sdiff_nonempty.mpr hss.2)
      have hl := sum_sdiff (f := a) hsub
      have hu := he U hU
      have hv := he V hV
      omega
    have h₅ := hac.sperner
    rw [Fintype.card_fin] at h₅
    exact h₅.trans (by decide)
  · push Not at h
    let A (n : ℕ) := powersetCard n (univ : Finset (Fin 9))
    have sub : F ⊆ A 0 ∪ A 1 ∪ A 8 ∪ A 9 := by
      intro S hS
      have hs := h S hS
      have hl := S.card_le_univ
      rw [Fintype.card_fin] at hl
      simp only [A, mem_union, mem_powersetCard, subset_univ, true_and]
      omega
    have hu := card_le_card sub
    have hv := card_union_le (A 0) (A 1)
    have hw := card_union_le (A 0 ∪ A 1) (A 8)
    have hx := card_union_le (A 0 ∪ A 1 ∪ A 8) (A 9)
    have hc (n : ℕ) : (A n).card = Nat.choose 9 n := by simp [A]
    have h₀ : (A 0).card + (A 1).card + (A 8).card + (A 9).card ≤ 126 := by
      simp only [hc]
      decide
    omega

#print axioms nine_tap_atom

private theorem sparse_zero_high (y : ℤ) (hy : |y| ≤ 128) (h : y % 256 = 0) :
    (y + 136) / 256 = 0 := by
  rw [abs_le] at hy
  omega

private theorem projected_charge (p : ℚ) (hp : 512 * 487 / (2:ℚ)^155 ≤ p) :
    4056 / (2:ℚ)^150 < p := by
  linarith

#print axioms sparse_zero_high
#print axioms projected_charge

end AkitaOriginal.Stock.Overflow
