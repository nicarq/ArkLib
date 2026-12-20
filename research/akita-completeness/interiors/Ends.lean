import Mathlib

open Finset

namespace AkitaEnds

theorem shortPair {q : ℕ} {σ : ZMod q} (hs : σ ^ 2 = -1) (a b : ℤ)
    (small : a ^ 2 + b ^ 2 < q)
    (hit : (a : ZMod q) + σ * (b : ZMod q) = 0) : a = 0 ∧ b = 0 := by
  have red : ((a ^ 2 + b ^ 2 : ℤ) : ZMod q) = 0 := by
    push_cast
    calc
      _ = ((a : ZMod q) + σ * b) * ((a : ZMod q) - σ * b) := by
        rw [← sq_sub_sq, mul_pow, hs]
        ring
      _ = 0 := by rw [hit, zero_mul]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp red
  have pos : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

variable {U J : Type*} [Fintype U] [Fintype J]

theorem adaptiveMean (w x : U → ℝ) (v : U → J → ℝ)
    (pick : U → Finset J) (m k : ℕ) (cap : ℝ)
    (hw : ∀ u, 0 ≤ w u) (sumw : ∑ u, w u = 1)
    (hx : ∀ u, 0 ≤ x u) (hv : ∀ u j, 0 ≤ v u j)
    (count : ∀ u, (pick u).card = m)
    (offer : ∀ u, x u ≤ ∏ j ∈ pick u, v u j)
    (mom : ∀ s : Finset J, s.card = m →
      ∑ u, w u * (∏ j ∈ s, v u j) ^ k ≤ cap) :
    (∑ u, w u * x u) ^ k ≤ ((Fintype.card J).choose m : ℝ) * cap := by
  classical
  let sets := powersetCard m (univ : Finset J)
  have convex := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (t := univ) (w := w) (p := x) (fun i _ => hw i) sumw (fun i _ => hx i)
  simp only [smul_eq_mul] at convex
  apply convex.trans
  calc
    _ ≤ ∑ u, ∑ s ∈ sets, w u * (∏ j ∈ s, v u j) ^ k := by
      apply sum_le_sum
      intro u _
      have mem : pick u ∈ sets := mem_powersetCard.mpr ⟨subset_univ _, count u⟩
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx u) (offer u) k) (hw u)).trans
      exact single_le_sum (fun s _ =>
        mul_nonneg (hw u) (pow_nonneg (prod_nonneg fun j _ => hv u j) _)) mem
    _ ≤ ∑ _s ∈ sets, cap := by
      rw [sum_comm]
      exact sum_le_sum fun s hs => mom s (mem_powersetCard.mp hs).2
    _ = _ := by simp [sets, card_powersetCard]

theorem enough (n d r m : ℕ) (pivot : d + r ≤ n) (rank : n + m ≤ 2*d) :
    m + r ≤ d := by omega

end AkitaEnds
