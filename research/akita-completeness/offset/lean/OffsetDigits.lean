import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Offset balanced digit decomposition for the honest prover's completeness argument.
A public uniform offset `u ∈ [-b/2, b/2)` added before the balanced base-`b` decomposition makes
the low digit uniform (D1) and the top digit a randomized rounding of `x / b` (D2). Two-table
offsets `T₁ i + T₂ j` are pairwise independent and uniform mod `b` (D3), so the low-digit
energies at two distinct cells are uncorrelated (D4). -/

open Finset

namespace OffsetDigit

/-- Half of the base, `h = b / 2`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit `((x + h) mod b) - h`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Top digit, so that `x = lowDigit b x + b * top b x`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

/-- The `b` balanced offsets `[-h, h)`. -/
def offsets (b : ℕ) : Finset ℤ := Ico (-half b) (half b)

variable {b : ℕ}

theorem two_mul_half (hb : Even b) : 2 * half b = b := by
  obtain ⟨k, rfl⟩ := hb
  unfold half
  omega

theorem card_offsets (hb : Even b) : #(offsets b) = b := by
  have h2 := two_mul_half hb
  rw [offsets, Int.card_Ico]
  omega

theorem lowDigit_modEq (x : ℤ) : lowDigit b x ≡ x [ZMOD b] := by
  have h := (Int.mod_modEq (x + half b) b).sub_right (half b)
  simpa [lowDigit] using h

theorem lowDigit_congr {x y : ℤ} (h : x ≡ y [ZMOD b]) : lowDigit b x = lowDigit b y := by
  unfold lowDigit
  rw [show (x + half b) % b = (y + half b) % b from h.add_right _]

theorem lowDigit_mem (hb : Even b) (hb0 : 0 < b) (x : ℤ) : lowDigit b x ∈ offsets b := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have h1 := Int.emod_nonneg (x + half b) hb'.ne'
  have h3 := Int.emod_lt_of_pos (x + half b) hb'
  simp only [offsets, lowDigit, mem_Ico]
  constructor <;> linarith

theorem lowDigit_of_mem (hb : Even b) {d : ℤ} (hd : d ∈ offsets b) : lowDigit b d = d := by
  have h2 := two_mul_half hb
  simp only [offsets, mem_Ico] at hd
  unfold lowDigit
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

/-- D1: the shifted low digit `u ↦ lowDigit b (x + u)` permutes the offsets. -/
theorem lowDigit_bijOn (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    Set.BijOn (fun u ↦ lowDigit b (x + u)) (offsets b) (offsets b) := by
  refine Set.InvOn.bijOn (f' := fun d ↦ lowDigit b (d - x)) ⟨?_, ?_⟩
    (fun _ _ ↦ lowDigit_mem hb hb0 _) (fun _ _ ↦ lowDigit_mem hb hb0 _)
  · intro u hu
    have h := (lowDigit_modEq (b := b) (x + u)).sub_right x
    rw [add_sub_cancel_left] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hu]
  · intro d hd
    have h := (lowDigit_modEq (b := b) (d - x)).add_left x
    rw [add_sub_cancel] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hd]

theorem sum_lowDigit {M : Type*} [AddCommMonoid M] (hb : Even b) (hb0 : 0 < b) (x : ℤ)
    (f : ℤ → M) : ∑ u ∈ offsets b, f (lowDigit b (x + u)) = ∑ d ∈ offsets b, f d :=
  let h := lowDigit_bijOn hb hb0 x
  sum_nbij _ (fun _ hu ↦ h.mapsTo hu) h.injOn h.surjOn (fun _ _ ↦ rfl)

theorem six_mul_sum_range_sq (n : ℕ) (c : ℤ) :
    6 * ∑ k ∈ range n, ((k : ℤ) - c) ^ 2
      = (n - 1) * n * (2 * n - 1) - 6 * c * n * (n - 1) + 6 * n * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem twelve_mul_sum_sq (hb : Even b) : 12 * ∑ d ∈ offsets b, d ^ 2 = b * (b ^ 2 + 2) := by
  have h2 := two_mul_half hb
  have hn : (half b - -half b).toNat = b := by omega
  have hsum : ∑ d ∈ offsets b, d ^ 2 = ∑ k ∈ range b, ((k : ℤ) - half b) ^ 2 := by
    rw [offsets, Int.Ico_eq_finset_map, sum_map, hn]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
    ring
  have h6 := six_mul_sum_range_sq b (half b)
  rw [hsum]
  rw [← h2] at h6 ⊢
  linarith

/-- D1 corollary: the second moment of the shifted low digit does not depend on `x`. -/
theorem twelve_mul_sum_lowDigit_sq (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    12 * ∑ u ∈ offsets b, lowDigit b (x + u) ^ 2 = b * (b ^ 2 + 2) := by
  rw [sum_lowDigit hb hb0 x (· ^ 2), twelve_mul_sum_sq hb]

theorem top_eq (hb0 : 0 < b) (y : ℤ) : top b y = (y + half b) / b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0.ne'
  unfold top lowDigit
  rw [show y - ((y + half b) % b - half b) = b * ((y + half b) / b) by
    have := Int.emod_add_mul_ediv (y + half b) b
    linarith]
  exact Int.mul_ediv_cancel_left _ hb'

theorem lowDigit_add_mul_top (hb0 : 0 < b) (x : ℤ) : lowDigit b x + b * top b x = x := by
  have := Int.emod_add_mul_ediv (x + half b) b
  rw [top_eq hb0, lowDigit]
  linarith

theorem top_add_offset (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m + if half b - r ≤ u then 1 else 0 := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  simp only [offsets, mem_Ico] at hu
  rw [top_eq hb0, hx, show b * m + r + u + half b = r + u + half b + b * m by ring,
    Int.add_mul_ediv_left _ _ hb'.ne', add_comm m]
  congr 1
  split_ifs with h
  · exact ((Int.ediv_emod_unique (r := r + u + half b - b) (q := 1) hb').2
      ⟨by ring, by linarith, by linarith⟩).1
  · exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)

/-- D2: over the offsets the top digit takes only the values `m` and `m + 1`. -/
theorem top_add_offset_cases (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m ∨ top b (x + u) = m + 1 := by
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs <;> simp

theorem card_filter_le (hb : Even b) {r : ℤ} (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | half b - r ≤ u} : ℤ) = r := by
  have h2 := two_mul_half hb
  rw [offsets, Ico_filter_le, max_eq_right (by linarith), Int.card_Ico]
  omega

/-- D2: the top digit equals `m + 1` for exactly `r` of the `b` offsets. -/
theorem card_top_succ (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | top b (x + u) = m + 1} : ℤ) = r := by
  rw [← card_filter_le hb hr0 hrb]
  congr 2
  refine filter_congr fun u hu ↦ ?_
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs with h <;> simp [h]

/-- D2 closed form: `∑ top² = (b - r) m² + r (m + 1)²`. -/
theorem sum_top_sq (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    ∑ u ∈ offsets b, top b (x + u) ^ 2 = b * m ^ 2 + r * (2 * m + 1) := by
  calc ∑ u ∈ offsets b, top b (x + u) ^ 2
      = ∑ u ∈ offsets b, (m ^ 2 + (2 * m + 1) * if half b - r ≤ u then 1 else 0) :=
        sum_congr rfl fun u hu ↦ by
          rw [top_add_offset hb hb0 hx hr0 hrb hu]
          split_ifs <;> ring
    _ = b * m ^ 2 + r * (2 * m + 1) := by
        rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole, card_filter_le hb hr0 hrb,
          card_offsets hb, nsmul_eq_mul]
        ring

/-- D2 bound: the mean of `top²` over the offsets is at most `x² / b² + 1 / 4`. -/
theorem sum_top_sq_le (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    4 * b ^ 2 * ∑ u ∈ offsets b, top b (x + u) ^ 2 ≤ b * (4 * x ^ 2 + b ^ 2) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have key : ∀ m r : ℤ, 0 ≤ r → r < b →
      4 * b ^ 2 * ∑ u ∈ offsets b, top b (b * m + r + u) ^ 2
        ≤ b * (4 * (b * m + r) ^ 2 + b ^ 2) := by
    intro m r hr0 hrb
    rw [sum_top_sq hb hb0 rfl hr0 hrb]
    nlinarith [mul_nonneg hb'.le (sq_nonneg ((b : ℤ) - 2 * r))]
  have := key (x / b) (x % b) (Int.emod_nonneg _ hb'.ne') (Int.emod_lt_of_pos _ hb')
  rwa [Int.mul_ediv_add_emod] at this

section Tables

variable {n₁ n₂ : ℕ}

/-- A pair of offset tables. -/
abbrev Tables (b n₁ n₂ : ℕ) := (Fin n₁ → ZMod b) × (Fin n₂ → ZMod b)

/-- The offsets `(T₁ i + T₂ j, T₁ i' + T₂ j')` at two cells. -/
def pairHom (i i' : Fin n₁) (j j' : Fin n₂) : Tables b n₁ n₂ →+ ZMod b × ZMod b where
  toFun T := (T.1 i + T.2 j, T.1 i' + T.2 j')
  map_zero' := by simp
  map_add' S T := by ext <;> simp <;> ring

variable {i i' : Fin n₁} {j j' : Fin n₂}

theorem pairHom_surjective (hne : (i, j) ≠ (i', j')) :
    Function.Surjective (pairHom (b := b) i i' j j') := by
  rintro ⟨a, a'⟩
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun h ↦ hne (by rw [h])
    exact ⟨(0, Pi.single j a + Pi.single j' a'), by simp [pairHom, hj, hj.symm]⟩
  · exact ⟨(Pi.single i a + Pi.single i' a', 0), by simp [pairHom, hi, Ne.symm hi]⟩

theorem card_fiber_pairHom [NeZero b] (hne : (i, j) ≠ (i', j')) (y : ZMod b × ZMod b) :
    #{T : Tables b n₁ n₂ | pairHom i i' j j' T = y} = b ^ (n₁ + n₂ - 2) := by
  have hn : n₁ + n₂ = 2 + (n₁ + n₂ - 2) := by have := i.pos; have := j.pos; omega
  have hfib : ∀ z, #{T : Tables b n₁ n₂ | pairHom i i' j j' T = z}
      = #{T : Tables b n₁ n₂ | pairHom i i' j j' T = y} := fun z ↦
    AddMonoidHom.card_fiber_eq_of_mem_range _ (pairHom_surjective hne z) (pairHom_surjective hne y)
  have htot := card_eq_sum_card_fiberwise (s := (univ : Finset (Tables b n₁ n₂)))
    (t := univ) (f := pairHom i i' j j') (fun _ _ ↦ mem_univ _)
  simp only [hfib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul] at htot
  rw [← pow_add, hn, pow_add, ← sq] at htot
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne b)) 2) htot).symm

/-- D3: for distinct cells the two offsets are independent and uniform mod `b`. -/
theorem card_offsetPair [NeZero b] (hne : (i, j) ≠ (i', j')) (a a' : ZMod b) :
    #{T : Tables b n₁ n₂ | T.1 i + T.2 j = a ∧ T.1 i' + T.2 j' = a'} = b ^ (n₁ + n₂ - 2) := by
  rw [← card_fiber_pairHom hne (a, a')]
  simp [pairHom]

/-- Pairwise independence: the table sum of `f (U i j) * g (U i' j')` factors. -/
theorem sum_mul_offsetPair [NeZero b] {R : Type*} [CommRing R] (hne : (i, j) ≠ (i', j'))
    (f g : ZMod b → R) :
    ∑ T : Tables b n₁ n₂, f (T.1 i + T.2 j) * g (T.1 i' + T.2 j')
      = b ^ (n₁ + n₂ - 2) * ((∑ a, f a) * ∑ a, g a) := by
  let F : ZMod b × ZMod b → R := fun y ↦ f y.1 * g y.2
  calc ∑ T : Tables b n₁ n₂, f (T.1 i + T.2 j) * g (T.1 i' + T.2 j')
      = ∑ y, ∑ T : Tables b n₁ n₂ with pairHom i i' j j' T = y, F (pairHom i i' j j' T) :=
        (sum_fiberwise _ _ _).symm
    _ = ∑ y, (b ^ (n₁ + n₂ - 2) : ℕ) • F y := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_congr rfl fun T hT ↦ by rw [(mem_filter.1 hT).2], sum_const,
          card_fiber_pairHom hne]
    _ = _ := by
        rw [← smul_sum, Fintype.sum_prod_type, sum_mul_sum, nsmul_eq_mul]
        push_cast
        rfl

/-- Balanced representative of a residue, in `[-h, h)`. -/
def lift (b : ℕ) (a : ZMod b) : ℤ := lowDigit b a.val

theorem sum_lift [NeZero b] {M : Type*} [AddCommMonoid M] (hb : Even b) (F : ℤ → M) :
    ∑ a : ZMod b, F (lift b a) = ∑ u ∈ offsets b, F u := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  refine sum_nbij' (lift b) (fun u ↦ (u : ZMod b)) (fun a _ ↦ lowDigit_mem hb hb0 _)
    (fun _ _ ↦ mem_univ _) (fun a _ ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  · rw [lift, (ZMod.intCast_eq_intCast_iff _ _ _).2 (lowDigit_modEq _), Int.cast_natCast,
      ZMod.natCast_zmod_val]
  · rw [lift, ZMod.val_intCast, lowDigit_congr (Int.mod_modEq u b), lowDigit_of_mem hb hu]

/-- D4: low-digit energies at two distinct cells are uncorrelated over the tables:
`E[g g'] = E[g] E[g']`, with the averages over the `b ^ (n₁ + n₂)` tables cleared. -/
theorem energy_uncorrelated [NeZero b] (hne : (i, j) ≠ (i', j')) (x x' : ℤ) :
    (b : ℤ) ^ (n₁ + n₂) * ∑ T : Tables b n₁ n₂,
        lowDigit b (x + lift b (T.1 i + T.2 j)) ^ 2 * lowDigit b (x' + lift b (T.1 i' + T.2 j')) ^ 2
      = (∑ T : Tables b n₁ n₂, lowDigit b (x + lift b (T.1 i + T.2 j)) ^ 2)
        * ∑ T : Tables b n₁ n₂, lowDigit b (x' + lift b (T.1 i' + T.2 j')) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, n₁ + n₂ = N + 2 := ⟨n₁ + n₂ - 2, by have := i.pos; have := j.pos; omega⟩
  have h1 := sum_mul_offsetPair (R := ℤ) hne (fun a ↦ lowDigit b (x + lift b a) ^ 2) (fun _ ↦ 1)
  have h2 := sum_mul_offsetPair (R := ℤ) hne (fun _ ↦ 1) (fun a ↦ lowDigit b (x' + lift b a) ^ 2)
  have h12 := sum_mul_offsetPair (R := ℤ) hne (fun a ↦ lowDigit b (x + lift b a) ^ 2)
    (fun a ↦ lowDigit b (x' + lift b a) ^ 2)
  simp only [mul_one, one_mul, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h1 h2
  rw [h12, h1, h2, hN, Nat.add_sub_cancel, pow_add]
  ring

/-- D4 value: the mean of the energy product is `((b² + 2) / 12)²` for all `x, x'`. -/
theorem energy_product [NeZero b] (hb : Even b) (hne : (i, j) ≠ (i', j')) (x x' : ℤ) :
    144 * ∑ T : Tables b n₁ n₂,
        lowDigit b (x + lift b (T.1 i + T.2 j)) ^ 2 * lowDigit b (x' + lift b (T.1 i' + T.2 j')) ^ 2
      = (b : ℤ) ^ (n₁ + n₂) * (b ^ 2 + 2) ^ 2 := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨N, hN⟩ : ∃ N, n₁ + n₂ = N + 2 := ⟨n₁ + n₂ - 2, by have := i.pos; have := j.pos; omega⟩
  have e (y : ℤ) : 12 * ∑ a : ZMod b, lowDigit b (y + lift b a) ^ 2 = b * (b ^ 2 + 2) := by
    rw [sum_lift hb (fun u ↦ lowDigit b (y + u) ^ 2), twelve_mul_sum_lowDigit_sq hb hb0]
  have h12 := sum_mul_offsetPair (R := ℤ) hne (fun a ↦ lowDigit b (x + lift b a) ^ 2)
    (fun a ↦ lowDigit b (x' + lift b a) ^ 2)
  rw [h12, hN, Nat.add_sub_cancel, pow_add]
  calc 144 * ((b : ℤ) ^ N * ((∑ a : ZMod b, lowDigit b (x + lift b a) ^ 2)
          * ∑ a : ZMod b, lowDigit b (x' + lift b a) ^ 2))
      = (b : ℤ) ^ N * ((12 * ∑ a : ZMod b, lowDigit b (x + lift b a) ^ 2)
          * (12 * ∑ a : ZMod b, lowDigit b (x' + lift b a) ^ 2)) := by ring
    _ = _ := by rw [e, e]; ring

end Tables

#print axioms lowDigit_add_mul_top
#print axioms lowDigit_bijOn
#print axioms twelve_mul_sum_lowDigit_sq
#print axioms top_add_offset_cases
#print axioms card_top_succ
#print axioms sum_top_sq
#print axioms sum_top_sq_le
#print axioms card_offsetPair
#print axioms sum_mul_offsetPair
#print axioms energy_uncorrelated
#print axioms energy_product

end OffsetDigit
