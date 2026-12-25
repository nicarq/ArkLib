import L3RowPrelude
import part1_tools

/-! ## The row law as a count over supports, signs and digits (hr.md Lemma 3.2), first half:
the product over the 80 packing units is a sum over hit patterns, signs and digits. -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The packing units as a partition of the physical coordinates -/

/-- The coordinate of single unit `u`. -/
def xs (u : Fin 32) : Fin 128 := ⟨Pi3.unitX1 u.val, by unfold Pi3.unitX1; split_ifs <;> omega⟩

/-- The first coordinate of pair unit `32 + v`, holding `a + b`. -/
def xa (v : Fin 48) : Fin 128 := ⟨Pi3.unitX1 (32 + v.val), by unfold Pi3.unitX1; split_ifs <;> omega⟩

/-- The second coordinate of pair unit `32 + v`, holding `b - a`. -/
def xb (v : Fin 48) : Fin 128 := ⟨Pi3.unitX2 (32 + v.val), by unfold Pi3.unitX2; split_ifs <;> omega⟩

def unitMap : Fin 32 ⊕ (Fin 48 ⊕ Fin 48) → Fin 128
  | .inl u => xs u
  | .inr (.inl v) => xa v
  | .inr (.inr v) => xb v

theorem unitMap_bij : Function.Bijective unitMap := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by simp⟩

/-- The 128 physical coordinates are the 32 singles and the two coordinates of the 48 pairs. -/
def unitE : Fin 32 ⊕ (Fin 48 ⊕ Fin 48) ≃ Fin 128 := Equiv.ofBijective unitMap unitMap_bij

theorem sum_by_units {M : Type*} [AddCommMonoid M] (f : Fin 128 → M) :
    ∑ x, f x = ∑ u, f (xs u) + (∑ v, f (xa v) + ∑ v, f (xb v)) := by
  rw [← Equiv.sum_comp unitE, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem forall_units (p : Fin 128 → Prop) :
    (∀ x, p x) ↔ (∀ u, p (xs u)) ∧ (∀ v, p (xa v)) ∧ ∀ v, p (xb v) := by
  constructor
  · exact fun h => ⟨fun u => h _, fun v => h _, fun v => h _⟩
  · rintro ⟨h1, h2, h3⟩ x
    obtain ⟨y, rfl⟩ := unitE.surjective x
    rcases y with u | v | v
    · exact h1 u
    · exact h2 v
    · exact h3 v

/-- A sum over all assignments of local data to the coordinates, of a product over the units, is
the product of the sums over the local data of each unit. -/
theorem sum_units {M Ω : Type*} [CommSemiring M] [Fintype Ω] (gS : Fin 32 → Ω → M)
    (gP : Fin 48 → Ω → Ω → M) :
    ∑ τ : Fin 128 → Ω, (∏ u, gS u (τ (xs u))) * ∏ v, gP v (τ (xa v)) (τ (xb v)) =
      (∏ u, ∑ ω, gS u ω) * ∏ v, ∑ ω, ∑ ω', gP v ω ω' := by
  have e1 := prod_univ_sum (fun _ : Fin 32 => (univ : Finset Ω)) gS
  have e2 := prod_univ_sum (fun _ : Fin 48 => (univ : Finset (Ω × Ω))) fun v p => gP v p.1 p.2
  rw [Fintype.piFinset_univ] at e1 e2
  simp only [← Fintype.sum_prod_type'] at *
  rw [e1, e2, sum_mul_sum, ← Equiv.sum_comp (Equiv.arrowCongr unitE (Equiv.refl Ω)),
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _)]
  refine sum_congr rfl fun f _ => ?_
  have hs : ∀ u, unitE.symm (xs u) = Sum.inl u := fun u => unitE.symm_apply_apply (Sum.inl u)
  have ha : ∀ v, unitE.symm (xa v) = Sum.inr (Sum.inl v) := fun v =>
    unitE.symm_apply_apply (Sum.inr (Sum.inl v))
  have hb : ∀ v, unitE.symm (xb v) = Sum.inr (Sum.inr v) := fun v =>
    unitE.symm_apply_apply (Sum.inr (Sum.inr v))
  simp [Equiv.arrowCongr, hs, ha, hb, Equiv.sumArrowEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-! ### The local data of a coordinate and the unit factors -/

/-- Hit, sign (`true` is `+`) and digit code (the digit is the code minus 8). -/
abbrev Om : Type := Bool × Bool × Fin 16

/-- The hit pattern is allowed by the status: a fixed coordinate (2) is hit, an excluded one (0)
is not. -/
def okH (st : ℕ) (h : Bool) : Prop := (h = true → st ≠ 0) ∧ (h = false → st ≠ 2)

def hN (ω : Om) : ℕ := if ω.1 then 1 else 0

/-- Exponent of a hit single: `16 ± d`. -/
def e1 (ω : Om) : ℕ := if ω.2.1 then 8 + ω.2.2.val else 24 - ω.2.2.val

/-- Exponent of a pair hit at its first coordinate: `16 ± (a + b)`. -/
def eA (ω ω' : Om) : ℕ :=
  if ω.2.1 then ω.2.2.val + ω'.2.2.val else 32 - ω.2.2.val - ω'.2.2.val

/-- Exponent of a pair hit at its second coordinate: `16 ± (b - a)`. -/
def eB (ω ω' : Om) : ℕ :=
  if ω'.2.1 then 16 + ω'.2.2.val - ω.2.2.val else 16 + ω.2.2.val - ω'.2.2.val

def gS (st : ℕ) (ω : Om) : ℕ[X][X] :=
  if okH st ω.1 then X ^ hN ω * C (X ^ (hN ω * e1 ω)) else 0

def gP (st st' : ℕ) (ω ω' : Om) : ℕ[X][X] :=
  if okH st ω.1 ∧ okH st' ω'.1 then
    X ^ (hN ω + hN ω') * C (X ^ (hN ω * eA ω ω' + hN ω' * eB ω ω'))
  else 0

theorem sum_Om {M : Type*} [AddCommMonoid M] (F : Om → M) :
    ∑ ω, F ω = ∑ d : Fin 16, F (false, true, d) + ∑ d : Fin 16, F (false, false, d) +
      (∑ d : Fin 16, F (true, true, d) + ∑ d : Fin 16, F (true, false, d)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem ksum_eq_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    Pi3.ksum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Pi3.ksum]
  | succ n ih => rw [Pi3.ksum, ih, sum_range_succ]

theorem ksum_fin {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    Pi3.ksum f n = ∑ i : Fin n, f i.val := by
  rw [ksum_eq_sum, Fin.sum_univ_eq_sum_range]

theorem kS_eq : Pi3.kS Pi3.cntU (X : ℕ[X]) = ∑ d : Fin 16, (X ^ (8 + d.val) + X ^ (24 - d.val)) := by
  unfold Pi3.kS
  rw [ksum_fin]
  simp [Pi3.cntU]

theorem kA_eq : Pi3.kA Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (d.val + d'.val) + X ^ (32 - d.val - d'.val)) := by
  unfold Pi3.kA
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

theorem kB_eq : Pi3.kB Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (16 + d'.val - d.val) + X ^ (16 + d.val - d'.val)) := by
  unfold Pi3.kB
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

theorem kT_eq : Pi3.kT Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (16 + 2 * d'.val) + X ^ (48 - 2 * d'.val) +
      X ^ (16 + 2 * d.val) + X ^ (48 - 2 * d.val)) := by
  unfold Pi3.kT
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

/-- The factor of a single unit is the sum over its local data. -/
theorem sum_gS (u st st' : ℕ) (hu : u < 32) :
    ∑ ω, gS st ω = Pi3.ufacY Pi3.cntU 16 u st st' := by
  unfold Pi3.ufacY Pi3.fac
  simp only [hu, ↓reduceIte]
  rw [sum_Om, kS_eq]
  by_cases h0 : st = 0
  · subst h0
    simp [gS, okH, hN]
    rw [map_ofNat C 32]
    norm_num
  · by_cases h2 : st = 2
    · subst h2
      simp [gS, okH, hN, e1, sum_add_distrib]
      rw [← mul_sum, ← mul_sum, ← mul_add]
      ring
    · simp [gS, okH, hN, e1, h0, h2, sum_add_distrib]
      rw [map_ofNat C 32, ← mul_sum, ← mul_sum, ← mul_add]
      ring

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The factor of a pair unit is the sum over the local data of its two coordinates. -/
theorem sum_gP (u st st' : ℕ) (hu : ¬ u < 32) :
    ∑ ω, ∑ ω', gP st st' ω ω' = Pi3.ufacY Pi3.cntU 16 u st st' := by
  have e1 : ∀ x y : Fin 16, x.val + y.val + (16 + y.val - x.val) = 16 + 2 * y.val := by
    intro x y; omega
  have e2 : ∀ x y : Fin 16, x.val + y.val + (16 + x.val - y.val) = 16 + 2 * x.val := by
    intro x y; omega
  have e3 : ∀ x y : Fin 16, 32 - x.val - y.val + (16 + y.val - x.val) = 48 - 2 * x.val := by
    intro x y; omega
  have e4 : ∀ x y : Fin 16, 32 - x.val - y.val + (16 + x.val - y.val) = 48 - 2 * y.val := by
    intro x y; omega
  unfold Pi3.ufacY Pi3.fac
  simp only [hu, ↓reduceIte]
  rw [kA_eq, kB_eq, kT_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have c : (st = 0 ∨ st = 2 ∨ (st ≠ 0 ∧ st ≠ 2)) := by omega
  have c' : (st' = 0 ∨ st' = 2 ∨ (st' ≠ 0 ∧ st' ≠ 2)) := by omega
  rcases c with rfl | rfl | ⟨h0, h2⟩ <;> rcases c' with rfl | rfl | ⟨h0', h2'⟩ <;>
    simp [gP, okH, hN, eA, eB, *] <;>
    simp only [e1, e2, e3, e4, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      map_ofNat C, nsmul_eq_mul] <;>
    norm_num <;> ring

end L3Row
