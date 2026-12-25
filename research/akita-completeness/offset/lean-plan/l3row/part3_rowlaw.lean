import L3RowPrelude
import part1_tools
import part2_units

/-! ## The row law as a count over supports, signs and digits (hr.md Lemma 3.2), second half:
`Pi3.rowGF` counts the supports of the cylinders `0..7`, the signs and the digits by row value. -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The product over the units as a sum over the local data -/

/-- Every coordinate's hit is allowed by its status under cylinder `c` for coefficient `k`. -/
def okT (c k : ℕ) (τ : Fin 128 → Om) : Prop := ∀ x : Fin 128, okH (Pi3.status c k x.val) (τ x).1

/-- The number of hits. -/
def hitsT (τ : Fin 128 → Om) : ℕ := ∑ x, hN (τ x)

/-- The exponent: the row value plus 16 per hit. -/
def expT (τ : Fin 128 → Om) : ℕ :=
  ∑ u, hN (τ (xs u)) * e1 (τ (xs u)) +
    ∑ v, (hN (τ (xa v)) * eA (τ (xa v)) (τ (xb v)) + hN (τ (xb v)) * eB (τ (xa v)) (τ (xb v)))

/-- `1` if the hit pattern is allowed, else `0`. -/
def okN (c k : ℕ) (τ : Fin 128 → Om) : ℕ := if okT c k τ then 1 else 0

theorem okN_eq (c k : ℕ) (τ : Fin 128 → Om) :
    (∏ u, (if okH (Pi3.status c k (xs u).val) (τ (xs u)).1 then 1 else 0 : ℕ)) *
      ∏ v, (if okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
        okH (Pi3.status c k (xb v).val) (τ (xb v)).1 then 1 else 0 : ℕ) = okN c k τ := by
  unfold okN
  rw [prod_ite_zero, prod_ite_zero]
  simp only [prod_const_one, mem_univ, forall_const]
  have h := forall_units fun x => okH (Pi3.status c k x.val) (τ x).1
  by_cases hok : okT c k τ
  · obtain ⟨h1, h2, h3⟩ := h.mp hok
    have h23 : ∀ v, okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
        okH (Pi3.status c k (xb v).val) (τ (xb v)).1 := fun v => ⟨h2 v, h3 v⟩
    simp [hok, h1, h23]
  · rw [ite_eq_right hok]
    by_cases h1 : ∀ u, okH (Pi3.status c k (xs u).val) (τ (xs u)).1
    · have h23 : ¬ ∀ v, okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
          okH (Pi3.status c k (xb v).val) (τ (xb v)).1 := fun hc =>
        hok (h.mpr ⟨h1, fun v => (hc v).1, fun v => (hc v).2⟩)
      rw [ite_eq_right h23, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem gS_eq (st : ℕ) (ω : Om) : gS st ω =
    C (((if okH st ω.1 then 1 else 0 : ℕ) : ℕ[X])) * (X ^ hN ω * C (X ^ (hN ω * e1 ω))) := by
  unfold gS
  split_ifs <;> simp

theorem gP_eq (st st' : ℕ) (ω ω' : Om) : gP st st' ω ω' =
    C (((if okH st ω.1 ∧ okH st' ω'.1 then 1 else 0 : ℕ) : ℕ[X])) *
      (X ^ (hN ω + hN ω') * C (X ^ (hN ω * eA ω ω' + hN ω' * eB ω ω'))) := by
  unfold gP
  split_ifs <;> simp

/-- The term of the assignment `τ`: `z ^ hits * x ^ exponent` if the hit pattern is allowed. -/
def termY (c k : ℕ) (τ : Fin 128 → Om) : ℕ[X][X] :=
  C ((okN c k τ : ℕ) : ℕ[X]) * (X ^ hitsT τ * C (X ^ expT τ))

theorem W_eq (c k : ℕ) (τ : Fin 128 → Om) :
    (∏ u, gS (Pi3.status c k (xs u).val) (τ (xs u))) *
        ∏ v, gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) (τ (xa v)) (τ (xb v)) =
      termY c k τ := by
  unfold termY
  have hh : hitsT τ = ∑ u, hN (τ (xs u)) + ∑ v, (hN (τ (xa v)) + hN (τ (xb v))) := by
    rw [hitsT, sum_by_units, sum_add_distrib]
  simp only [gS_eq, gP_eq]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, ← map_prod, ← map_prod, ← map_prod, ← map_prod, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod, ← okN_eq, hh, expT, pow_add, pow_add,
    Nat.cast_mul, map_mul, map_mul]
  ring

theorem prod_range_80 {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ u ∈ range 80, f u = (∏ u : Fin 32, f u.val) * ∏ v : Fin 48, f (32 + v.val) := by
  have h : range 80 = range (32 + 48) := rfl
  rw [h, prod_range_add, Fin.prod_univ_eq_prod_range f 32,
    Fin.prod_univ_eq_prod_range (fun v => f (32 + v)) 48]

theorem cylY_eq (c k : ℕ) :
    Pi3.cylY Pi3.cntU 16 c k 80 =
      ∑ τ : Fin 128 → Om, termY c k τ := by
  have hS : ∀ u : Fin 32, Pi3.ufacY Pi3.cntU 16 u.val (Pi3.status c k (Pi3.unitX1 u.val))
      (Pi3.status c k (Pi3.unitX2 u.val)) = ∑ ω, gS (Pi3.status c k (xs u).val) ω := fun u =>
    (sum_gS _ _ _ u.2).symm
  have hP : ∀ v : Fin 48, Pi3.ufacY Pi3.cntU 16 (32 + v.val)
      (Pi3.status c k (Pi3.unitX1 (32 + v.val))) (Pi3.status c k (Pi3.unitX2 (32 + v.val))) =
      ∑ ω, ∑ ω', gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) ω ω' := fun v =>
    (sum_gP _ _ _ (by omega)).symm
  unfold Pi3.cylY
  rw [prod_range_80, prod_congr rfl fun u _ => hS u, prod_congr rfl fun v _ => hP v]
  exact (sum_units (fun u ω => gS (Pi3.status c k (xs u).val) ω)
    (fun v ω ω' => gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) ω ω')).symm.trans
    (sum_congr rfl fun τ _ => W_eq c k τ)

theorem coeff_fsum2 {ι : Type*} (s : Finset ι) (f : ι → ℕ[X][X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by simp

theorem coeff_term (o n e m : ℕ) :
    (C ((o : ℕ) : ℕ[X]) * (X ^ n * C (X ^ e)) : ℕ[X][X]).coeff m =
      if n = m then (o : ℕ[X]) * X ^ e else 0 := by
  have hm : (X : ℕ[X][X]) ^ n * C (X ^ e) = monomial n (X ^ e) := by
    rw [X_pow_mul_C, C_mul_X_pow_eq_monomial]
  rw [hm, coeff_C_mul]
  by_cases h : n = m
  · subst h
    simp
  · simp [coeff_monomial, h]

theorem term_ite (p : Prop) (n m e : ℕ) :
    (if n = m then (((if p then 1 else 0 : ℕ) : ℕ) : ℕ[X]) * X ^ e else 0) =
      if p ∧ n = m then X ^ e else 0 := by
  by_cases h : p <;> by_cases h2 : n = m <;> simp [h, h2]

theorem termY_coeff (c k : ℕ) (τ : Fin 128 → Om) :
    (termY c k τ).coeff 31 = if okT c k τ ∧ hitsT τ = 31 then X ^ expT τ else 0 :=
  (coeff_term _ _ _ _).trans (term_ite _ _ _ _)

theorem cylGF_eq (c k : ℕ) :
    Pi3.cylGF Pi3.cntU 16 c k =
      ∑ τ : Fin 128 → Om, if okT c k τ ∧ hitsT τ = 31 then X ^ expT τ else 0 := by
  have h1 : Pi3.cylGF Pi3.cntU 16 c k = (∑ τ : Fin 128 → Om, termY c k τ).coeff 31 :=
    congrArg (fun p : ℕ[X][X] => p.coeff 31) (cylY_eq c k)
  exact h1.trans ((coeff_fsum2 univ (termY c k) 31).trans
    (sum_congr rfl fun τ _ => termY_coeff c k τ))

end L3Row
