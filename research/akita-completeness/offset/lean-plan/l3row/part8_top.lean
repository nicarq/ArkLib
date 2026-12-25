import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows
import part7_xtail

/-! ## The moment of the two top rows over the model's answers -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The answers the two top rows read: the 30 L2 mask candidates, the L2 offsets of the two top
elements and the two L3 mask candidates. -/
abbrev Tp : Type :=
  ((Fin 30 → Fin (2 ^ 129)) × (Fin 2 → Fin 128 → Fin 256)) × (Fin 2 → Fin (2 ^ 129))

/-- The logical top digits of the two top elements, from the L2 masks `M` and the offsets `u`. -/
def tcM (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (m : Fin 2) (j : Fin 128) : ℤ :=
  topDigit (∑ r, nega (M r) (S m r) j) (u m j)

/-- The value of the two top rows at coefficient `k`. -/
def ytM (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) : ℤ :=
  rv k c₀ (tcM S M u 0) + rv k c₁ (tcM S M u 1)

/-- The integrand of the top-row moment. -/
def GY (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (c : ℝ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) : ℝ :=
  ind (Legal (tcM S M u)) * Real.exp (c * ((ytM k S M u c₀ c₁ : ℤ) : ℝ))

theorem mask31_sum' (F : (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * maskE F := by
  rw [← mask31_law F]
  field_simp

/-- A pair as a function on `Fin 2`. -/
def twoEquiv (α : Type) : α × α ≃ (Fin 2 → α) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun c := (c 0, c 1)
  left_inv _ := rfl
  right_inv c := by
    funext i
    fin_cases i <;> rfl

theorem twoEquiv_zero {α : Type} (a b : α) : twoEquiv α (a, b) 0 = a := rfl

theorem twoEquiv_one {α : Type} (a b : α) : twoEquiv α (a, b) 1 = b := rfl

theorem ytop_eq (k : Fin 128) (t : Fin 2 → Fin 128 → ℤ) (c₀ c₁ : Fin 128 → ℤ) :
    Ytop pack128 k t c₀ c₁ = rv k c₀ (t 0) + rv k c₁ (t 1) := rfl

theorem sum_two_masks (ME : ((Fin 128 → ℤ) → ℝ) → ℝ)
    (law : ∀ F : (Fin 128 → ℤ) → ℝ, ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * ME F)
    (H : (Fin 128 → ℤ) → (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin 2 → Fin (2 ^ 129), H (mask31 (c 0).val) (mask31 (c 1).val) =
      2 ^ 129 * 2 ^ 129 * ME fun c₀ => ME fun c₁ => H c₀ c₁ := by
  rw [← (twoEquiv (Fin (2 ^ 129))).sum_comp, Fintype.sum_prod_type]
  simp only [twoEquiv_zero, twoEquiv_one]
  rw [sum_congr rfl fun (a : Fin (2 ^ 129)) _ => law (H (mask31 a.val)), ← mul_sum,
    law fun c₀ => ME (H c₀)]
  ring

theorem sum_l2_masks (G : (Fin 30 → Fin 128 → ℤ) → ℝ) :
    (2 ^ 97) ^ 30 * ∑ c : Fin 30 → Fin (2 ^ 129), G (fun r => mask31 (c r).val) =
      ∑ ρ : Fin 30 → Fin (2 ^ 98), ∑ e : Fin 30 × Fin 128 → Bool,
        G (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) := by
  have hrow : ∀ (_ : Fin 30) (F : (Fin 128 → ℤ) → ℝ),
      (2 : ℝ) ^ 97 * ∑ a : Fin (2 ^ 129), F (mask31 a.val) =
        1 * ∑ b : Fin (2 ^ 98) × (Fin 128 → Bool), F (maskOf (colexSet 128 31 b.1.val) b.2) := by
    intro _ F
    rw [mask31_sum F, one_mul, Fintype.sum_prod_type,
      Fin.sum_univ_eq_sum_range (fun r => ∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e))
        (2 ^ 98)]
    field_simp
  have h := joint_law (ι := Fin 30) (fun _ (a : Fin (2 ^ 129)) => mask31 a.val)
    (fun _ (b : Fin (2 ^ 98) × (Fin 128 → Bool)) => maskOf (colexSet 128 31 b.1.val) b.2)
    ((2 : ℝ) ^ 97) 1 hrow G
  rw [Fintype.card_fin, one_pow, one_mul] at h
  rw [h, ← (Equiv.arrowProdEquivProdArrow (Fin 30) (fun _ => Fin (2 ^ 98))
    (fun _ => Fin 128 → Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← (Equiv.curry (Fin 30) (Fin 128) Bool).symm.sum_comp]
  rfl

theorem tcM_topCell (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (A : Fin 30 → Finset (Fin 128))
    (e : Fin 30 × Fin 128 → Bool) (u : Fin 2 × Fin 128 → Fin 256) :
    tcM S (fun r => maskOf (A r) fun i => e (r, i)) (fun m j => u (m, j)) = topCell S A e u := rfl

theorem card_Tp : (Fintype.card Tp : ℝ) = (2 ^ 129) ^ 30 * (256 ^ 128) ^ 2 * (2 ^ 129) ^ 2 := by
  have h : Fintype.card Tp = (2 ^ 129) ^ 30 * (256 ^ 128) ^ 2 * (2 ^ 129) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem top_aux (ME : ((Fin 128 → ℤ) → ℝ) → ℝ)
    (law : ∀ F : (Fin 128 → ℤ) → ℝ, ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * ME F)
    (G4 : (Fin 30 → Fin 128 → ℤ) → (Fin 2 → Fin 128 → Fin 256) → (Fin 128 → ℤ) →
      (Fin 128 → ℤ) → ℝ) (B : ℝ)
    (bound : ∀ ρ : Fin 30 → Fin (2 ^ 98), (∑ e : Fin 30 × Fin 128 → Bool,
      ∑ u : Fin 2 → Fin 128 → Fin 256, ME fun c₀ => ME fun c₁ =>
        G4 (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u c₀ c₁) ≤ B) :
    ∑ τ : Tp, G4 (fun r => mask31 (τ.1.1 r).val) τ.1.2 (mask31 (τ.2 0).val)
        (mask31 (τ.2 1).val) ≤ 2 ^ 129 * 2 ^ 129 / (2 ^ 97) ^ 30 * ((2 ^ 98) ^ 30 * B) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e1 : ∀ (c : Fin 30 → Fin (2 ^ 129)) (u : Fin 2 → Fin 128 → Fin 256),
      ∑ c3 : Fin 2 → Fin (2 ^ 129), G4 (fun r => mask31 (c r).val) u
        (mask31 (c3 0).val) (mask31 (c3 1).val) =
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ =>
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val) := fun c u =>
    sum_two_masks ME law (G4 (fun r => mask31 (c r).val) u)
  rw [sum_congr rfl fun c _ => sum_congr rfl fun u _ => e1 c u]
  have e2 : ∀ c : Fin 30 → Fin (2 ^ 129), (∑ u : Fin 2 → Fin 128 → Fin 256,
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ =>
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val)) =
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val) := fun c =>
    (mul_sum _ _ _).symm
  rw [sum_congr rfl fun c _ => e2 c, ← mul_sum]
  have h3 := sum_l2_masks fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
    ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁
  have h6 : (∑ ρ : Fin 30 → Fin (2 ^ 98), ∑ e : Fin 30 × Fin 128 → Bool,
      (fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁)
        (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i))) ≤
      (2 ^ 98) ^ 30 * B := by
    refine (sum_le_sum fun ρ _ => bound ρ).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [← h3] at h6
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h6
    (by positivity : (0 : ℝ) ≤ 2 ^ 129 * 2 ^ 129 / (2 ^ 97) ^ 30))
  field_simp

set_option exponentiation.threshold 8192 in
/-- **The top-row moment over the model's answers.** -/
theorem top_moment {h Ψq : ℚ}
    (hh : (h, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
      (h, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
      (h, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : Fin 128)
    (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (hS : ∀ m r, ∑ x, S m r x ^ 2 ≤ 14336) :
    ∑ τ : Tp, GY k S (σ * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
        (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) ≤ Fintype.card Tp * ((Ψq : ℚ) : ℝ) := by
  have h4 : ∀ ρ : Fin 30 → Fin (2 ^ 98), (∑ e : Fin 30 × Fin 128 → Bool,
      ∑ u : Fin 2 → Fin 128 → Fin 256, maskE fun c₀ => maskE fun c₁ =>
        GY k S (σ * (h : ℝ)) (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u
          c₀ c₁) ≤ (256 ^ 128) ^ 2 * 2 ^ 3840 * ((Ψq : ℚ) : ℝ) := by
    intro ρ
    have hb := top_rows_bound hh hσ k S hS (fun r => colexSet 128 31 (ρ r).val) fun r =>
      (card_colexSet (rank_lt _ (ρ r).isLt)).le
    unfold topE at hb
    rw [← sum_div, div_div, div_le_iff₀ (by positivity)] at hb
    have e5 : ∀ e : Fin 30 × Fin 128 → Bool, (∑ u : Fin 2 → Fin 128 → Fin 256,
        maskE fun c₀ => maskE fun c₁ => GY k S (σ * (h : ℝ))
          (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u c₀ c₁) =
        ∑ u : Fin 2 × Fin 128 → Fin 256, maskE fun c₀ => maskE fun c₁ =>
          if Legal (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) then
            Real.exp (σ * (h : ℝ) * (Ytop pack128 k
              (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) c₀ c₁ : ℤ))
          else 0 := by
      intro e
      refine ((Equiv.curry (Fin 2) (Fin 128) (Fin 256)).sum_comp _).symm.trans ?_
      refine sum_congr rfl fun u _ => ?_
      have key : ∀ c₀ c₁ : Fin 128 → ℤ, GY k S (σ * (h : ℝ))
          (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) (Function.curry u)
          c₀ c₁ =
          if Legal (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) then
            Real.exp (σ * (h : ℝ) * (Ytop pack128 k
              (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) c₀ c₁ : ℤ))
          else 0 := by
        intro c₀ c₁
        unfold GY ytM
        rw [show tcM S (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i))
          (Function.curry u) = topCell S (fun r => colexSet 128 31 (ρ r).val) e u from rfl,
          ← ind_eq, ite_mul, one_mul, zero_mul, ytop_eq]
      simp only [Equiv.curry_apply, key]
    refine ((sum_congr rfl fun e _ => e5 e).trans_le hb).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    norm_num
    ring
  refine (top_aux maskE mask31_sum' (GY k S (σ * (h : ℝ))) _ h4).trans (le_of_eq ?_)
  rw [card_Tp]
  have e8 : ((2 : ℝ) ^ 98) ^ 30 = (2 ^ 97) ^ 30 * 2 ^ 30 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have e9 : ((2 : ℝ) ^ 129) ^ 30 = 2 ^ 30 * 2 ^ 3840 := by
    rw [← pow_mul, ← pow_add]
  rw [e8, e9]
  field_simp

end L3Row
