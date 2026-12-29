import Readout
import Retry

open Finset PaperLib.Probability.Concentration

noncomputable section

namespace AkitaOriginal.Stock

variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem mean_pair (F : α × β → ℝ) :
    mean F = mean (fun b => mean (fun a => F (a, b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Finset.mul_sum, mul_assoc]

theorem mean_coords (F : (Fin n → α) → ℝ) :
    mean F = finExpect (uniform n α) F := by
  simp only [mean, finExpect, uniform, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, inv_pow]

theorem mean_equiv (e : α ≃ α) (F : α → ℝ) :
    mean (fun a => F (e a)) = mean F :=
  Fintype.sum_equiv e _ _ fun _ => rfl

theorem variance_equiv (e : α ≃ α) (F : α → ℝ) :
    variance (fun a => F (e a)) = variance F := by
  rw [variance, variance, mean_equiv]
  exact mean_equiv e (fun x => (F x - mean F) ^ 2)

theorem total_variance [Nonempty α] (F : α × β → ℝ) :
    variance F =
      mean (fun b => variance (fun a => F (a, b))) +
      variance (fun b => mean (fun a => F (a, b))) := by
  unfold variance
  rw [mean_pair, ← mean_add]
  refine congrArg (@mean β _) ?_
  funext b
  rw [show mean F = _ from mean_pair F]
  have h := shifted_square (fun a => F (a, b)) (mean fun j => mean (fun a => F (a, j)))
  have sq_sub_comm (x y : ℝ) : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  simp only [variance, sq_sub_comm (mean fun j => mean (fun a => F (a, j)))] at h ⊢
  exact h

abbrev BasisChange (n : ℕ) (α β : Type) := β → Equiv.Perm (Fin n → α)

def budget (e : BasisChange n α β) (F : (Fin n → α) × β → ℝ) : ℝ :=
  mean (fun b => cost (uniform n α) (fun a => F (e b a, b))) +
  variance (fun b => mean (fun a => F (a, b)))

theorem adapted_variance [Nonempty α] (e : BasisChange n α β) (F : (Fin n → α) × β → ℝ) :
    variance F ≤ budget e F := by
  rw [total_variance, budget]
  refine add_le_add (mean_mono fun b => ?_) le_rfl
  rw [← variance_equiv (e b), variance, mean_coords, mean_coords]
  exact variance_le_cost _ _ (fun _ _ => by unfold uniform; positivity) uniform_sum

def price (n : ℕ) (μ v : ℝ) : ℝ :=
  (v + μ ^ 2 * (1 - (μ + v / μ)) ^ n) / (v + μ ^ 2)

theorem comparison [Nonempty α] [Nonempty β] (e : BasisChange n α β)
    (F : (Fin n → α) × β → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (N : ℕ)
    (hm : 0 < mean F) (v : ℝ) (hv : budget e F ≤ v) (hu : mean F + v / mean F ≤ 1) :
    mean (fun x => (1 - F x) ^ N) ≤ price N (mean F) v :=
  retry_bound F hF N hm v ((adapted_variance e F).trans hv) hu

abbrev SetupChange := BasisChange 5242880 Word (Points × Proposals)

theorem stock_comparison (e : SetupChange) (f : Coefficients) (r : Query) (h : Fin 7) :
    0 < mean (score f r h) → ∀ v, budget e (score f r h) ≤ v →
      mean (score f r h) + v / mean (score f r h) ≤ 1 →
      exhaustion f r h ≤ price 4096 (mean (score f r h)) v := by
  let : Nonempty Word := ⟨⟨0, by decide⟩⟩
  let : Nonempty (Points × Proposals) := ⟨zeroCoins.2⟩
  unfold exhaustion
  exact comparison e (score f r h) (score_bounds f r h) 4096

end AkitaOriginal.Stock
