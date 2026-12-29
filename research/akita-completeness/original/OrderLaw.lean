import JointLaw

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock
namespace Counts

theorem minorant (i n k : ℕ) :
    i.choose (k+1) + n * i.choose k ≤ n.choose (k+1) + i * i.choose k := by
  rcases le_total i n with h | h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih =>
      rw [Nat.choose_succ_succ, Nat.succ_mul, Nat.succ_eq_add_one k]
      have := Nat.choose_le_choose k h
      omega
  · suffices ∀ t : ℕ, n + t ≤ i →
        (n+t).choose (k+1) + n * i.choose k ≤ n.choose (k+1) + (n+t) * i.choose k by
      simpa only [Nat.add_sub_of_le h] using this (i-n) (by omega)
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have := Nat.choose_le_choose k (show n+t ≤ i by omega)
      have ih' := ih (by omega)
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.succ_mul, Nat.succ_eq_add_one k]
      omega

def allowance (i k : ℕ) : ℝ :=
  i - (i.choose (k+1) : ℝ) / i.choose k

def term (i k n : ℕ) : ℝ :=
  (n.choose (k+1) : ℝ) / i.choose k

theorem line (i k n : ℕ) (hi : k ≤ i) :
    (n : ℝ) ≤ allowance i k + term i k n := by
  have h : (0 : ℝ) < (i.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have e : (i.choose (k+1) : ℝ) + n * (i.choose k : ℝ) ≤
      (n.choose (k+1) : ℝ) + i * (i.choose k : ℝ) := by exact_mod_cast minorant i n k
  unfold allowance term
  field_simp
  linarith only [e]

variable {I : Type}

theorem subset_count (s : Finset I) (p : I → Prop) [DecidablePred p] (k : ℕ) :
    ((s.filter p).card.choose k : ℝ) =
    ∑ t ∈ s.powersetCard k, flag (∀ j ∈ t, p j) := by
  have h : (s.filter p).powersetCard k =
      (s.powersetCard k).filter (fun t => ∀ j ∈ t, p j) := by
    ext t
    simp only [mem_filter, mem_powersetCard, Finset.subset_iff]
    grind
  rw [← card_powersetCard, h]
  simp only [flag, ← Finset.sum_boole]
  apply sum_congr rfl
  intro t _
  split_ifs <;> rfl

abbrev Energy := Fin 512 → ℕ

structure Layer where
  group : Finset (Fin 512)
  level : ℕ
  weight : ℝ
  index : ℕ
  prior : ℕ
  nonneg : 0 ≤ weight
  valid : prior ≤ index

def Layer.count (a : Layer) (v : Energy) :=
  (a.group.filter (fun j => a.level ≤ v j)).card

def Layer.rate (a : Layer) (v : Energy) :=
  a.weight * a.count v

def Layer.base (a : Layer) :=
  a.weight * allowance a.index a.prior

def Layer.cost (a : Layer) (v : Energy) :=
  a.weight * term a.index a.prior (a.count v)

theorem Layer.subsets (a : Layer) (v : Energy) :
    a.cost v = a.weight *
      ((∑ t ∈ a.group.powersetCard (a.prior+1), flag (∀ j ∈ t, a.level ≤ v j)) /
        a.index.choose a.prior) := by
  unfold Layer.cost term Layer.count
  rw [subset_count]

variable [Fintype I]

def score (A : I → Layer) (v : Energy) := ∑ i, (A i).cost v
def fee (A : I → Layer) := ∑ i, (A i).base
def rate (A : I → Layer) (v : Energy) := ∑ i, (A i).rate v

theorem rate_le (A : I → Layer) (v : Energy) :
    rate A v ≤ fee A + score A v := by
  unfold rate fee score
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold Layer.rate Layer.base Layer.cost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (line _ _ _ (A i).valid) (A i).nonneg


theorem nonneg (A : I → Layer) (v : Energy) : 0 ≤ score A v := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (A i).nonneg (by unfold term; positivity)

abbrev Reading := FreshDraw → BeforeOpening → Endpoint → Energy

def price (f : Coefficients) (r : Query) (A : I → Layer) (V : Reading) :=
  mean fun d => mean fun p =>
    paid (fun b => score A (V d b p)) (beforeOpening f r d)

theorem debit (A : I → Layer) (v : Energy) (P : Prop)
    (hp : P → 0.975 < rate A v) :
    (0.975 - fee A) * flag P ≤ score A v := by
  by_cases h : P
  · simp only [flag, h, ↓reduceIte, mul_one]
    exact sub_le_iff_le_add'.mpr ((hp h).le.trans (rate_le A v))
  · simpa only [flag, h, ↓reduceIte, mul_zero] using nonneg A v

theorem third_of_counts (f : Coefficients) (r : Query) (A : I → Layer) (V : Reading)
    (covers : ∀ d b, beforeOpening f r d = some b → ∀ p,
      admission 3 (b.output p) < 1 / 40 → 0.975 < rate A (V d b p))
    (base : fee A < 0.975)
    (integral : price f r A V ≤ (0.975 - fee A) * (0.992 / 2 ^ 136)) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have h : (0.975 - fee A) * (0.992 * exceptional f r 3) ≤ price f r A V := by
    refine (mul_le_mul_of_nonneg_left (fresh_exceptional f r)
      (sub_nonneg.mpr base.le)).trans ?_
    unfold drawMass price
    rw [← mean_scale]
    apply mean_mono
    intro d
    rw [← mean_scale]
    apply mean_mono
    intro p
    cases he : beforeOpening f r d with
    | none => simp [paid]
    | some b =>
      exact debit A (V d b p) _ (covers d b he p)
  have he := le_of_mul_le_mul_left (h.trans integral) (sub_pos.mpr base)
  linarith only [he]


end Counts
end AkitaOriginal.Stock
