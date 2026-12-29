import ColumnLayout
import ActivityLaw
import OrderLaw

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock
namespace TwoTail

abbrev Index := Fin 512

def column (x : Vector) (j : Index) : ℤ :=
  (∑ r ∈ range 12, if r * 512 + j.val < 5712 then cellEnergy x (r * 512 + j.val) else 0)
    + if 80 ≤ j.val ∧ j.val < 272 then 224 else 0

def chosen (j : Index) := 160 + (j.val / 8 + 2) % 64

theorem chosen_tile (j : Index) :
    160 ≤ chosen j ∧ chosen j < 224 ∧ (3312 + 8 * chosen j) % 512 = j.val / 8 * 8 := by
  unfold chosen
  omega

def emptyTile (x : Vector) (j : Index) : Prop :=
  ∀ i < 8, cellEnergy x (3312 + 8 * chosen j + i) = 0

def cutoff (x : Vector) (j : Index) : ℤ :=
  if j.val < 80 then (if emptyTile x j then 58100 else 59900)
  else (if emptyTile x j then 53150 else 54800)

def large (x : Vector) (j : Index) := cutoff x j < column x j

def count (x : Vector) := (univ.filter (large x)).card

def first (x : Vector) := ∃ j, 72000 < column x j

def third (x : Vector) := 3 ≤ count x

def base (j : Index) : ℕ := 778520110 + if j.val < 80 then 1016171107 else 0

def upper (x : Vector) (j : Index) : ℕ :=
  if 72000 < column x j then 512000000000 else if large x j then 10266216726 else base j

theorem base_sum : ∑ j : Index, base j = 479895984880 := by
  have h : (univ.filter (fun j : Index => j.val < 80)) = Iio (80 : Fin 512) := by
    ext j
    simp [Fin.lt_def]
  simp only [base, sum_add_distrib, ← sum_filter, h, sum_const, card_univ,
    Fin.card_Iio, Fintype.card_fin, smul_eq_mul]
  rfl

def total (x : Vector) := ∑ j, upper x j

theorem two_bound (x : Vector) (h₁ : ¬first x) (h₃ : ¬third x) :
    total x ≤ 498871378112 := by
  unfold total
  have h : count x ≤ 2 := Nat.le_of_lt_succ (not_le.mp h₃)
  calc
    _ ≤ ∑ j, (base j + if large x j then 9487696616 else 0) := by
      apply sum_le_sum
      intro j _
      rw [upper, ite_eq_right (not_exists.mp h₁ j)]
      unfold base
      split_ifs <;> omega
    _ = 479895984880 + count x * 9487696616 := by
      rw [sum_add_distrib, base_sum, ← sum_filter]
      simp [count]
    _ ≤ _ := by omega

def overPriceAt (x : Vector) (a : ℝ) : Prop :=
  (total x : ℝ) < 512000000000 * (1 - a)

def overPrice (x : Vector) := overPriceAt x (admission 3 x)

private theorem strict {u : ℕ} {a : ℝ} (hu : u ≤ 498871378112) (ha : a < 1 / 40) :
    (u : ℝ) < 512000000000 * (1 - a) := by
  have hu' : (u : ℝ) ≤ 498871378112 := by exact_mod_cast hu
  linarith only [hu', ha]

private theorem eitherPrice (A B : Prop) (u : ℕ) (a : ℝ)
    (test : ¬A → ¬B → u ≤ 498871378112) (h : a < 1 / 40) :
    (u : ℝ) < 512000000000 * (1 - a) ∨ A ∨ B := by
  by_cases h₁ : A
  · exact Or.inr (Or.inl h₁)
  by_cases h₃ : B
  · exact Or.inr (Or.inr h₃)
  exact Or.inl (strict (test h₁ h₃) h)

theorem covers (x : Vector) (a : ℝ) (h : a < 1 / 40) :
    overPriceAt x a ∨ first x ∨ third x :=
  eitherPrice (first x) (third x) (total x) a (two_bound x) h

def observe (Q : FreshDraw → Prop) (A : Vector → Prop) : DrawTest :=
  fun d b p => Q d ∧ A (b.output p)

theorem charge (f : Coefficients) (r : Query) (Q : FreshDraw → Prop) :
    earlyMass f r Q ≤
      drawMass f r (observe Q overPrice) + drawMass f r (observe Q (fun x => first x ∨ third x)) := by
  unfold earlyMass drawMass
  rw [← mean_add]
  apply mean_mono
  intro d
  rw [← mean_add]
  apply mean_mono
  intro p
  cases beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    have h := covers (b.output p) (admission 3 (b.output p))
    simp only [paid, flag, observe, missesThird, overPrice]
    split_ifs <;> norm_num <;> grind

def tailMass (f : Coefficients) (r : Query) (Q : FreshDraw → Prop) :=
  drawMass f r (observe Q (fun x => first x ∨ third x))

theorem third_on (f : Coefficients) (r : Query) (Q : FreshDraw → Prop)
    (price : drawMass f r (observe Q overPrice) ≤ 0.00049 / 2^136)
    (tail : earlyMass f r (fun d => ¬Q d) + tailMass f r Q ≤ 0.99151 / 2^136) :
    exceptional f r 3 ≤ 1 / 2^136 := by
  unfold tailMass at tail
  linarith only [fresh_partition f r Q, charge f r Q, price, tail]

theorem third_of_two (f : Coefficients) (r : Query)
    (price : drawMass f r (observe (fun _ => True) overPrice) ≤ 0.00049 / 2^136)
    (tail : tailMass f r (fun _ => True) ≤ 0.99151 / 2^136) :
    exceptional f r 3 ≤ 1 / 2^136 := by
  apply third_on f r _ price
  have h : earlyMass f r (fun _ => ¬True) = 0 := by
    have hz (d : FreshDraw) (p : Endpoint) :
        paid (fun b => flag (¬True ∧ missesThird b p)) (beforeOpening f r d) = 0 := by
      cases beforeOpening f r d <;> simp [paid, flag]
    simp only [earlyMass, drawMass, hz, mean, mul_zero, sum_const_zero]
  rw [h, zero_add]
  exact tail

theorem third_with_absence (f : Coefficients) (r : Query)
    (price : drawMass f r (observe (fun d => ¬noEarlySource f r d) overPrice) ≤ 0.00049 / 2^136)
    (zero : earlyMass f r (noEarlySource f r) ≤ 0.276 / 2^136)
    (tail : tailMass f r (fun d => ¬noEarlySource f r d) ≤ 0.71551 / 2^136) :
    exceptional f r 3 ≤ 1 / 2^136 := by
  apply third_on f r _ price
  simp only [not_not]
  exact (add_le_add zero tail).trans (by norm_num)

def witnesses (x : Vector) : ℝ :=
  (∑ j, flag (72000 < column x j)) +
  ∑ t ∈ (univ : Finset Index).powersetCard 3, flag (∀ j ∈ t, large x j)

private theorem hits (p : Index → Prop) [DecidablePred p] :
    ∑ j, flag (p j) = ((univ.filter p).card : ℝ) := by
  rw [← Finset.sum_boole]
  apply sum_congr rfl
  intro j _
  unfold flag
  split_ifs <;> rfl

theorem witness_count (x : Vector) :
    witnesses x = ((univ.filter (fun j => 72000 < column x j)).card : ℝ) +
      ((count x).choose 3 : ℝ) := by
  rw [witnesses, count, Counts.subset_count, hits (fun j => 72000 < column x j)]

theorem indicator_le (x : Vector) : flag (first x ∨ third x) ≤ witnesses x := by
  rw [witness_count]
  have h₁ : first x → 0 < (univ.filter (fun j => 72000 < column x j)).card := by
    rintro ⟨j, hj⟩
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have h₃ : third x → 0 < (count x).choose 3 := Nat.choose_pos
  unfold flag
  split
  · rename_i h
    have p : 1 ≤ (univ.filter (fun j => 72000 < column x j)).card + (count x).choose 3 := by
      rcases h with a | b
      · exact (h₁ a).trans_le (Nat.le_add_right _ _)
      · exact (h₃ b).trans_le (Nat.le_add_left _ _)
    exact_mod_cast p
  · positivity

theorem tail_le (f : Coefficients) (r : Query) (Q : FreshDraw → Prop) :
    tailMass f r Q ≤ drawTestMean f r (fun d _ _ => Q d) (fun _ b p => witnesses (b.output p)) := by
  unfold tailMass observe drawTestMean drawMass
  apply mean_mono
  intro d
  apply mean_mono
  intro p
  cases beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    by_cases h : Q d
    · simpa only [paid, h, true_and, ite_true] using indicator_le (b.output p)
    · simp [paid, h, flag]

end TwoTail
end AkitaOriginal.Stock
