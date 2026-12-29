import TwoTailLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.ThirdFloor

def sites : Finset ℕ := {137,310,335,484,674,850,989,2352,2368,2480,2496,2559}

def input : Coefficients := fun i =>
  let k := i.val / 2048
  if k / 512 = 1022 ∧ (i.val % 128 < 64 ∨ i.val % 4 = 0) then
    ⟨(∑ s ∈ sites, if k % 512 = s / 5 then 4 * 128 ^ (s % 5) else 0) % modulus,
      Nat.mod_lt _ (by decide)⟩
  else ⟨0,by decide⟩

def query : Query := fun _ _ => ⟨0, by decide⟩

def columns : Finset TwoTail.Index := {6,9,30}

theorem exceeds (x : Vector) (h : ∀ j ∈ columns, 59900 < TwoTail.column x j) :
    TwoTail.third x := by
  have sub : columns ⊆ univ.filter (TwoTail.large x) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt ?_ (h j hj)⟩
    unfold TwoTail.cutoff
    split_ifs <;> norm_num
  exact le_trans (show 3 ≤ columns.card by decide) (card_le_card sub)

abbrev Sample := FreshDraw × Endpoint

def free : Finset ℕ :=
  {148,212,340,404,468,596,268,332,460,548,612,78,40,104,232}

def fill (u v : Tape) : Tape :=
  fun i => if i.val / 2048 ∈ free then v i else u i

def redraw (a : Sample) (v : Tape) : Sample :=
  ((fill a.1.1 v,a.1.2),a.2)

private def exchange : Sample × Tape ≃ Sample × Tape :=
  Function.Involutive.toPerm
    (fun p => (redraw p.1 p.2, fill p.2 p.1.1.1)) (by
      intro p
      have h (u v : Tape) : fill (fill u v) (fill v u) = u := by
        funext i
        unfold fill
        split <;> rfl
      simp [redraw,h])

theorem mean_redraw (F : Sample → ℝ) :
    mean F = mean (fun a => mean (fun v => F (redraw a v))) := by
  let : Nonempty Tape := ⟨fun _ => ⟨0,by decide⟩⟩
  have h := mean_reindex exchange (fun z => F z.1)
  rw [mean_prod_left, mean_prod_left (α := Sample) (β := Tape)] at h
  simp only [mean_const] at h
  exact h

def hit (a : Sample) : Prop :=
  ∃ b, beforeOpening input query a.1 = some b ∧
    ∀ j ∈ columns, 59900 < TwoTail.column (b.output a.2) j

private theorem compare (o : Option BeforeOpening) (p : Endpoint) :
    flag (∃ b, o = some b ∧ ∀ j ∈ columns, 59900 < TwoTail.column (b.output p) j) ≤
    paid (fun b => flag (True ∧ (TwoTail.first (b.output p) ∨ TwoTail.third (b.output p)))) o := by
  cases o with
  | none => simp [paid, flag]
  | some b =>
    simp only [paid, Option.some.injEq, exists_eq_left', true_and, flag]
    by_cases h : ∀ j ∈ columns, 59900 < TwoTail.column (b.output p) j
    · simp [exceeds _ h]
      split <;> simp
    simp only [h, ↓reduceIte]
    split <;> norm_num

def observed (a : Sample) := mean fun v => flag (hit (redraw a v))

theorem lower_test : mean observed ≤ TwoTail.tailMass input query (fun _ => True) := by
  unfold observed
  rw [← mean_redraw (fun a => flag (hit a)), mean_prod_left]
  unfold TwoTail.tailMass drawMass TwoTail.observe
  exact mean_mono fun d => mean_mono fun p => compare (beforeOpening input query d) p

theorem line (n : ℕ) : 23 - (n : ℝ) ≤ 2^22 * (1 / 2 ^ n : ℝ) := by
  by_cases h : n ≤ 22
  · interval_cases n <;> norm_num
  have h' : (23 : ℝ) ≤ n := by exact_mod_cast (show 23 ≤ n by omega)
  exact (sub_nonpos.mpr h').trans (by positivity)

private theorem avg_nn {α : Type} [Fintype α] {F : α → ℝ}
    (h : ∀ x, 0 ≤ F x) : 0 ≤ mean F :=
  sum_nonneg (fun x _ => mul_nonneg (by positivity) (h x))

private theorem arithmetic {x e g z : ℝ} (initial : 1 ≤ 2 ^ 88 * e)
    (keep : 0.995 * e ≤ g) (moment : z ≤ 167 * e)
    (localBound : 23 * g - 3 * e - 1 / 9 * z ≤ 2 ^ 22 * x) :
    1.25 / 2 ^ 110 ≤ x := by
  linarith only [initial,keep,moment,localBound]

def total := TwoTail.tailMass input query (fun _ => True)

theorem lower_of_fibers
    (E G : Sample → Prop) (Z : Sample → ℝ) (n : Sample → ℕ)
    (prefixMass : 1 ≤ 2^88 * mean (fun a => flag (E a)))
    (kept : 0.995 * mean (fun a => flag (E a)) ≤
      mean (fun a => flag (E a ∧ G a)))
    (moment : mean (fun a => flag (E a) * Z a) ≤
      167 * mean (fun a => flag (E a)))
    (nonneg : ∀ a, 0 ≤ Z a)
    (grid : ∀ a, E a → G a → 1 / 2 ^ n a ≤ observed a)
    (cost : ∀ a, E a → G a → (n a : ℝ) ≤ 3 + Z a / 9) :
    1.25 / 2 ^ 110 ≤ total := by
  have hn (a : Sample) : 0 ≤ observed a := by
    exact avg_nn (F := fun v => flag (hit (redraw a v))) (fun _ => by unfold flag; split <;> simp)
  have localBound (a : Sample) :
      23 * flag (E a ∧ G a) - 3 * flag (E a) - 1/9 * (flag (E a) * Z a) ≤
        2^22 * observed a := by
    by_cases he : E a
    · by_cases hg : G a
      · simp only [flag, he, hg, and_self, ↓reduceIte, mul_one, one_mul]
        have h := (line (n a)).trans
          (mul_le_mul_of_nonneg_left (grid a he hg) (by positivity))
        linarith only [h, cost a he hg]
      simp only [flag, he, hg, and_false, ↓reduceIte, mul_one, one_mul, mul_zero]
      linarith only [nonneg a, hn a]
    simp only [flag, he, false_and, ↓reduceIte, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) (hn a)
  have h := mean_mono localBound
  rw [mean_sub, mean_sub, mean_scale, mean_scale, mean_scale, mean_scale] at h
  have t := arithmetic (x := mean observed) prefixMass kept moment h
  exact t.trans (show mean observed ≤ total from lower_test)

end AkitaOriginal.Stock.ThirdFloor
