import EarlyStock

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_reindex (e : α ≃ β) (F : β → ℝ) :
    mean F = mean (fun a => F (e a)) := by
  unfold mean
  rw [Fintype.card_congr e]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem mean_prod_left (F : α × β → ℝ) :
    mean F = mean fun a => mean fun b => F (a,b) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Finset.mul_sum,
    ← mul_assoc, mul_comm (Fintype.card β : ℝ)⁻¹ (Fintype.card α : ℝ)⁻¹]

def paid {X : Type} (F : X → ℝ) (v : Option X) : ℝ :=
  match v with
  | some x => F x
  | none => 0

def retryWeight (n : ℕ) (p : ℝ) := ∑ j ∈ range n, (1 - p) ^ j

theorem retryWeight_mul (n : ℕ) (p : ℝ) :
    retryWeight n p * p = 1 - (1 - p) ^ n := by
  unfold retryWeight
  have h := geom_sum_mul (1 - p) n
  rw [sub_right_comm, sub_self, zero_sub, mul_neg] at h
  exact neg_inj.mp (h.trans (neg_sub _ _).symm)

theorem first_paid (h n : ℕ) (x : Vector) (F : Mask → ℝ) :
    mean (fun a : Fin n → Attempt h => paid F (first x a)) =
      retryWeight n (admission h x) * mean (fun a : Attempt h => paid F (trial x a)) := by
  induction n with
  | zero => simp [first, paid, retryWeight, mean_const]
  | succ n ih =>
    have step (a : Attempt h) (b : Fin n → Attempt h) :
        paid F (first x (Fin.cons (α := fun _ => Attempt h) a b)) =
          paid F (trial x a) +
            (1 - (if trial x a = none then 0 else 1)) * paid F (first x b) := by
      rw [first, List.ofFn_succ, Fin.cons_zero, List.findSome?_cons]
      simp only [Fin.cons_succ]
      cases ht : trial x a <;> simp [paid, first]
    rw [mean_reindex (Fin.consEquiv (n := n) fun _ => Attempt h), mean_prod_left]
    change mean (fun a : Attempt h => mean fun b : Fin n → Attempt h =>
      paid F (first x (Fin.cons (α := fun _ => Attempt h) a b))) = _
    simp_rw [step, mean_add, mean_const, mean_scale, ih]
    have shift (p : ℝ) :
        retryWeight (n + 1) p = 1 + (1 - p) * retryWeight n p := by
      rw [retryWeight, sum_range_succ', retryWeight, mul_sum, pow_zero, add_comm]
      simp only [pow_succ']
    rw [shift, show (fun a : Attempt h => (1 - (if trial x a = none then 0 else 1)) *
        (retryWeight n (admission h x) * mean (fun t : Attempt h => paid F (trial x t)))) =
        fun a => (retryWeight n (admission h x) * mean (fun t : Attempt h => paid F (trial x t))) *
          (1 - (if trial x a = none then 0 else 1)) from funext fun _ => mul_comm _ _,
      mean_scale, mean_sub, mean_const]
    unfold admission
    ring

abbrev Table (h : Fin 7) := Fin 4096 → Attempt h.val

def replaceTable (ω : Coins) (h : Fin 7) (a : Table h) : Coins :=
  (ω.1, ω.2.1, Function.update ω.2.2 h a)

private def exchangeTable (h : Fin 7) : Coins × Table h ≃ Coins × Table h :=
  Function.Involutive.toPerm
    (fun z => (replaceTable z.1 h z.2, z.1.2.2 h)) (by
      intro z
      simp [replaceTable, Function.update_idem])

theorem mean_replaceTable (h : Fin 7) (F : Coins → ℝ) :
    mean F = mean fun ω => mean fun a : Table h => F (replaceTable ω h a) := by
  have H := mean_reindex (exchangeTable h) (fun z => F z.1)
  rw [mean_prod_left, mean_prod_left (α := Coins) (β := Table h)] at H
  simp only [mean_const] at H
  exact H

theorem reached_replaceTable (f : Coefficients) (r : Query) (ω : Coins)
    (h : Fin 7) (a : Table h) {n : ℕ} (hn : n ≤ h.val) :
    reached f r (replaceTable ω h a) n = reached f r ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reached, reached, ih (by omega)]
    have hb : n < 6 := by omega
    have hi : (⟨n, Nat.lt_succ_of_lt hb⟩ : Fin 7) ≠ h := by
      intro e
      have he : n = h.val := congrArg Fin.val e
      omega
    simp only [dite_eq_left hb, replaceTable, Function.update_of_ne hi]


abbrev OutputTest := Tape → Points → Vector → ℝ

def outputMean (f : Coefficients) (r : Query) (n : ℕ) (G : OutputTest) : ℝ :=
  mean fun ω : Coins => paid (G ω.1 ω.2.1) (reached f r ω n)

def freshStep (r : Query) (n : ℕ) (G : OutputTest) : OutputTest := fun u p x =>
  mean fun a : Attempt n => paid (fun m => G u p (next u (level n) (point r p n) x m))
    (trial x a)

theorem outputMean_step (f : Coefficients) (r : Query) (h : Fin 7) (hh : h.val < 6)
    (G : OutputTest) :
    outputMean f r (h.val + 1) G = outputMean f r h.val
      (fun u p x => retryWeight 4096 (admission h.val x) * freshStep r h.val G u p x) := by
  unfold outputMean
  rw [mean_replaceTable h]
  refine congrArg (@mean Coins _) ?_
  funext ω
  simp only [reached, reached_replaceTable f r ω h _ (le_refl _), dite_eq_left hh]
  cases he : reached f r ω h.val with
  | none => simp [paid, mean_const]
  | some x =>
    have e (a : Table h) : (replaceTable ω h a).2.2 h = a := Function.update_self _ _ _
    simp only [e, Option.bind_eq_bind, Option.bind_some]
    refine Eq.trans ?_ (first_paid h.val 4096 x
      (fun m => G ω.1 ω.2.1 (next ω.1 (level h.val) (point r ω.2.1 h.val) x m)))
    refine congrArg (@mean (Table h) _) ?_
    funext a
    cases first x a <;> simp [paid, replaceTable]

def PositiveTest (G : OutputTest) : Prop := ∀ u p x, 0 ≤ G u p x

theorem PositiveTest.fresh {G : OutputTest} (hg : PositiveTest G) (r : Query) (n : ℕ) :
    PositiveTest (freshStep r n G) := by
  intro u p x
  rw [freshStep, ← mean_const (α := Attempt n) (0 : ℝ)]
  refine mean_mono fun a => ?_
  cases trial x a with
  | none => exact le_rfl
  | some m => exact hg _ _ _

theorem retryWeight_floor {p a : ℝ} (n : ℕ) (hu : p ≤ 1) (hl : a ≤ p) :
    retryWeight n p * a ≤ 1 := by
  have hn : 0 ≤ 1 - p := sub_nonneg.mpr hu
  have hw : 0 ≤ retryWeight n p := sum_nonneg fun _ _ => by positivity
  exact (mul_le_mul_of_nonneg_left hl hw).trans
    ((retryWeight_mul n p).le.trans (sub_le_self _ (pow_nonneg hn _)))

theorem early_output (f : Coefficients) (r : Query) (h : Fin 7) (hh : h.val ≤ 2)
    (G : OutputTest) (hg : PositiveTest G) :
    (1 - earlyFailure h.val) * outputMean f r (h.val + 1) G ≤
      outputMean f r h.val (freshStep r h.val G) := by
  rw [outputMean_step f r h (by omega)]
  unfold outputMean
  rw [← mean_scale]
  refine mean_mono fun ω => ?_
  have hp := early_score f r ω h hh
  unfold score at hp
  cases he : reached f r ω h.val with
  | none => simp [paid]
  | some x =>
    rw [he] at hp
    have hw := retryWeight_floor 4096 (admission_bounds h.val x).2 hp
    simp only [paid]
    rw [← mul_assoc, mul_comm (1 - earlyFailure _)]
    exact mul_le_of_le_one_left (hg.fresh r h.val _ _ _) hw

def firstThree (f : Coefficients) (r : Query) (G : OutputTest) : ℝ :=
  outputMean f r 0 (freshStep r 0 (freshStep r 1 (freshStep r 2 G)))

theorem third_output (f : Coefficients) (r : Query) (G : OutputTest) (hg : PositiveTest G) :
    0.992 * outputMean f r 3 G ≤ firstThree f r G := by
  have h2 : (1 - 0.0047198061) * outputMean f r 3 G ≤ outputMean f r 2 (freshStep r 2 G) :=
    early_output f r 2 (by decide) G hg
  have h1 : (1 - 0.000000001500) * outputMean f r 2 (freshStep r 2 G) ≤
      outputMean f r 1 (freshStep r 1 (freshStep r 2 G)) :=
    early_output f r 1 (by decide) _ (hg.fresh r 2)
  have h0 : (1 - 0.003279282600) * outputMean f r 1 (freshStep r 1 (freshStep r 2 G)) ≤
      firstThree f r G := early_output f r 0 (by decide) _ ((hg.fresh r 2).fresh r 1)
  have hp : 0 ≤ outputMean f r 3 G := by
    rw [outputMean, ← mean_const (α := Coins) (0 : ℝ)]
    refine mean_mono fun ω => ?_
    cases reached f r ω 3 with
    | none => exact le_rfl
    | some x => exact hg _ _ _
  linarith only [hp, h2, h1, h0]

def outsideTest (P : Vector → Prop) : OutputTest := fun _ _ x => if P x then 0 else 1

def insideFailure (P : Vector → Prop) : OutputTest := fun _ _ x =>
  if P x ∧ admission 3 x < 1 / 40 then 1 else 0

theorem third_split (f : Coefficients) (r : Query) (P : Vector → Prop) :
    exceptional f r 3 ≤
      outputMean f r 3 (insideFailure P) + outputMean f r 3 (outsideTest P) := by
  unfold exceptional score outputMean
  rw [← mean_add]
  refine mean_mono fun ω => ?_
  rw [show (3 : Fin 7).val = 3 from rfl]
  cases reached f r ω 3 with
  | none => norm_num [paid]
  | some x =>
    by_cases h : P x <;> simp [insideFailure, outsideTest, paid, h]
    split <;> simp

theorem third_of_fresh_output (f : Coefficients) (r : Query) (P : Vector → Prop)
    (covered : outputMean f r 3 (insideFailure P) ≤ 1 / 2 ^ 143)
    (residual : firstThree f r (outsideTest P) ≤ 0.98425 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have hp : PositiveTest (outsideTest P) := by
    intro u p x
    unfold outsideTest
    split <;> simp
  have h := (third_output f r _ hp).trans residual
  apply (third_split f r P).trans
  linarith only [covered, h]

abbrev OutputInvariant := Tape → Points → Vector → Prop

def escaped (I : OutputInvariant) : OutputTest :=
  fun u p x => if I u p x then 0 else 1

def exitOnDraw (r : Query) (n : ℕ) (I J : OutputInvariant) : OutputTest :=
  fun u p x => if I u p x then freshStep r n (escaped J) u p x else 0

theorem freshStep_escape_le (r : Query) (n : ℕ) (I : OutputInvariant) (u : Tape)
    (p : Points) (x : Vector) :
    freshStep r n (escaped I) u p x ≤ admission n x := by
  refine mean_mono fun a => ?_
  cases trial x a with
  | none => simp [paid]
  | some m =>
    simp only [paid, escaped, Option.some_ne_none, ↓reduceIte]
    split <;> simp

theorem escaped_positive (I : OutputInvariant) : PositiveTest (escaped I) := by
  intro u p x
  unfold escaped
  split <;> simp

theorem retryWeight_nonneg (n : ℕ) {p : ℝ} (hu : p ≤ 1) :
    0 ≤ retryWeight n p :=
  sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hu) _

theorem propagate (f : Coefficients) (r : Query) (h : Fin 7) (hh : h.val < 6)
    (I J : OutputInvariant) {a : ℝ} (ha : 0 ≤ a)
    (floor : ∀ (ω : Coins) x, reached f r ω h.val = some x → I ω.1 ω.2.1 x →
      a ≤ admission h.val x) :
    a * outputMean f r (h.val + 1) (escaped J) ≤
      a * outputMean f r h.val (escaped I) + outputMean f r h.val (exitOnDraw r h.val I J) := by
  rw [outputMean_step f r h hh]
  unfold outputMean
  rw [← mean_scale, ← mean_scale, ← mean_add]
  refine mean_mono fun ω => ?_
  cases he : reached f r ω h.val with
  | none => simp [paid]
  | some x =>
    have hu := (admission_bounds h.val x).2
    have hp := (escaped_positive J).fresh r h.val ω.1 ω.2.1 x
    by_cases hi : I ω.1 ω.2.1 x
    · have hw := retryWeight_floor 4096 hu (floor ω x he hi)
      simp only [paid, exitOnDraw, escaped, hi, ↓reduceIte, mul_zero, zero_add]
      rw [← mul_assoc, mul_comm a]
      exact mul_le_of_le_one_left hp hw
    · have hn := retryWeight_nonneg 4096 hu
      have hr := mul_le_mul_of_nonneg_left (freshStep_escape_le r h.val J ω.1 ω.2.1 x) hn
      simp only [paid, exitOnDraw, escaped, hi, ↓reduceIte, mul_one, add_zero]
      exact mul_le_of_le_one_right ha (hr.trans (retryWeight_floor 4096 hu le_rfl))

theorem fresh_integral (f : Coefficients) (r : Query) (G : OutputTest) :
    firstThree f r G = mean (fun u : Tape => mean fun p : Points =>
      freshStep r 0 (freshStep r 1 (freshStep r 2 G)) u p (native f)) := by
  unfold firstThree outputMean
  rw [mean_prod_left]
  refine congrArg (@mean Tape _) ?_
  funext u
  rw [mean_prod_left]
  simp only [reached, paid, mean_const]

theorem last_draw_test (f : Coefficients) (r : Query) (P : Vector → Prop)
    (covered : outputMean f r 3 (insideFailure P) ≤ 1 / 2 ^ 143)
    (residual : outputMean f r 2 (freshStep r 2 (outsideTest P)) ≤ 0.9875 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have hp : PositiveTest (outsideTest P) := by
    intro u p x
    unfold outsideTest
    split <;> simp
  have h : (1 - 0.0047198061) * outputMean f r 3 (outsideTest P) ≤ 0.9875 / 2 ^ 136 :=
    le_trans (early_output f r 2 (by decide) _ hp) residual
  apply (third_split f r P).trans
  linarith only [covered, h]

end AkitaOriginal.Stock
