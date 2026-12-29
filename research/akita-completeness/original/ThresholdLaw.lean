import ActivityLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Threshold

structure Row where
  ordinary : ℕ
  structural : ℕ
  base : ℕ
  extra : ℕ

structure Columns (m : ℕ) where
  energy : Fin m → ℕ
  structural : Fin m → Prop
  spectralFailure : Fin m → Prop
  price : Fin m → ℕ

variable {m : ℕ}

def Columns.above (x : Columns m) (a : Row) (j : Fin m) : Prop :=
  (if x.structural j then a.structural else a.ordinary) < x.energy j

def Columns.count (x : Columns m) (a : Row) :=
  (univ.filter (x.above a)).card

def Columns.failure (x : Columns m) (j : Fin m) : Prop :=
  ¬x.structural j ∧ x.spectralFailure j

def Columns.failures (x : Columns m) :=
  (univ.filter x.failure).card

def Columns.capped (x : Columns m) (a : Row) : Prop :=
  ∀ j, ¬x.above a j → x.price j ≤ a.base + if x.failure j then a.extra else 0

def Row.rise (a b : Row) := a.base + a.extra - (b.base + b.extra)

private theorem type_bound (x : Columns m) (a b c : Row)
    (hab : b.extra ≤ a.extra) (hbc : c.extra ≤ b.extra)
    (ha : x.capped a) (hb : x.capped b) (hc : x.capped c)
    (h₁ : x.count a ≤ 0) (h₂ : x.count b ≤ 1) (h₃ : x.count c ≤ 2) :
    ∑ j, x.price j ≤ m * c.base + x.failures * c.extra + 2 * b.rise c + a.rise b := by
  have htop : ∀ j, ¬x.above a j := by
    intro j hj
    have hp : 0 < x.count a := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    omega
  calc
    _ ≤ ∑ j, (c.base + (if x.failure j then c.extra else 0) +
        (if x.above c j then b.rise c else 0) +
        (if x.above b j then a.rise b else 0)) := by
      apply sum_le_sum
      intro j _
      have h := ha j (htop j)
      have k := hb j
      have l := hc j
      unfold Row.rise
      split_ifs at * <;> grind
    _ = m * c.base + x.failures * c.extra + x.count c * b.rise c +
        x.count b * a.rise b := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
        card_univ, Fintype.card_fin, Columns.failures, Columns.count]
    _ ≤ _ := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₃) _)
        ((Nat.mul_le_mul_right _ h₂).trans_eq (one_mul _))

def nine₁ : Row := ⟨63400, 60900, 2962882115, 1152298151⟩
def nine₂ : Row := ⟨58250, 55900, 1404328484, 606127112⟩
def nine₃ : Row := ⟨54650, 52400, 769284264, 364636703⟩
def ten₁ : Row := ⟨69050, 66350, 5947329474, 2117316167⟩
def ten₂ : Row := ⟨63550, 61050, 3019693207, 1174650264⟩
def ten₃ : Row := ⟨59750, 57350, 1760957756, 744175091⟩

structure Report where
  nine : Columns 432
  ten : Columns 80

def Report.valid (x : Report) : Prop :=
  x.nine.capped nine₁ ∧ x.nine.capped nine₂ ∧ x.nine.capped nine₃ ∧
  x.ten.capped ten₁ ∧ x.ten.capped ten₂ ∧ x.ten.capped ten₃ ∧
  x.nine.failures + x.ten.failures ≤ 28 ∧ x.ten.failures ≤ 12

def Report.average (x : Report) : ℝ :=
  ((∑ j, x.nine.price j) + (∑ j, x.ten.price j) : ℕ) / (512 * 10 ^ 9 : ℝ)

theorem six_bound (x : Report) (hv : x.valid)
    (ha : x.nine.count nine₁ ≤ 0) (hb : x.nine.count nine₂ ≤ 1)
    (hc : x.nine.count nine₃ ≤ 2) (hd : x.ten.count ten₁ ≤ 0)
    (he : x.ten.count ten₂ ≤ 1) (hf : x.ten.count ten₃ ≤ 2) :
    x.average ≤ 249539114107 / 256000000000 := by
  obtain ⟨a, b, c, d, e, f, total, ten⟩ := hv
  have h₉ := type_bound _ _ _ _ (by decide) (by decide) a b c ha hb hc
  have h₁₀ := type_bound _ _ _ _ (by decide) (by decide) d e f hd he hf
  norm_num [Row.rise, nine₁, nine₂, nine₃, ten₁, ten₂, ten₃] at h₉ h₁₀
  have h : (∑ j, x.nine.price j) + (∑ j, x.ten.price j) ≤ 499078228214 := by omega
  unfold Report.average
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans
  norm_num

def activeMass (f : Coefficients) (r : Query) (E : DrawTest) : ℝ :=
  drawMass f r fun d b p => ¬noEarlySource f r d ∧ E d b p

private theorem active_union {f : Coefficients} {r : Query} {A B : DrawTest}
    {a b : ℝ} (ha : activeMass f r A ≤ a) (hb : activeMass f r B ≤ b) :
    activeMass f r (fun d u p => A d u p ∨ B d u p) ≤ a + b := by
  refine le_trans ?_ (add_le_add ha hb)
  unfold activeMass drawMass
  rw [← mean_add]
  apply mean_mono
  intro d
  rw [← mean_add]
  apply mean_mono
  intro p
  cases beforeOpening f r d with
  | none => simp [paid]
  | some u =>
    simp only [paid, flag]
    split_ifs <;> norm_num
    grind

private theorem active_cover (f : Coefficients) (r : Query) (A : DrawTest)
    (h : ∀ d b, beforeOpening f r d = some b → ∀ p, ¬noEarlySource f r d →
      ¬A d b p → ¬missesThird b p) :
    earlyMass f r (fun d => ¬noEarlySource f r d) ≤ activeMass f r A := by
  unfold earlyMass activeMass drawMass
  apply mean_mono
  intro d
  apply mean_mono
  intro p
  cases he : beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    have ht := h d b he p
    simp only [paid, flag]
    split_ifs <;> norm_num
    grind

abbrev Reading := FreshDraw → BeforeOpening → Endpoint → Report

def tail (X : Reading) (select : Report → Columns m) (a : Row) (k : ℕ) : DrawTest :=
  fun d b p => k ≤ (select (X d b p)).count a

private theorem admission_floor (a z : ℝ)
    (hp : 1 - a ≤ z) (hb : z ≤ 249539114107 / 256000000000) : ¬a < 1 / 40 := by
  intro h
  linarith only [h, hp, hb]

private theorem covers (x : Report) (u : BeforeOpening) (p : Endpoint)
    (E : Prop)
    (pointwise : ¬E → x.valid ∧ 1 - admission 3 (u.output p) ≤ x.average) :
    ¬(E ∨ 1 ≤ x.nine.count nine₁ ∨ 2 ≤ x.nine.count nine₂ ∨ 3 ≤ x.nine.count nine₃ ∨
      1 ≤ x.ten.count ten₁ ∨ 2 ≤ x.ten.count ten₂ ∨ 3 ≤ x.ten.count ten₃) → ¬missesThird u p := by
  intro hbad
  push Not at hbad
  obtain ⟨hE, ha, hb, hc, hd, he, hg⟩ := hbad
  obtain ⟨hv, hprice⟩ := pointwise hE
  have hbound := six_bound _ hv (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    (Nat.le_of_lt_succ hc) (Nat.le_of_lt_succ hd) (Nat.le_of_lt_succ he)
    (Nat.le_of_lt_succ hg)
  exact admission_floor (admission 3 (u.output p)) x.average hprice hbound

theorem third_of_six (f : Coefficients) (r : Query) (X : Reading) (E : DrawTest)
    (zero : earlyMass f r (noEarlySource f r) ≤ 0.907 / 2 ^ 136)
    (spectral : activeMass f r E ≤ 0.00755 / 2 ^ 136)
    (h₉₁ : activeMass f r (tail X Report.nine nine₁ 1) ≤ 1 / (80 * 2 ^ 136))
    (h₉₂ : activeMass f r (tail X Report.nine nine₂ 2) ≤ 1 / (80 * 2 ^ 136))
    (h₉₃ : activeMass f r (tail X Report.nine nine₃ 3) ≤ 1 / (80 * 2 ^ 136))
    (h₁₀₁ : activeMass f r (tail X Report.ten ten₁ 1) ≤ 1 / (80 * 2 ^ 136))
    (h₁₀₂ : activeMass f r (tail X Report.ten ten₂ 2) ≤ 1 / (80 * 2 ^ 136))
    (h₁₀₃ : activeMass f r (tail X Report.ten ten₃ 3) ≤ 1 / (80 * 2 ^ 136))
    (pointwise : ∀ w u, beforeOpening f r w = some u → ∀ p,
      ¬noEarlySource f r w → ¬E w u p →
      (X w u p).valid ∧ 1 - admission 3 (u.output p) ≤ (X w u p).average) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_of_activity f r zero
  have h := active_union spectral (active_union h₉₁ (active_union h₉₂
    (active_union h₉₃ (active_union h₁₀₁ (active_union h₁₀₂ h₁₀₃)))))
  refine le_trans ?_ (h.trans (by norm_num))
  apply active_cover
  intro w u hw p hp
  exact covers (X w u p) u p (E w u p) (pointwise w u hw p hp)

def unpaid (E G : DrawTest) (A : DrawTest) : DrawTest :=
  fun d b p => ¬E d b p ∧ ¬G d b p ∧ A d b p

def residual (f : Coefficients) (r : Query) (X : Reading) (E G : DrawTest) : ℝ :=
  let cost := fun A => activeMass f r (unpaid E G A)
  cost (tail X Report.nine nine₁ 1) + (cost (tail X Report.nine nine₂ 2) +
    (cost (tail X Report.nine nine₃ 3) + (cost (tail X Report.ten ten₁ 1) +
      (cost (tail X Report.ten ten₂ 2) + cost (tail X Report.ten ten₃ 3)))))

theorem absent_zero (f : Coefficients) (r : Query)
    (occupied : ∃ g < 1013, nativeSupport f g) :
    earlyMass f r (noEarlySource f r) = 0 := by
  obtain ⟨g, hg, hs⟩ := occupied
  have hempty (d : FreshDraw) : ¬noEarlySource f r d := fun h => h.1 g hg hs
  have hz (d : FreshDraw) (p : Endpoint) :
      paid (fun b => flag (noEarlySource f r d ∧ missesThird b p)) (beforeOpening f r d) = 0 := by
    cases beforeOpening f r d <;> simp [paid, hempty, flag]
  simp only [earlyMass, drawMass, hz, mean, mul_zero, sum_const_zero]

def certified (f : Coefficients) (r : Query) (X : Reading) (E G : DrawTest) : Prop :=
  ∀ d b, beforeOpening f r d = some b → ∀ p,
    ¬noEarlySource f r d → ¬E d b p →
    (G d b p → ¬missesThird b p) ∧
    (¬G d b p → (X d b p).valid ∧ 1 - admission 3 (b.output p) ≤ (X d b p).average)

theorem third_on_residual (f : Coefficients) (r : Query) (X : Reading) (E G : DrawTest)
    (price : certified f r X E G)
    (budget : earlyMass f r (noEarlySource f r) + (activeMass f r E + residual f r X E G)
      ≤ 0.992 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  have cost (A : DrawTest) : activeMass f r (unpaid E G A) ≤ activeMass f r (unpaid E G A) :=
    le_rfl
  have h := active_union (le_refl (activeMass f r E)) (active_union
    (cost (tail X Report.nine nine₁ 1)) (active_union (cost (tail X Report.nine nine₂ 2))
    (active_union (cost (tail X Report.nine nine₃ 3)) (active_union
    (cost (tail X Report.ten ten₁ 1)) (active_union (cost (tail X Report.ten ten₂ 2))
    (cost (tail X Report.ten ten₃ 3)))))))
  have act : earlyMass f r (fun d => ¬noEarlySource f r d) ≤
      activeMass f r E + residual f r X E G := by
    refine le_trans ?_ h
    apply active_cover
    intro d b hd p hp hfree
    have he := (not_or.mp hfree).1
    obtain ⟨hg, hx⟩ := price d b hd p hp he
    by_cases g : G d b p
    · exact hg g
    apply covers (X d b p) b p False (fun _ => hx g)
    simpa only [unpaid, tail, he, g, not_false_eq_true, true_and, false_or] using hfree
  linarith only [fresh_partition f r (noEarlySource f r), act, budget]

theorem third_of_occupied (f : Coefficients) (r : Query) (X : Reading) (E G : DrawTest)
    (occupied : ∃ g < 1013, nativeSupport f g)
    (price : certified f r X E G)
    (exclusion : activeMass f r E ≤ 0.00795 / 2 ^ 136)
    (remaining : residual f r X E G ≤ 0.98405 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_on_residual f r X E G price
  rw [absent_zero f r occupied, zero_add]
  exact (add_le_add exclusion remaining).trans (by norm_num)

theorem third_with_absence (f : Coefficients) (r : Query) (X : Reading) (E G : DrawTest)
    (price : certified f r X E G)
    (zero : earlyMass f r (noEarlySource f r) ≤ 0.276 / 2 ^ 136)
    (exclusion : activeMass f r E ≤ 0.00795 / 2 ^ 136)
    (remaining : residual f r X E G ≤ 0.70805 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_on_residual f r X E G price
  exact (add_le_add zero (add_le_add exclusion remaining)).trans (by norm_num)

end AkitaOriginal.Stock.Threshold
