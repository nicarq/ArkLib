import DrawLaw

open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

def nativeSupport (f : Coefficients) (g : ℕ) : Prop :=
  ∃ i < 2560 * 2048, block root (native f) g i ≠ 0

def noEarlySource (f : Coefficients) (r : Query) (d : FreshDraw) : Prop :=
  (∀ g < 1013, ¬nativeSupport f g) ∧
  (∀ i < 1024 * 256, field (openingEarly root (extend r) (native f) i) = 0) ∧
  ∃ m, trial (native f) d.2.2.1 = some m ∧
    ∀ i < 2560 * 2048, response root (native f) m i = 0

def missesThird (b : BeforeOpening) (p : Endpoint) : Prop :=
  admission 3 (b.output p) < 1 / 40

def earlyMass (f : Coefficients) (r : Query) (Q : FreshDraw → Prop) : ℝ :=
  drawMass f r fun d b p => Q d ∧ missesThird b p

theorem fresh_partition (f : Coefficients) (r : Query) (Q : FreshDraw → Prop) :
    0.992 * exceptional f r 3 ≤
      earlyMass f r Q + earlyMass f r (fun d => ¬Q d) := by
  apply (fresh_exceptional f r).trans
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
    by_cases h : Q d <;> simp [paid, h, missesThird, flag]

def drawTestMean (f : Coefficients) (r : Query) (A : DrawTest)
    (S : FreshDraw → BeforeOpening → Endpoint → ℝ) : ℝ :=
  mean fun d => mean fun p =>
    paid (fun b => if A d b p then S d b p else 0) (beforeOpening f r d)

theorem drawTestMean_lower (f : Coefficients) (r : Query) (A : DrawTest)
    (S : FreshDraw → BeforeOpening → Endpoint → ℝ) (c : ℝ)
    (h : ∀ d b, beforeOpening f r d = some b → ∀ p, A d b p → c ≤ S d b p) :
    c * drawMass f r A ≤ drawTestMean f r A S := by
  unfold drawMass drawTestMean
  rw [← mean_scale]
  apply mean_mono
  intro d
  rw [← mean_scale]
  apply mean_mono
  intro p
  cases he : beforeOpening f r d with
  | none => simp [paid]
  | some b =>
    by_cases ha : A d b p
    · simpa only [paid, flag, ite_eq_left ha, mul_one] using h d b he p ha
    · simp [paid, flag, ha]

def missOutside (Q : FreshDraw → Prop) (lost : DrawTest) : DrawTest :=
  fun d b p => Q d ∧ missesThird b p ∧ ¬lost d b p

theorem earlyMass_split (f : Coefficients) (r : Query)
    (Q : FreshDraw → Prop) (lost : DrawTest) :
    earlyMass f r Q ≤ drawMass f r (fun d b p => Q d ∧ lost d b p) +
      drawMass f r (missOutside Q lost) := by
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
    simp only [paid, flag, missOutside]
    split_ifs <;> norm_num <;> grind

private theorem join_prices {a b c z price limit debit t w : ℝ} (hw : 0 < w)
    (ht : 0 < t) (hr : debit + t ≤ w * limit)
    (h : c ≤ a + b) (ha : w * a ≤ debit)
    (hlt : price < 39 / 40) (hlower : 39 / 40 * b ≤ z)
    (hupper : t ≤ w * b → z ≤ price * b) :
    c ≤ limit := by
  have hb : w * b < t := by
    by_contra! hm
    have hp : 0 < b :=
      pos_of_mul_pos_right (ht.trans_le hm) hw.le
    exact not_lt.mpr (hlower.trans (hupper hm)) (mul_lt_mul_of_pos_right hlt hp)
  refine le_of_mul_le_mul_left ?_ hw
  apply (mul_le_mul_of_nonneg_left h hw.le).trans
  rw [mul_add]
  exact (add_le_add ha hb.le).trans hr

theorem earlyMass_of_price (f : Coefficients) (r : Query) (Q : FreshDraw → Prop)
    (lost : DrawTest) (S : FreshDraw → BeforeOpening → Endpoint → ℝ)
    (hbad : ∀ d b, beforeOpening f r d = some b → ∀ p,
      missOutside Q lost d b p → 39 / 40 ≤ S d b p)
    (price : ℝ) (hlt : price < 39 / 40)
    (hlost : (2 : ℝ) ^ 128 * drawMass f r (fun d b p => Q d ∧ lost d b p) ≤ 251 / 1000000)
    (hprice : 1 / 304 ≤ (2 : ℝ) ^ 128 * drawMass f r (missOutside Q lost) →
      drawTestMean f r (missOutside Q lost) S ≤
        price * drawMass f r (missOutside Q lost)) :
    earlyMass f r Q ≤ 0.907 / 2 ^ 136 := by
  exact join_prices (by norm_num) (by norm_num) (by norm_num) (earlyMass_split f r Q lost) hlost hlt
    (drawTestMean_lower f r (missOutside Q lost) S (39 / 40) hbad) hprice

theorem earlyMass_of_spectral_price (f : Coefficients) (r : Query) (Q : FreshDraw → Prop)
    (lost : DrawTest) (S : FreshDraw → BeforeOpening → Endpoint → ℝ)
    (hbad : ∀ d b, beforeOpening f r d = some b → ∀ p,
      missOutside Q lost d b p → 39 / 40 ≤ S d b p)
    (price : ℝ) (hlt : price < 39 / 40)
    (hlost : (2 : ℝ) ^ 128 * drawMass f r (fun d b p => Q d ∧ lost d b p) ≤ 21 / 100000)
    (hprice : 1 / 1152 ≤ (2 : ℝ) ^ 128 * drawMass f r (missOutside Q lost) →
      drawTestMean f r (missOutside Q lost) S ≤
        price * drawMass f r (missOutside Q lost)) :
    earlyMass f r Q ≤ 0.276 / 2 ^ 136 := by
  exact join_prices (by norm_num) (by norm_num) (by norm_num) (earlyMass_split f r Q lost) hlost hlt
    (drawTestMean_lower f r (missOutside Q lost) S (39 / 40) hbad) hprice

theorem third_of_activity (f : Coefficients) (r : Query)
    (hzero : earlyMass f r (noEarlySource f r) ≤ 0.907 / 2 ^ 136)
    (hpos : earlyMass f r (fun d => ¬noEarlySource f r d) ≤ 0.085 / 2 ^ 136) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  linarith only [hzero, hpos, fresh_partition f r (noEarlySource f r)]

end AkitaOriginal.Stock
