import RetainedBudget
import Mathlib.Order.Interval.Finset.Fin

open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock.Retained

private def mass {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  mean fun x => if p x then 1 else 0

private theorem window {α : Type} [Fintype α] [Nonempty α] {n : ℕ}
    (s : Finset (Fin n)) (p : α → Prop) :
    mass (fun x : Fin n → α => ∀ i ∈ s, p (x i)) = mass p ^ s.card := by
  let F (i : Fin n) (x : α) : ℝ := if i ∈ s then (if p x then 1 else 0) else 1
  have e : (mean fun x : Fin n → α => ∏ i, F i (x i)) = ∏ i, mean (F i) := by
    have h := Fintype.prod_sum (κ := fun _ : Fin n => α)
      (fun i x => (Fintype.card α : ℝ)⁻¹ * F i x)
    simpa only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h.symm
  have u (x : Fin n → α) : (∏ i, F i (x i)) = if ∀ i ∈ s, p (x i) then 1 else 0 := by
    simp only [F, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_boole]
    split_ifs <;> rfl
  have v (i : Fin n) : mean (F i) = if i ∈ s then mass p else 1 := by
    by_cases h : i ∈ s <;> simp [F,h,mass,mean_const]
  simp_rw [u, v] at e
  rw [← show (∏ _i ∈ s, mass p) = mass p ^ s.card from prod_const _,
    ← univ_inter s, ← filter_mem_eq_inter, prod_filter, ← e]
  unfold mass
  refine congrArg (@mean (Fin n → α) _) ?_
  funext x
  simp only [filter_mem_eq_inter, univ_inter]

private theorem independent {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty γ] (p : α → Prop) (q : β → Prop) :
    mass (fun x : α × β × γ => p x.1 ∧ q x.2.1) = mass p * mass q := by
  unfold mass
  rw [mean_prod_left, mul_comm, ← mean_scale]
  refine congrArg (@mean α _) ?_
  funext u
  rw [mean_prod_left, mul_comm, ← mean_scale]
  refine congrArg (@mean β _) ?_
  funext v
  split_ifs <;> simp_all [mean_const]

private def zeroWord (x : Word) : Prop := x.val = 0

private def pinned : Finset (Fin 5242880) :=
  Iio ⟨655360, by decide⟩ ∪ Ico ⟨786432, by decide⟩ ⟨1310720, by decide⟩

private theorem pinned_card : pinned.card = 1179648 := by
  unfold pinned
  rw [card_union_of_disjoint, Fin.card_Iio, Fin.card_Ico]
  · rfl
  · refine disjoint_left.mpr fun i hi hj => ?_
    exact (not_lt_of_ge (mem_Ico.mp hj).1) (lt_trans (mem_Iio.mp hi) (by decide))

private def zeroPinned (u : Tape) : Prop := ∀ i ∈ pinned, zeroWord (u i)

private def select (p : Points) : Prop :=
  ∀ i ∈ ({1} : Finset (Fin 5)), ∀ j ∈ Ico (5 : Fin 26) 15, ∀ k ∈ univ, zeroWord (p i j k)

private def good (ω : Coins) : Prop := zeroPinned ω.1 ∧ select ω.2.1

private theorem setup_mass : mass good = ((modulus : ℝ)⁻¹)^1179688 := by
  let : Nonempty Word := ⟨⟨0, by decide⟩⟩
  have atom : mass zeroWord = (modulus : ℝ)⁻¹ := by
    have hz (x : Word) : zeroWord x ↔ x = ⟨0, by decide⟩ := by
      rw [Fin.ext_iff]
      rfl
    simp [mass, mean, hz, mul_ite]
  have h : mass good = mass zeroPinned * mass select :=
    independent (γ := Proposals) zeroPinned select
  let ext (x : Fin 4 → Word) : Prop := ∀ k ∈ univ, zeroWord (x k)
  let slotZero (x : Fin 26 → Fin 4 → Word) : Prop := ∀ j ∈ Ico (5 : Fin 26) 15, ext (x j)
  rw [h]
  unfold zeroPinned
  change _ * mass (fun p : Points => ∀ i ∈ ({1} : Finset (Fin 5)), slotZero (p i)) = _
  rw [window,window _ slotZero,card_singleton,pow_one]
  unfold slotZero
  rw [window _ ext]
  unfold ext
  rw [window _ zeroWord,atom,pinned_card,Fin.card_Ico,
    card_univ,Fintype.card_fin,← pow_mul,← pow_add]
  rfl

private def reject : OutputTest := fun _ _ x => 1 - admission 3 x

private theorem transfer_at (f : Coefficients) (r : Query) (region : Coins → Prop)
    (m : ℝ) (hm : mass region = m) (cost save : ℝ)
    (budget : ∀ w : ℝ, w * (1 - 47198061 / 10^10) ≤ 1 → 0 ≤ w → w * cost ≤ 1 - save)
    (hs : save ≤ 1)
    (G : OutputTest) (hu : UnitCost G) (hle : ∀ u p x, G u p x ≤ reject u p x)
    (price : ∀ ω x, reached f r ω 2 = some x → region ω →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ cost) :
    outputMean f r 3 G ≤ 1 - save * m := by
  have step : outputMean f r 3 G = outputMean f r 2 (full r 2 G) :=
    outputMean_step f r 2 (by decide) G
  rw [← hm, step]
  unfold outputMean mass
  rw [← mean_scale, ← mean_const (α := Coins) 1, ← mean_sub]
  refine mean_mono fun ω => ?_
  simp only [mean_const]
  cases he : reached f r ω 2 with
  | none => simp only [paid]; split <;> norm_num; linarith
  | some x =>
    simp only [paid]
    split
    · rename_i h
      obtain ⟨z,m,_,hx⟩ := reached_step (n := 1) he
      obtain ⟨y,hy,ey⟩ := second_digits ω.1 (point r ω.2.1 1) z m
      have eq : x = pack y := hx.trans ey
      have hc := price ω x he h
      rw [eq] at hc ⊢
      have hp : (1:ℝ) - 47198061 / 10^10 ≤ admission 2 (pack y) := second_admission hy
      have hf : freshStep r 2 G ω.1 ω.2.1 (pack y) ≤ cost := by
        refine le_trans ?_ hc
        refine mean_mono fun a => ?_
        cases trial (pack y) a with
        | none => simp only [paid, le_refl]
        | some m => exact hle ω.1 ω.2.1 (next ω.1 (level 2) (point r ω.2.1 2) (pack y) m)
      have hw := retryWeight_floor 4096 (admission_bounds 2 (pack y)).2 hp
      have hn := retryWeight_nonneg 4096 (admission_bounds 2 (pack y)).2
      have hcost := budget (retryWeight 4096 (admission 2 (pack y))) hw hn
      exact (mul_le_mul_of_nonneg_left hf hn).trans (by linarith only [hcost])
    · rw [mul_zero, sub_zero]
      exact (hu.step r 2 _ _ _).2

private theorem baseline_at (f : Coefficients) (r : Query) (region : Coins → Prop)
    (m : ℝ) (hm : mass region = m) (cost save : ℝ)
    (budget : ∀ w : ℝ, w * (1 - 47198061 / 10^10) ≤ 1 → 0 ≤ w → w * cost ≤ 1 - save)
    (hs : save ≤ 1) (A : OutputInvariant)
    (price : ∀ ω x, reached f r ω 2 = some x → region ω →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ cost) :
    exhaustion f r 3 ≤ 1 - save * m ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 1 - save * m := by
  have h (u p x) : failure 3 u p x ≤ reject u p x := by
    obtain ⟨hn,hu⟩ := admission_bounds 3 x
    exact pow_le_of_le_one (sub_nonneg.mpr hu) (sub_le_self 1 hn) (by decide : 4096 ≠ 0)
  rw [mass_of_failure,first_passes f r A (by decide) (bill_bound _ _)]
  refine ⟨transfer_at f r region m hm cost save budget hs _ (unit_failure 3) h price,
    transfer_at f r region m hm cost save budget hs _ (bill_bound _ _) ?_ price⟩
  intro u p x
  rw [bill_eq]
  refine max_le (h _ _ _) ?_
  change 1 - 40 * admission 3 x ≤ 1 - admission 3 x
  linarith only [(admission_bounds 3 x).1]

private theorem baseline (f : Coefficients) (r : Query) (A : OutputInvariant)
    (price : ∀ ω x, reached f r ω 2 = some x → good ω →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ 988/1000) :
    exhaustion f r 3 ≤ 1 - (1/140) * ((modulus : ℝ)⁻¹)^1179688 ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 1 - (1/140) * ((modulus : ℝ)⁻¹)^1179688 :=
  baseline_at f r good _ setup_mass (988/1000) (1/140) (by intro w hw hn; linarith)
    (by norm_num) A price

private theorem carry_baseline (f : Coefficients) (r : Query) (A : OutputInvariant)
    (price : ∀ ω x, reached f r ω 2 = some x → good ω →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ 1206700671/1280000000) :
    exhaustion f r 3 ≤ 1 - (1/19) * ((modulus : ℝ)⁻¹)^1179688 ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 1 - (1/19) * ((modulus : ℝ)⁻¹)^1179688 :=
  baseline_at f r good _ setup_mass (1206700671/1280000000) (1/19) (by intro w hw hn; linarith)
    (by norm_num) A price

private theorem second_band (f : Coefficients) (r : Query) (A : OutputInvariant)
    (region : Coins → Prop)
    (hm : 10000 * ((modulus : ℝ)⁻¹)^1179642 ≤ mass region)
    (price : ∀ ω x, reached f r ω 2 = some x → region ω →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ 254744144603/256000000000) :
    exhaustion f r 3 ≤ 1 - ((modulus : ℝ)⁻¹)^1179642 ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 1 - ((modulus : ℝ)⁻¹)^1179642 := by
  have h := baseline_at f r region _ rfl (254744144603/256000000000) (1/10000)
    (by intro w hw hn; linarith) (by norm_num) A price
  have e (x y : ℝ) (a : 10000 * y ≤ x) : 1 - (1/10000) * x ≤ 1 - y := by linarith
  exact ⟨h.1.trans (e _ _ hm), h.2.trans (e _ _ hm)⟩

private theorem single_site (b r : ℤ) (hb : -528 ≤ b ∧ b ≤ 495) (hr : -512 ≤ r ∧ r ≤ 512) :
    (-528 ≤ b + r ∧ b + r ≤ 495) ∨ (-528 ≤ b - r ∧ b - r ≤ 495) := by
  omega

private theorem orientations (p t : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : t ≤ 1) (hv : t ≤ 2 * p) :
    max (miss p) (1 - 40 * p) ≤ 1.00001 - t := by
  refine max_le ?_ (by linarith)
  have base : 0 ≤ 1 - p := sub_nonneg.mpr hu
  have h : miss p ≤ (1 - p)^17 :=
    pow_le_pow_of_le_one base (sub_le_self 1 hp) (by decide : 17 ≤ 4096)
  refine h.trans ?_
  rcases le_total p (1/2) with hs | hs
  · have aux (n : ℕ) : (1 - p)^n ≤ 1 - 2*p + 2*p*(1/2)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ, pow_succ]
        have ht' : 0 ≤ p * (1 - 2*p) * (1 - (1/2 : ℝ)^n) :=
          mul_nonneg (mul_nonneg hp (by linarith)) (sub_nonneg.mpr
            (pow_le_one₀ (by norm_num) (by norm_num)))
        linarith only [mul_le_mul_of_nonneg_right ih base, ht']
    linarith only [aux 17, hv, hs]
  · have m := pow_le_pow_left₀ base (show 1 - p ≤ 1/2 by linarith) 17
    linarith only [m, ht]

private theorem orientation_at (f : Coefficients) (r : Query) (g cost : ℝ) (bound : 1.00001 - g ≤ cost) (A : OutputInvariant)
    (G D : OutputTest) (hG : UnitCost G) (hD : UnitCost D)
    (hp : ∀ u p x, G u p x - D u p x ≤ 2 * admission 3 x)
    (hm : g ≤ outputMean f r 3 G) :
    exhaustion f r 3 ≤ cost + outputMean f r 3 D ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ cost + outputMean f r 3 D := by
  have upper (F : OutputTest) (h : ∀ u p x, F u p x ≤ bill (standard A) 3 u p x) :
      outputMean f r 3 F ≤ cost + outputMean f r 3 D := by
    refine le_trans (b := 1.00001 - outputMean f r 3 G + outputMean f r 3 D) ?_ (by linarith)
    unfold outputMean
    rw [← mean_const (α := Coins) 1.00001, ← mean_sub, ← mean_add]
    refine mean_mono fun ω => ?_
    cases he : reached f r ω 3 with
    | none => norm_num [paid]
    | some x =>
      simp only [paid]
      refine (h _ _ _).trans ?_
      rw [bill_eq, show ∀ a b : ℝ, 1.00001 - a + b = 1.00001 - (a - b) from fun a b => by ring]
      exact orientations _ _ (admission_bounds 3 x).1 (admission_bounds 3 x).2
        (sub_le_self _ (hD _ _ _).1 |>.trans (hG _ _ _).2) (hp _ _ _)
  rw [mass_of_failure, first_passes f r A (by decide) (bill_bound _ _)]
  refine ⟨upper _ ?_, upper _ fun _ _ _ => le_rfl⟩
  intro u p x
  rw [bill_eq]
  exact le_max_left _ _

private theorem pair_budget (f : Coefficients) (r : Query) (A : OutputInvariant)
    (G D : OutputTest) (hG : UnitCost G) (hD : UnitCost D)
    (hp : ∀ u p x, G u p x - D u p x ≤ 2 * admission 3 x)
    (hm : 0.27401 ≤ outputMean f r 3 G) :
    exhaustion f r 3 ≤ 0.726 + outputMean f r 3 D ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 0.726 + outputMean f r 3 D :=
  orientation_at f r 0.27401 0.726 (by norm_num) A G D hG hD hp hm

private theorem carry_pair_budget (f : Coefficients) (r : Query) (A : OutputInvariant)
    (G D : OutputTest) (hG : UnitCost G) (hD : UnitCost D)
    (hp : ∀ u p x, G u p x - D u p x ≤ 2 * admission 3 x)
    (hm : 0.33167 ≤ outputMean f r 3 G) :
    exhaustion f r 3 ≤ 0.66834 + outputMean f r 3 D ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 0.66834 + outputMean f r 3 D :=
  orientation_at f r 0.33167 0.66834 (by norm_num) A G D hG hD hp hm

private theorem paired_mass {α : Type} [Fintype α] [Nonempty α]
    (massAt pairCost : α → ℝ) (g d r : ℝ) (hg : 0 < g) (hd : 0 ≤ d) (hr : 0 < r)
    (h : ∀ x, g * (massAt x)^2 ≤ g * d * massAt x + pairCost x)
    (tail : mean pairCost ≤ g * r^2) :
    mean massAt ≤ d + r := by
  have step : g * (d + 2*r) * mean massAt ≤ mean pairCost + g * (d + r)^2 := by
    rw [← mean_scale, ← mean_const (α := α) (g * (d + r)^2), ← mean_add]
    refine mean_mono fun x => ?_
    nlinarith only [h x, mul_nonneg hg.le (sq_nonneg (massAt x - (d + r)))]
  apply le_of_mul_le_mul_left _ (show 0 < g * (d + 2*r) by positivity)
  nlinarith only [step, tail, mul_nonneg (mul_nonneg hg.le hd) hr.le]

private theorem middle_carry (x : ℤ) :
    digit 16 1 x = (x + 136) / 16 % 16 - 8 := by
  change ((x + 8) / 16 + 8) % 16 - 8 = _
  omega

private theorem high_carry (x : ℤ) (hx : -2184 ≤ x ∧ x ≤ 1911) :
    digit 16 2 x = (x + 136) / 256 := by
  change (((x + 8) / 16 + 8) / 16 + 8) % 16 - 8 = _
  omega

private theorem high_thresholds (x j : ℤ) (hx : 0 ≤ x) (_hj : 1 ≤ j) :
    (j ≤ |(x + 136) / 256| ↔ 256*j - 136 ≤ x) ∧
    (j ≤ |(-x + 136) / 256| ↔ 256*j - 119 ≤ x) := by
  rw [abs_of_nonneg (show 0 ≤ (x + 136) / 256 by omega),
    abs_of_nonpos (show (-x + 136) / 256 ≤ 0 by omega)]
  omega

#print axioms middle_carry
#print axioms high_carry
#print axioms high_thresholds
#print axioms carry_baseline
#print axioms carry_pair_budget
#print axioms second_band
#print axioms paired_mass
#print axioms single_site
#print axioms orientations
#print axioms pair_budget
#print axioms pinned_card
#print axioms setup_mass
#print axioms transfer_at
#print axioms baseline

end AkitaOriginal.Stock.Retained
