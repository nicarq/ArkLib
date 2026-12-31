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

private def zeroPrefix (u : Tape) : Prop := ∀ i ∈ Iio (⟨1310720, by decide⟩ : Fin 5242880), zeroWord (u i)

private def select (p : Points) : Prop :=
  ∀ i ∈ ({1} : Finset (Fin 5)), ∀ j ∈ Ico (5 : Fin 26) 15, ∀ k ∈ univ, zeroWord (p i j k)

private def good (ω : Coins) : Prop := zeroPrefix ω.1 ∧ select ω.2.1

private theorem setup_mass : mass good = ((modulus : ℝ)⁻¹)^1310760 := by
  let : Nonempty Word := ⟨⟨0, by decide⟩⟩
  have atom : mass zeroWord = (modulus : ℝ)⁻¹ := by
    have hz (x : Word) : zeroWord x ↔ x = ⟨0, by decide⟩ := by
      rw [Fin.ext_iff]
      rfl
    simp [mass, mean, hz, mul_ite]
  have h : mass good = mass zeroPrefix * mass select :=
    independent (γ := Proposals) zeroPrefix select
  let ext (x : Fin 4 → Word) : Prop := ∀ k ∈ univ, zeroWord (x k)
  let slotZero (x : Fin 26 → Fin 4 → Word) : Prop := ∀ j ∈ Ico (5 : Fin 26) 15, ext (x j)
  rw [h]
  unfold zeroPrefix
  change _ * mass (fun p : Points => ∀ i ∈ ({1} : Finset (Fin 5)), slotZero (p i)) = _
  rw [window,window _ slotZero,card_singleton,pow_one]
  unfold slotZero
  rw [window _ ext]
  unfold ext
  rw [window _ zeroWord,atom,Fin.card_Iio,Fin.card_Ico,
    card_univ,Fintype.card_fin,← pow_mul,← pow_add]
  rfl

private def reject : OutputTest := fun _ _ x => 1 - admission 3 x

private theorem transfer (f : Coefficients) (r : Query)
    (G : OutputTest) (hu : UnitCost G) (hle : ∀ u p x, G u p x ≤ reject u p x)
    (price : ∀ u p y, zeroPrefix u → select p → DigitSource 8 y →
      freshStep r 2 reject u p (pack y) ≤ 97/100) :
    outputMean f r 3 G ≤ 1 - (1/40) * ((modulus : ℝ)⁻¹)^1310760 := by
  have step : outputMean f r 3 G = outputMean f r 2 (full r 2 G) :=
    outputMean_step f r 2 (by decide) G
  rw [← setup_mass, step]
  unfold outputMean mass
  rw [← mean_scale, ← mean_const (α := Coins) 1, ← mean_sub]
  refine mean_mono fun ω => ?_
  simp only [mean_const]
  cases he : reached f r ω 2 with
  | none => simp only [paid]; split <;> norm_num
  | some x =>
    simp only [paid]
    split
    · rename_i h
      obtain ⟨z,m,_,hx⟩ := reached_step (n := 1) he
      obtain ⟨y,hy,ey⟩ := second_digits ω.1 (point r ω.2.1 1) z m
      have eq : x = pack y := hx.trans ey
      rw [eq]
      have hp : (1:ℝ) - 47198061 / 10^10 ≤ admission 2 (pack y) := second_admission hy
      have hc := price ω.1 ω.2.1 y h.1 h.2 hy
      have hf : freshStep r 2 G ω.1 ω.2.1 (pack y) ≤ 97/100 := by
        refine le_trans ?_ hc
        refine mean_mono fun a => ?_
        cases trial (pack y) a with
        | none => simp only [paid, le_refl]
        | some m => exact hle ω.1 ω.2.1 (next ω.1 (level 2) (point r ω.2.1 2) (pack y) m)
      have hw := retryWeight_floor 4096 (admission_bounds 2 (pack y)).2 hp
      have hn := retryWeight_nonneg 4096 (admission_bounds 2 (pack y)).2
      exact (mul_le_mul_of_nonneg_left hf hn).trans (by linarith only [hw,hn])
    · rw [mul_zero, sub_zero]
      exact (hu.step r 2 _ _ _).2

private theorem images_zero (u : Tape) (hu : zeroPrefix u) (x : Vector) :
    images u two x = fun _ => 0 := by
  have row (r : ℕ) (hr : r < 10) (v : Vector) (k : ℕ) :
      productRows u 128 1024 r v k = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
    have h : (r * 1024 + j) * 128 + i < 1310720 := by
      have := mem_range.mp hj
      have := mem_range.mp hi
      omega
    have hz := hu ⟨_,show (r * 1024 + j) * 128 + i < 5242880 by omega⟩ (mem_Iio.mpr h)
    unfold zeroWord at hz
    simp [segment, words, show (r * 1024 + j) * 128 + i < 5242880 by omega, hz]
  funext t
  have ht : (t % (10 * 128)) / 128 < 10 := by omega
  simp only [images, two, matrix, reduced, row _ ht, sub_self]

private theorem selector (r : Query) (p : Points) (hp : select p) (j : ℕ) (hj : j < 1024) :
    eqWeight (point r p 2) 5 j 10 = if j = 0 then scalar 1 else scalar 0 := by
  have hz (n : ℕ) (hn : n < 10) : point r p 2 (5+n) = scalar 0 := by
    change extend (p 1) (5+n) = scalar 0
    funext k
    rw [extend, dite_eq_left (show 5 + n < 26 by omega), words]
    split
    · rename_i hk
      have h := hp 1 (by simp) ⟨5+n, by omega⟩ (by
        rw [mem_Ico]
        change 5 ≤ 5+n ∧ 5+n < 15
        omega) ⟨k,hk⟩ (mem_univ _)
      unfold zeroWord at h
      simp [h,scalar]
    · simp [scalar]
  have mul_one (a : ℤ) (ha : a = 0 ∨ a = 1) :
      mul (scalar a) (scalar 1) = scalar a := by
    funext k
    rcases ha with rfl | rfl <;>
      simp [mul, scalar, basis, field, modulus, sum_range_succ]
    split_ifs <;> norm_num
    omega
  have aux (n : ℕ) (hn : n ≤ 10) :
      eqWeight (point r p 2) 5 j n =
        if ∀ k < n, j.testBit k = false then scalar 1 else scalar 0 := by
    induction n with
    | zero => simp [eqWeight]
    | succ n ih =>
      rw [eqWeight, hz n hn, ih (by omega)]
      simp only [Nat.forall_lt_succ_right]
      have e : scalar 0 = 0 := by funext k; simp [scalar]
      have sub : scalar 1 - scalar 0 = scalar 1 := by rw [e,sub_zero]
      cases j.testBit n
      · simp only [Bool.false_eq_true, ↓reduceIte, sub, and_true]
        split_ifs <;> first | exact mul_one 1 (Or.inr rfl) | exact mul_one 0 (Or.inl rfl)
      · simp only [↓reduceIte, Bool.true_eq_false, and_false, e]
        funext k
        simp [mul,field]
  have he : (∀ k < 10, j.testBit k = false) ↔ j = 0 := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      by_cases hk : k < 10
      · exact h k hk
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show j < 2^10 from hj)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · simp +contextual
  rw [aux 10 le_rfl]
  simp only [he]

private theorem opening_select (r : Query) (p : Points) (hp : select p) (x : Vector) (i : ℕ) :
    openingTrace two (point r p 2) x i =
      block two x (i / 128) (i % 128) := by
  have emb (a : ℤ) (k : ℕ) (hk : k < 128) :
      embedded (scalar a) k = if k = 0 then a else 0 := by
    unfold embedded scalar
    split_ifs <;> first | rfl | omega
  have unit (v : Vector) (n : ℕ) :
      formal 128 (embedded (scalar 1)) v n = if n < 128 then v n else 0 := by
    unfold formal
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide : 0 < 128))]
    · simp [emb 1 0 (by decide)]
    · intro k hk he
      simp [emb 1 k (mem_range.mp hk), he]
  unfold openingTrace
  dsimp only
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (show 0 < two.columns by decide))]
  · simp only [show two.slotsLog = 10 by rfl, selector r p hp 0 (by decide),
      ↓reduceIte,reduced,unit]
    simp [segment,Nat.mod_lt i (by decide : 0 < 128)]
  · intro j hj h
    rw [show two.slotsLog = 10 by rfl,selector r p hp j (mem_range.mp hj),ite_eq_right h]
    simp [embedded,scalar,formal,reduced]

private theorem baseline (f : Coefficients) (r : Query) (A : OutputInvariant)
    (bound : ∀ u p y, DigitSource 8 y →
      images u two (pack y) = (fun _ => 0) →
      (∀ i, openingTrace two (point r p 2) (pack y) i =
        block two (pack y) (i / 128) (i % 128)) →
      freshStep r 2 reject u p (pack y) ≤ 97/100) :
    exhaustion f r 3 ≤ 1 - (1/40) * ((modulus : ℝ)⁻¹)^1310760 ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 1 - (1/40) * ((modulus : ℝ)⁻¹)^1310760 := by
  have price : ∀ u p y, zeroPrefix u → select p → DigitSource 8 y →
      freshStep r 2 reject u p (pack y) ≤ 97/100 :=
    fun u p y hu hp hy => bound u p y hy (images_zero u hu _) (opening_select r p hp _)
  have h (u p x) : failure 3 u p x ≤ reject u p x := by
    obtain ⟨hn,hu⟩ := admission_bounds 3 x
    exact pow_le_of_le_one (sub_nonneg.mpr hu) (sub_le_self 1 hn) (by decide : 4096 ≠ 0)
  rw [mass_of_failure,first_passes f r A (by decide) (bill_bound _ _)]
  refine ⟨transfer f r _ (unit_failure 3) h price, transfer f r _ (bill_bound _ _) ?_ price⟩
  intro u p x
  rw [bill_eq]
  refine max_le (h _ _ _) ?_
  change 1 - 40 * admission 3 x ≤ 1 - admission 3 x
  linarith only [(admission_bounds 3 x).1]

private theorem saturates {α : Type} [Fintype α] [Nonempty α]
    (Z E U : α → ℝ) (pass : α → Prop)
    (hp : 1 - 47198061 / 10^10 ≤ mass pass)
    (hm : mean (fun a => Z a ^ 2) ≤ 1501/10^6)
    (he : ∀ a, pass a → 1 - Z a ≤ 10 / 32768 * (342 * ((E a - 24931 - 28672) / 448) + 234))
    (hc : ∀ a, pass a → 0.977 + 0.00017 * (E a - 54500) ≤ U a) :
    0.992 < mass (fun a => pass a ∧ 1 ≤ U a) := by
  have h : mass pass - mass (fun a => pass a ∧ 1 ≤ U a) ≤
      (25/17)^2 * mean (fun a => Z a ^ 2) := by
    unfold mass
    rw [← mean_sub, ← mean_scale]
    refine mean_mono fun a => ?_
    by_cases ha : pass a
    · by_cases hb : 1 ≤ U a
      · simp only [ha, hb, and_self, ↓reduceIte, sub_self]
        positivity
      · have hz : 17/25 < Z a := by linarith only [he a ha,hc a ha,hb]
        simp only [ha, hb, and_false, ↓reduceIte, sub_zero]
        nlinarith only [hz]
    · simp only [ha,false_and, ↓reduceIte, sub_self]
      positivity
  linarith only [h,hp,hm]

#print axioms selector
#print axioms opening_select
#print axioms images_zero
#print axioms saturates

#print axioms window
#print axioms independent
#print axioms setup_mass
#print axioms transfer
#print axioms baseline

end AkitaOriginal.Stock.Retained
