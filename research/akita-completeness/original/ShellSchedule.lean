import ShellBlocks

open Finset AkitaFilter

namespace AkitaOriginal.Stock.Incidence

def ySize (a : ℕ) := min a 14

def code (a : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ 9 then (22,1076612,32)
  else if a = 10 then (24,526762,66)
  else if a = 11 then (26,274283,130)
  else if a = 12 then (28,150481,253)
  else (30,86317,498)

def leftCount (b : ℕ) := count (b-4) 4
def rightCount (a : ℕ) := count (a-ySize a) (ySize a)
def listSize (a : ℕ) := (code a).1 / ((code a).1 - 2*ySize a)

def rootPrice (a b : ℕ) :=
  Nat.sqrt (listSize a * (103 * leftCount b + 2 * (code a).2.2 * 575360) *
    10 ^ 15 / (rightCount a * leftCount b)) + 1

def tariff (a b : ℕ) :=
  if a ≥ 21 then 10^9 else rootPrice a b + 1 + 224000000 / leftCount b

private def codeCheck (a : ℕ) : Prop :=
  let (e,D,C) := code a
  e % 2 = 0 ∧ 2 < e ∧ 2*ySize a < e ∧ 20000 < D ∧
    D^2 * (16*(e-2))^15 ≤ (10^16)^2 * 15^15 ∧ 33000000 ≤ (D-20000)*C

private instance (a : ℕ) : Decidable (codeCheck a) := by
  unfold codeCheck
  simp only
  infer_instance

private theorem code_valid : ∀ a : Fin 21, codeCheck a.val := by decide +kernel

private theorem code_real {a : ℕ} (ha : a < 21) :
    let e := (code a).1
    let D := (code a).2.1
    let C := (code a).2.2
    let δ : ℝ := D / 10^16
    Even e ∧ 2 < e ∧ 2 * ySize a < e ∧ 0.000000000002 < δ ∧
      δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1 ∧ sliceRate δ ≤ C/100 := by
  let e := (code a).1
  let D := (code a).2.1
  let C := (code a).2.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := code_valid ⟨a,ha⟩
  have hd : 20000 < D := h₄
  have he : 2 < e := h₂
  have hp : 0.000000000002 < (D : ℝ)/10^16 := by
    have : (20000 : ℝ) < D := by exact_mod_cast hd
    linarith
  refine ⟨Nat.even_iff.mpr h₁, he, h₃, hp, ?_, ?_⟩
  · have ht : (D : ℝ)^2 * (16 * ((e : ℝ) - 2))^15 ≤ (10^16)^2 * (15:ℝ)^15 := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_sub he.le]
      exact_mod_cast h₅
    change ((D : ℝ)/10^16)^2 * (16 * ((e : ℝ)-2) / 15)^15 ≤ 1
    rw [div_pow, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity), one_mul]
    exact ht
  · have ht : (33000000 : ℝ) ≤ ((D : ℝ) - 20000)*C := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 20000), ← Nat.cast_sub hd.le]
      exact_mod_cast h₆
    change 0.000000000033 / ((D : ℝ)/10^16 - 0.000000000002) ≤ (C : ℝ)/100
    rw [div_le_iff₀ (sub_pos.mpr hp)]
    linarith

private theorem price_nat (a b : ℕ) (hM : 0 < rightCount a) (hL : 0 < leftCount b) :
    listSize a * (103 * leftCount b + 2 * (code a).2.2 * 575360) * 10^15 ≤
      rootPrice a b ^ 2 * (rightCount a * leftCount b) := by
  apply le_of_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hM hL)).mp
  exact Nat.lt_succ_sqrt' _

theorem price_valid {a b : ℕ} (ha : a < 21) (hb : b ≤ 31) :
    Price (leftCount b) (rightCount a) (ySize a) ((rootPrice a b : ℝ) / 10^9) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := code_real ha
  have hl : 0 < leftCount b := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hm : 0 < rightCount a := Nat.mul_pos (Nat.choose_pos (by unfold ySize; omega)) (by positivity)
  refine ⟨by unfold rootPrice; positivity, (code a).1, _, h₁,h₂,h₃,h₄,h₅, ?_⟩
  have ht : (listSize a : ℝ) * (103 * leftCount b + 2 * ((code a).2.2 : ℝ) * 575360) * 10^15 ≤
      (rootPrice a b : ℝ)^2 * (rightCount a * (leftCount b : ℝ)) := by
    exact_mod_cast price_nat a b hm hl
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆
      (by norm_num : (0:ℝ) ≤ 575360)) (by norm_num : (0:ℝ) ≤ 0.20))) (by positivity)).trans ?_
  unfold listSize at ht
  linarith

theorem tariff_valid {a b : ℕ} (ha : a < 21) (hb : b ≤ 31) :
    2 * 27^2 / ((leftCount b : ℝ) * 8.99^4) + (rootPrice a b : ℝ)/10^9 ≤
      (tariff a b : ℝ)/10^9 := by
  have hl : 0 < leftCount b := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have hn := Nat.div_add_mod 224000000 (leftCount b)
  have hs := Nat.mod_lt 224000000 hl
  have he : 224000000 ≤ (224000000 / leftCount b + 1) * leftCount b := by
    rw [mul_comm, mul_add, mul_one]
    omega
  have hr : (224000000 : ℝ) ≤ (((224000000 / leftCount b : ℕ) : ℝ) + 1) * leftCount b :=
    by exact_mod_cast he
  unfold tariff
  rw [ite_eq_right (by omega : ¬ a ≥ 21)]
  push_cast
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith

def priority (b : ℕ) := if b < 4 then 32 else b

def chooseB (a b c d : ℕ) :=
  if priority b ≤ priority c ∧ priority b ≤ priority d then tariff a b
  else if priority c ≤ priority d then tariff a c
  else tariff a d

def select (a b c d : ℕ) :=
  if b ≤ a ∧ c ≤ a ∧ d ≤ a then chooseB a b c d
  else if c ≤ b ∧ d ≤ b then chooseB b a c d
  else if d ≤ c then chooseB c b a d
  else chooseB d b c a

def priceSum : ℕ :=
  sumTo 32 fun a => sumTo (32-a) fun b => sumTo (32-a-b) fun c =>
    let d := 31-a-b-c
    select a b c d * (Nat.choose 32 a * Nat.choose 32 b * Nat.choose 32 c * Nat.choose 32 d)

theorem total_price : priceSum ≤ 5800 * Nat.choose 128 31 := by
  decide +kernel

end AkitaOriginal.Stock.Incidence
