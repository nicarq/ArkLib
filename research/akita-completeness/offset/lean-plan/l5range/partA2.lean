
/-! ## Packing units

Digit index `d : Fin b` (`b ≤ 64`) is the balanced digit `d - 32`. A mask state `m : Fin 3` is the
sign `m - 1`. Grades are values shifted by 64 per hit, so that they are natural numbers. The
numbers of digit values, single units and pair units are the parameters `b`, `nS`, `nP`; the
protocol has `b = 64`, `nS = 32`, `nP = 48`. -/

section Units

open Polynomial

variable {b nS nP : ℕ}

/-- A single unit: its digit and the mask state of its coordinate. -/
abbrev US (b : ℕ) : Type := Fin b × Fin 3

/-- A pair unit: its digits `(a, b)` and the mask states of the coordinates holding `a + b` and
`b - a`. -/
abbrev UP (b : ℕ) : Type := (Fin b × Fin b) × (Fin 3 × Fin 3)

def hitM (m : Fin 3) : ℕ := ![1, 0, 1] m

def gM (lo hi : ℕ) (m : Fin 3) : ℕ := ![lo, 0, hi] m

/-- The sign of a mask state. -/
def sg (m : Fin 3) : ℤ := ![-1, 0, 1] m

def hitS (u : US b) : ℕ := hitM u.2

def gS (u : US b) : ℕ := gM (96 - u.1.val) (32 + u.1.val) u.2

/-- The contribution of a single unit to the coefficient. -/
def zS (u : US b) : ℤ := sg u.2 * ((u.1.val : ℤ) - 32)

def wS (cnt : ℕ → ℕ) (u : US b) : ℕ := cnt u.1.val

def hitP (u : UP b) : ℕ := hitM u.2.1 + hitM u.2.2

def gP (u : UP b) : ℕ :=
  gM (128 - u.1.1.val - u.1.2.val) (u.1.1.val + u.1.2.val) u.2.1 +
    gM (64 + u.1.1.val - u.1.2.val) (64 + u.1.2.val - u.1.1.val) u.2.2

/-- The contribution of a pair unit: `±(a + b)` from its first coordinate and `±(b - a)` from its
second, for the digits `a - 32` and `b - 32`. -/
def zP (u : UP b) : ℤ :=
  sg u.2.1 * ((u.1.1.val : ℤ) + u.1.2.val - 64) + sg u.2.2 * ((u.1.2.val : ℤ) - u.1.1.val)

def wP (cnt : ℕ → ℕ) (u : UP b) : ℕ := cnt u.1.1.val * cnt u.1.2.val

theorem gM_le {lo hi : ℕ} (hlo : lo ≤ 128) (hhi : hi ≤ 128) (m : Fin 3) :
    gM lo hi m ≤ 128 * hitM m := by
  fin_cases m <;> simp [gM, hitM] <;> omega

theorem gS_le (hb : b ≤ 64) (u : US b) : gS u ≤ 128 * hitS u := by
  have := u.1.isLt
  exact gM_le (by omega) (by omega) _

theorem gP_le (hb : b ≤ 64) (u : UP b) : gP u ≤ 128 * hitP u := by
  have h1 := u.1.1.isLt
  have h2 := u.1.2.isLt
  have a := gM_le (lo := 128 - u.1.1.val - u.1.2.val) (hi := u.1.1.val + u.1.2.val)
    (by omega) (by omega) u.2.1
  have b := gM_le (lo := 64 + u.1.1.val - u.1.2.val) (hi := 64 + u.1.2.val - u.1.1.val)
    (by omega) (by omega) u.2.2
  simp only [gP, hitP]
  omega

theorem gS_cast (hb : b ≤ 64) (u : US b) : (gS u : ℤ) = zS u + 64 * hitS u := by
  obtain ⟨d, m⟩ := u
  have := d.isLt
  fin_cases m <;> simp [gS, zS, hitS, gM, hitM, sg] <;> omega

theorem gP_cast (hb : b ≤ 64) (u : UP b) : (gP u : ℤ) = zP u + 64 * hitP u := by
  obtain ⟨⟨a, c⟩, m₁, m₂⟩ := u
  have := a.isLt
  have := c.isLt
  fin_cases m₁ <;> fin_cases m₂ <;> simp [gP, zP, hitP, gM, hitM, sg] <;> omega

/-- Total weight of the digit law. -/
def uW (b : ℕ) (cnt : ℕ → ℕ) : ℕ := ksum cnt b

/-- A hit single: `±d`. -/
def uS (b β : ℕ) (cnt : ℕ → ℕ) : ℕ := ksum (fun d => cnt d * (β ^ (96 - d) + β ^ (32 + d))) b

/-- A pair hit at one coordinate: `±(a + b)` or `±(b - a)`. -/
def uP1 (b β : ℕ) (cnt : ℕ → ℕ) : ℕ :=
  ksum (fun a => ksum (fun c => cnt a * cnt c *
    (β ^ (128 - a - c) + β ^ (64 + a - c) + β ^ (64 + c - a) + β ^ (a + c))) b) b

/-- A pair hit at both coordinates: `±(a + b) ± (b - a)`. -/
def uP2 (b β : ℕ) (cnt : ℕ → ℕ) : ℕ :=
  ksum (fun a => ksum (fun c => cnt a * cnt c *
    (β ^ (128 - a - c + (64 + a - c)) + β ^ (128 - a - c + (64 + c - a)) +
      β ^ (a + c + (64 + a - c)) + β ^ (a + c + (64 + c - a)))) b) b

theorem gfS (β : ℕ) (cnt : ℕ → ℕ) :
    gf β (univ : Finset (US b)) (wS cnt) gS hitS =
      monomial 0 (uW b cnt) + monomial 1 (uS b β cnt) := by
  rw [uW, uS, ksum_eq, ksum_eq, map_sum, map_sum, ← sum_add_distrib]
  unfold gf
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fin.sum_univ_three]
  simp only [wS, gS, hitS, hitM, gM, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_zero, mul_one, mul_add, map_add]
  abel

theorem gfP (β : ℕ) (cnt : ℕ → ℕ) :
    gf β (univ : Finset (UP b)) (wP cnt) gP hitP =
      monomial 0 (uW b cnt ^ 2) + monomial 1 (uP1 b β cnt) + monomial 2 (uP2 b β cnt) := by
  have hW : uW b cnt ^ 2 = ∑ a : Fin b, ∑ c : Fin b, cnt a.val * cnt c.val := by
    rw [uW, ksum_eq, sq, sum_mul_sum]
  rw [hW, uP1, uP2]
  simp only [ksum_eq, map_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  unfold gf
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, wP, gP, hitP, hitM, gM, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_zero,
    mul_one, mul_add, map_add, add_zero, zero_add]
  abel

/-- One row of a fold at one coefficient: `nS` single units and `nP` pair units. -/
abbrev Row (b nS nP : ℕ) : Type := (Fin nS → US b) × (Fin nP → UP b)

def wRow (cnt : ℕ → ℕ) (ρ : Row b nS nP) : ℕ := (∏ i, wS cnt (ρ.1 i)) * ∏ i, wP cnt (ρ.2 i)

def gRow (ρ : Row b nS nP) : ℕ := ∑ i, gS (ρ.1 i) + ∑ i, gP (ρ.2 i)

/-- The number of coordinates the mask hits. -/
def hRow (ρ : Row b nS nP) : ℕ := ∑ i, hitS (ρ.1 i) + ∑ i, hitP (ρ.2 i)

/-- The row's contribution to the coefficient. -/
def zRow (ρ : Row b nS nP) : ℤ := ∑ i, zS (ρ.1 i) + ∑ i, zP (ρ.2 i)

theorem gRow_le (hb : b ≤ 64) (ρ : Row b nS nP) : gRow ρ ≤ 128 * hRow ρ := by
  simp only [gRow, hRow, mul_add, mul_sum]
  exact add_le_add (sum_le_sum fun i _ => gS_le hb _) (sum_le_sum fun i _ => gP_le hb _)

theorem gRow_cast (hb : b ≤ 64) (ρ : Row b nS nP) : (gRow ρ : ℤ) = zRow ρ + 64 * hRow ρ := by
  simp only [gRow, hRow, zRow]
  push_cast
  simp only [gS_cast hb, gP_cast hb, sum_add_distrib, mul_add, mul_sum]
  ring

theorem row_gf (β : ℕ) (cnt : ℕ → ℕ) :
    gf β (univ : Finset (Row b nS nP)) (wRow cnt) gRow hRow =
      (monomial 0 (uW b cnt) + monomial 1 (uS b β cnt)) ^ nS *
        (monomial 0 (uW b cnt ^ 2) + monomial 1 (uP1 b β cnt) + monomial 2 (uP2 b β cnt)) ^ nP := by
  rw [← gfS, ← gfP]
  have h1 := gf_pi β (fun _ : Fin nS => (univ : Finset (US b))) (fun _ => wS cnt) (fun _ => gS)
    (fun _ => hitS)
  have h2 := gf_pi β (fun _ : Fin nP => (univ : Finset (UP b))) (fun _ => wP cnt) (fun _ => gP)
    (fun _ => hitP)
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h1 h2
  rw [h1, h2, gf_mul, univ_product_univ]
  rfl

/-- The coefficient of `X^31` of `(W + S X)^nS (W2 + P1 X + P2 X^2)^nP`: `i` single units and
`j` pair units are hit, `31 - i - j` of these pairs at both coordinates. -/
def coef31 (nS nP W S W2 P1 P2 : ℕ) : ℕ :=
  ksum (fun i => S ^ i * (W ^ (nS - i) * chooseK nS i) *
    ksum (fun j =>
      if i + j ≤ 31 ∧ 31 - (i + j) < j + 1 then
        P2 ^ (31 - (i + j)) * P1 ^ (j - (31 - (i + j))) *
          (chooseK j (31 - (i + j)) * W2 ^ (nP - j) * chooseK nP j)
      else 0) (nP + 1)) (nS + 1)

theorem coef31_eq (nS nP W S W2 P1 P2 : ℕ) :
    ((monomial 0 W + monomial 1 S : ℕ[X]) ^ nS *
      (monomial 0 W2 + monomial 1 P1 + monomial 2 P2) ^ nP).coeff 31 =
        coef31 nS nP W S W2 P1 P2 := by
  rw [binom_monomial, trinom_monomial, sum_mul_sum]
  simp only [mul_sum, monomial_mul_monomial, finsetSum_coeff, coeff_monomial_apply, ← add_assoc,
    sum_range_ite_add]
  simp only [coef31, ksum_eq_range, chooseK_eq, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The packed law of one row at exactly 31 hits. The unit numbers are evaluated once. -/
def rowSlice (b nS nP β : ℕ) (cnt : ℕ → ℕ) : ℕ :=
  strictN (uW b cnt) fun W => strictN (uS b β cnt) fun S => strictN (uP1 b β cnt) fun P1 =>
    strictN (uP2 b β cnt) fun P2 => coef31 nS nP W S (W ^ 2) P1 P2

theorem rowSlice_eq (β : ℕ) (cnt : ℕ → ℕ) :
    rowSlice b nS nP β cnt =
      pack β (univ.filter fun ρ : Row b nS nP => hRow ρ = 31) (wRow cnt) gRow := by
  rw [← gf_coeff, row_gf, coef31_eq]
  simp only [rowSlice, strictN_eq]

/-- The total weight of a row over all digits and all mask states. -/
def rowMass (b nS nP : ℕ) (cnt : ℕ → ℕ) : ℕ := (3 * uW b cnt) ^ nS * (9 * uW b cnt ^ 2) ^ nP

theorem sum_wRow (cnt : ℕ → ℕ) : ∑ ρ : Row b nS nP, wRow cnt ρ = rowMass b nS nP cnt := by
  have hS : ∑ u : US b, wS cnt u = 3 * uW b cnt := by
    rw [Fintype.sum_prod_type, uW, ksum_eq, mul_sum]
    exact sum_congr rfl fun d _ => by simp [wS, mul_comm]
  have hP : ∑ u : UP b, wP cnt u = 9 * uW b cnt ^ 2 := by
    rw [Fintype.sum_prod_type, uW, ksum_eq, sq, sum_mul_sum, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by simp [wP, mul_comm]
  rw [Fintype.sum_prod_type]
  simp only [wRow]
  rw [← sum_mul_sum, rowMass, ← hS, ← hP, Fintype.sum_pow, Fintype.sum_pow]

end Units
