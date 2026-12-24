import Mathlib

/-! Algebra of the offset edit F′ (completeness-final.md Theorem 3.10 and Lemmas 3.3 to 3.8,
soundness-final.md Proposition G3 and Section 6.4).

* Section `Digits`: balanced base-`b` decomposition into `δ` digits, the interval `[-M_δ, T_δ]`
  of the paper's lift rule and of (147), the recomposition after a public offset over `ℤ` and
  over `ZMod q`, and the top-digit range after the offset.
* Section `Rows`: the edited rows (104″), (103″), (105′)/(106′)/(47′), (100′)/(101′) and the
  plane-0 placement of the response offset, over a commutative ring.
* Section `Norm`: (81′), (86′), (88′), the unique lift behind R7, the convention count `k` and
  the sibling difference.
* Section `Fused`: the claim of (125′).

`half`, `lowDigit`, `top` and their first lemmas are those of `offset/lean/OffsetDigits.lean`,
restated here so that this file checks alone. -/

open Finset

namespace Accept

section Digits

/-- `h = b / 2`, as `OffsetDigit.half`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit, as `OffsetDigit.lowDigit`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Carry after one digit, as `OffsetDigit.top`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

/-- Digit `a` of the balanced base-`b` expansion. -/
def digit (b : ℕ) (x : ℤ) (a : ℕ) : ℤ := lowDigit b ((top b)^[a] x)

/-- The carry left after `δ` digits (the "dropped final carry" of Lemma 3.3(c)). -/
def carry (b δ : ℕ) (x : ℤ) : ℤ := (top b)^[δ] x

/-- `(b^δ - 1) / (b - 1)`, written as a sum. -/
def geom (b δ : ℕ) : ℤ := ∑ a ∈ range δ, (b : ℤ) ^ a

/-- One row of the gadget `G_b`: `∑_{a<δ} b^a d_a`. -/
def recompose (b δ : ℕ) (d : ℕ → ℤ) : ℤ := ∑ a ∈ range δ, (b : ℤ) ^ a * d a

/-- The interval `[-M_δ, T_δ]` of the paper (lines 1381 to 1406) and of (147). -/
def InRange (b δ : ℕ) (x : ℤ) : Prop :=
  -(half b * geom b δ) ≤ x ∧ x ≤ (half b - 1) * geom b δ

variable {b : ℕ}

theorem two_mul_half (hb : Even b) : 2 * half b = b := by
  obtain ⟨k, rfl⟩ := hb
  unfold half
  omega

theorem lowDigit_bounds (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    -half b ≤ lowDigit b x ∧ lowDigit b x ≤ half b - 1 := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have h1 := Int.emod_nonneg (x + half b) hb'.ne'
  have h3 := Int.emod_lt_of_pos (x + half b) hb'
  unfold lowDigit
  constructor <;> omega

theorem top_eq (hb0 : 0 < b) (y : ℤ) : top b y = (y + half b) / b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0.ne'
  unfold top lowDigit
  rw [show y - ((y + half b) % b - half b) = b * ((y + half b) / b) by
    have := Int.emod_add_mul_ediv (y + half b) b
    linarith]
  exact Int.mul_ediv_cancel_left _ hb'

theorem lowDigit_add_mul_top (hb0 : 0 < b) (x : ℤ) : lowDigit b x + b * top b x = x := by
  have := Int.emod_add_mul_ediv (x + half b) b
  rw [top_eq hb0, lowDigit]
  linarith

theorem geom_succ (b δ : ℕ) : geom b (δ + 1) = 1 + b * geom b δ := by
  unfold geom
  rw [sum_range_succ', mul_sum, pow_zero, add_comm]
  congr 1
  exact sum_congr rfl fun a _ ↦ by ring

theorem geom_nonneg (b δ : ℕ) : 0 ≤ geom b δ :=
  sum_nonneg fun _ _ ↦ by positivity

/-- `M_δ + T_δ + 1 = b^δ`: the interval has exactly `b^δ` integers. -/
theorem pred_mul_geom (b δ : ℕ) : ((b : ℤ) - 1) * geom b δ = (b : ℤ) ^ δ - 1 := by
  induction δ with
  | zero => simp [geom]
  | succ δ ih => rw [geom_succ, pow_succ]; linear_combination (b : ℤ) * ih

/-- Exact expansion with carry, for every integer. -/
theorem recompose_add_carry (hb0 : 0 < b) (δ : ℕ) (x : ℤ) :
    recompose b δ (digit b x) + (b : ℤ) ^ δ * carry b δ x = x := by
  induction δ with
  | zero => simp [recompose, carry]
  | succ δ ih =>
    have h := lowDigit_add_mul_top hb0 ((top b)^[δ] x)
    unfold recompose carry digit at ih ⊢
    rw [sum_range_succ, Function.iterate_succ_apply', pow_succ]
    linear_combination ih + (b : ℤ) ^ δ * h

theorem top_inRange (hb : Even b) (hb0 : 0 < b) {δ : ℕ} {x : ℤ} (hx : InRange b (δ + 1) x) :
    InRange b δ (top b x) := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  obtain ⟨hlo, hhi⟩ := hx
  rw [geom_succ] at hlo hhi
  have hbG : (b : ℤ) * geom b δ = 2 * (half b * geom b δ) := by rw [← h2]; ring
  rw [top_eq hb0]
  constructor
  · rw [Int.le_ediv_iff_mul_le hb']
    nlinarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hb']
    nlinarith

theorem carry_inRange (hb : Even b) (hb0 : 0 < b) (k δ : ℕ) :
    ∀ x : ℤ, InRange b (k + δ) x → InRange b k (carry b δ x) := by
  induction δ with
  | zero => intro x hx; exact hx
  | succ δ ih =>
    intro x hx
    have := ih (top b x) (top_inRange hb hb0 hx)
    simpa [carry, Function.iterate_succ_apply] using this

/-- Lemma 3.3(c): an integer of `[-M_δ, T_δ]` has no carry after `δ` digits. -/
theorem carry_eq_zero (hb : Even b) (hb0 : 0 < b) {δ : ℕ} {x : ℤ} (hx : InRange b δ x) :
    carry b δ x = 0 := by
  have h := carry_inRange hb hb0 0 δ x (by simpa using hx)
  simp only [InRange, geom, range_zero, sum_empty, mul_zero, neg_zero] at h
  exact le_antisymm h.2 h.1

/-- Lemma 3.3(c): `G_b ŷ = y` over `ℤ` for `y ∈ [-M_δ, T_δ]`. -/
theorem recompose_digit (hb : Even b) (hb0 : 0 < b) {δ : ℕ} {x : ℤ} (hx : InRange b δ x) :
    recompose b δ (digit b x) = x := by
  have h := recompose_add_carry hb0 δ x
  rwa [carry_eq_zero hb hb0 hx, mul_zero, add_zero] at h

theorem digit_bounds (hb : Even b) (hb0 : 0 < b) (x : ℤ) (a : ℕ) :
    -half b ≤ digit b x a ∧ digit b x a ≤ half b - 1 :=
  lowDigit_bounds hb hb0 _

/-- Every digit has absolute value at most `b/2` (`B′_1 = 32` at `b = 64`). -/
theorem abs_digit_le (hb : Even b) (hb0 : 0 < b) (x : ℤ) (a : ℕ) : |digit b x a| ≤ half b := by
  have := digit_bounds hb hb0 x a
  exact abs_le.2 ⟨this.1, by linarith⟩

/-- The converse of `recompose_digit`: `δ` balanced digits recompose into `[-M_δ, T_δ]`. -/
theorem inRange_recompose {δ : ℕ} {d : ℕ → ℤ}
    (hd : ∀ a < δ, -half b ≤ d a ∧ d a ≤ half b - 1) : InRange b δ (recompose b δ d) := by
  unfold InRange recompose geom
  constructor
  · rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun a ha ↦ ?_
    have := mul_le_mul_of_nonneg_left (hd a (mem_range.1 ha)).1
      (pow_nonneg (Int.natCast_nonneg b) a)
    linarith
  · rw [mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    have := mul_le_mul_of_nonneg_left (hd a (mem_range.1 ha)).2
      (pow_nonneg (Int.natCast_nonneg b) a)
    linarith

/-- Target 1, integer case (E2, E3, Lemma 3.3(c)): decompose `x + o`, subtract `o`. -/
theorem offset_recompose_int (hb : Even b) (hb0 : 0 < b) {δ : ℕ} {x o : ℤ}
    (hy : InRange b δ (x + o)) : recompose b δ (digit b (x + o)) - o = x := by
  rw [recompose_digit hb hb0 hy]
  ring

variable {q : ℕ}

/-- The paper's lift of a canonical residue with threshold `T` (lines 1381 to 1406). -/
def lift (q : ℕ) (T : ℤ) (x : ZMod q) : ℤ := if (x.val : ℤ) ≤ T then x.val else x.val - q

theorem lift_cast [NeZero q] (T : ℤ) (x : ZMod q) : ((lift q T x : ℤ) : ZMod q) = x := by
  unfold lift
  split_ifs <;> simp

/-- The lift rule: with `T = min(T_δ, ⌊q/2⌋)` and `q ≤ b^δ`, `x̃ ∈ [-M_δ, T_δ]`. -/
theorem lift_inRange [NeZero q] (hb : Even b) (hb0 : 0 < b) {δ : ℕ} (hq : (q : ℤ) ≤ (b : ℤ) ^ δ)
    (x : ZMod q) : InRange b δ (lift q (min ((half b - 1) * geom b δ) ((q : ℤ) / 2)) x) := by
  have h2 := two_mul_half hb
  have hG := geom_nonneg b δ
  have hgeom := pred_mul_geom b δ
  have hh : 1 ≤ half b := by
    have : (0 : ℤ) < b := by exact_mod_cast hb0
    omega
  have hA : 0 ≤ (half b - 1) * geom b δ := mul_nonneg (by linarith) hG
  have hM : 0 ≤ half b * geom b δ := mul_nonneg (by linarith) hG
  have hbG : (b : ℤ) * geom b δ = 2 * (half b * geom b δ) := by rw [← h2]; ring
  have hAM : (half b - 1) * geom b δ = half b * geom b δ - geom b δ := by ring
  have hv0 : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  have hvq : (x.val : ℤ) < q := by exact_mod_cast ZMod.val_lt x
  have hq2 : (q : ℤ) ≤ 2 * ((q : ℤ) / 2) + 1 := by omega
  have hgeom' : (b : ℤ) * geom b δ - geom b δ = (b : ℤ) ^ δ - 1 := by rw [← hgeom]; ring
  unfold lift InRange
  split_ifs with hv
  · exact ⟨by linarith, hv.trans (min_le_left _ _)⟩
  · rw [not_le] at hv
    refine ⟨?_, by linarith⟩
    rcases min_choice ((half b - 1) * geom b δ) ((q : ℤ) / 2) with h | h
    · rw [h] at hv
      linarith
    · rw [h] at hv
      have := min_le_left ((half b - 1) * geom b δ) ((q : ℤ) / 2)
      rw [h] at this
      linarith

/-- Target 1 over `Z_q` (E2, rows (104′), (103″), Lemma 3.3(a)): for `x, o ∈ Z_q`, any integer
representative `ℓ ∈ [-M_δ, T_δ]` of `x + o` gives digits with `G x̂ − o = x` in `Z_q`. -/
theorem offset_recompose_zmod (hb : Even b) (hb0 : 0 < b) {δ : ℕ} (x o : ZMod q) {ℓ : ℤ}
    (hℓ : (ℓ : ZMod q) = x + o) (hr : InRange b δ ℓ) :
    ∑ a ∈ range δ, (b : ZMod q) ^ a * (digit b ℓ a : ZMod q) - o = x := by
  have h := congrArg (Int.cast : ℤ → ZMod q) (recompose_digit hb hb0 hr)
  simp only [recompose, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
  rw [h, hℓ]
  ring

/-- Target 1 over `Z_q` with the paper's lift: no hypothesis on `x` or `o`. -/
theorem offset_recompose_lift [NeZero q] (hb : Even b) (hb0 : 0 < b) {δ : ℕ}
    (hq : (q : ℤ) ≤ (b : ℤ) ^ δ) (x o : ZMod q) :
    ∑ a ∈ range δ, (b : ZMod q) ^ a
        * (digit b (lift q (min ((half b - 1) * geom b δ) ((q : ℤ) / 2)) (x + o)) a : ZMod q) - o
      = x :=
  offset_recompose_zmod hb hb0 x o (lift_cast _ _) (lift_inRange hb hb0 hq _)

/-- Lemma 3.3(e), `B′_0`: a digit minus an offset of the digit window is at most `b − 1`. -/
theorem abs_lowDigit_sub_le (hb : Even b) (hb0 : 0 < b) (y : ℤ) {o : ℤ}
    (ho : -half b ≤ o ∧ o ≤ half b - 1) : |lowDigit b y - o| ≤ b - 1 := by
  have h2 := two_mul_half hb
  have := lowDigit_bounds hb hb0 y
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem top_mono (hb0 : 0 < b) {x y : ℤ} (h : x ≤ y) : top b x ≤ top b y := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  rw [top_eq hb0, top_eq hb0]
  exact Int.ediv_le_ediv hb' (by linarith)

/-- Top digit after an offset of any window `[lo, hi]` (for instance `W_2 = [−136, 119]`). -/
theorem top_add_window (hb0 : 0 < b) (x : ℤ) {lo hi o : ℤ} (h1 : lo ≤ o) (h2 : o ≤ hi) :
    top b (x + lo) ≤ top b (x + o) ∧ top b (x + o) ≤ top b (x + hi) :=
  ⟨top_mono hb0 (by linarith), top_mono hb0 (by linarith)⟩

/-- D2 without a case split: after an offset of the digit window the top digit is `⌊x/b⌋` or
`⌊x/b⌋ + 1`. -/
theorem top_add_offset_bounds (hb : Even b) (hb0 : 0 < b) (x : ℤ) {o : ℤ}
    (ho : -half b ≤ o ∧ o ≤ half b - 1) :
    x / b ≤ top b (x + o) ∧ top b (x + o) ≤ x / b + 1 := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have h1 := Int.emod_add_mul_ediv x b
  have h3 := Int.emod_nonneg x hb'.ne'
  have h4 := Int.emod_lt_of_pos x hb'
  rw [top_eq hb0]
  constructor
  · rw [Int.le_ediv_iff_mul_le hb']
    nlinarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hb']
    nlinarith

/-- Top-digit range after the offset: if `y = z + o ∈ [-M_{δ+1}, T_{δ+1}]` then the value left
above the `δ` low digits is itself one balanced digit, and it is digit `δ`. -/
theorem top_digit_range (hb : Even b) (hb0 : 0 < b) {δ : ℕ} {y : ℤ} (hy : InRange b (δ + 1) y) :
    -half b ≤ carry b δ y ∧ carry b δ y ≤ half b - 1 ∧ digit b y δ = carry b δ y := by
  have h2 := two_mul_half hb
  have h := carry_inRange hb hb0 1 δ y (by rwa [add_comm])
  simp only [InRange, geom, range_one, sum_singleton, pow_zero, mul_one] at h
  refine ⟨h.1, h.2, ?_⟩
  unfold digit lowDigit
  rw [show (top b)^[δ] y = carry b δ y from rfl, Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

/-- The two-digit levels L3, L4, L5 (`δ_f = 2`): `y = ŷ_0 + b ŷ_1` with `ŷ_1 = top y`. -/
theorem two_digit (hb : Even b) (hb0 : 0 < b) {y : ℤ} (hy : InRange b 2 y) :
    digit b y 0 = lowDigit b y ∧ digit b y 1 = top b y ∧ lowDigit b y + b * top b y = y := by
  have h := top_digit_range hb hb0 (δ := 1) hy
  exact ⟨rfl, h.2.2, lowDigit_add_mul_top hb0 y⟩

/-- Lemma 3.3(a), (b) at C1: `q = 2^32 − 99 ≤ b^δ` for every opening base and for the binary
chain, the hypothesis of `lift_inRange`. -/
theorem c1_depths : (2 ^ 32 - 99 : ℤ) ≤ 8 ^ 11 ∧ (2 ^ 32 - 99 : ℤ) ≤ 16 ^ 8
    ∧ (2 ^ 32 - 99 : ℤ) ≤ 32 ^ 7 ∧ (2 ^ 32 - 99 : ℤ) ≤ 64 ^ 6 ∧ (2 ^ 32 - 99 : ℤ) ≤ 2 ^ 32 := by
  norm_num

/-- The admitted intervals `[-M, T]` of Section 2.5 and the binary interval of Lemma 3.3(b). -/
theorem c1_intervals :
    (half 8 * geom 8 6 = 149796 ∧ (half 8 - 1) * geom 8 6 = 112347)
    ∧ (half 16 * geom 16 3 = 2184 ∧ (half 16 - 1) * geom 16 3 = 1911)
    ∧ (half 32 * geom 32 2 = 528 ∧ (half 32 - 1) * geom 32 2 = 495)
    ∧ (half 64 * geom 64 2 = 2080 ∧ (half 64 - 1) * geom 64 2 = 2015)
    ∧ (half 2 * geom 2 32 = 2 ^ 32 - 1 ∧ (half 2 - 1) * geom 2 32 = 0) := by
  simp [half, geom, sum_range_succ]

end Digits

section Rows

variable {R : Type*} [CommRing R]

/-- (104′) and (104″): if the unedited row `∑ c_i t_i = A z` holds, and the committed digits
recompose to the shifted values `G t̂_i = t_i + u_i`, `G_z ŷ = z + o`, then the edited row holds.
(104′) is the case `o = 0`. -/
theorem row_inner {ι m n k kz : Type*} [Fintype ι] [Fintype n] [Fintype k] [Fintype kz]
    (A : Matrix m n R) (G : Matrix m k R) (Gz : Matrix n kz R) (c : ι → R)
    (t u : ι → m → R) (that : ι → k → R) (z o : n → R) (yhat : kz → R)
    (hrow : ∑ i, c i • t i = A.mulVec z)
    (ht : ∀ i, G.mulVec (that i) = t i + u i) (hy : Gz.mulVec yhat = z + o) :
    ∑ i, c i • (G.mulVec (that i) - u i) = A.mulVec (Gz.mulVec yhat - o) := by
  simp only [ht, hy, add_sub_cancel_right, hrow]

/-- (103″): the trace fold evaluation row, with scalar evaluations `e_i` and a row vector `a`. -/
theorem row_eval {ι n k kz : Type*} [Fintype ι] [Fintype n] [Fintype k] [Fintype kz]
    (a : n → R) (g : k → R) (Gz : Matrix n kz R) (c e u : ι → R) (ehat : ι → k → R)
    (z o : n → R) (yhat : kz → R)
    (hrow : ∑ i, c i * e i = a ⬝ᵥ z)
    (he : ∀ i, g ⬝ᵥ ehat i = e i + u i) (hy : Gz.mulVec yhat = z + o) :
    ∑ i, c i * (g ⬝ᵥ ehat i - u i) = a ⬝ᵥ (Gz.mulVec yhat - o) := by
  simp only [he, hy, add_sub_cancel_right, hrow]

/-- The edited rows say exactly that the unedited rows hold for the values the rows read,
`t_i := G t̂_i − u_i` and `z := G_z ŷ − o` (soundness-final.md E3). -/
theorem row_inner_iff {ι m n k kz : Type*} [Fintype ι] [Fintype n] [Fintype k] [Fintype kz]
    (A : Matrix m n R) (G : Matrix m k R) (Gz : Matrix n kz R) (c : ι → R)
    (u : ι → m → R) (that : ι → k → R) (o : n → R) (yhat : kz → R) :
    (∑ i, c i • (G.mulVec (that i) - u i) = A.mulVec (Gz.mulVec yhat - o)) ↔
      ∃ (t : ι → m → R) (z : n → R), (∀ i, G.mulVec (that i) = t i + u i) ∧
        Gz.mulVec yhat = z + o ∧ ∑ i, c i • t i = A.mulVec z := by
  constructor
  · intro h
    exact ⟨fun i ↦ G.mulVec (that i) - u i, Gz.mulVec yhat - o, fun i ↦ by simp, by simp, h⟩
  · rintro ⟨t, z, ht, hy, hrow⟩
    exact row_inner A G Gz c t u that z o yhat hrow ht hy

/-- (105′), (106′), (47′): `û = G⁻¹(B x + u)` gives `B x − G û = −u`. -/
theorem row_chain {m n k : Type*} [Fintype n] [Fintype k]
    (B : Matrix m n R) (G : Matrix m k R) (x : n → R) (uhat : k → R) (u : m → R)
    (h : G.mulVec uhat = B.mulVec x + u) : B.mulVec x - G.mulVec uhat = -u := by
  rw [h]
  abel

/-- (100′), (101′): the scalar row with target `v + ω(u)`. -/
theorem row_scalar {m k : Type*} [Fintype m] [Fintype k]
    (ω : m → R) (G : Matrix m k R) (e u : m → R) (ehat : k → R) (v : R)
    (hrow : ω ⬝ᵥ e = v) (he : G.mulVec ehat = e + u) : ω ⬝ᵥ G.mulVec ehat = v + ω ⬝ᵥ u := by
  rw [he, dotProduct_add, hrow]

/-- (81′), (86′) for a general gadget row `g`: subtracting the offset on plane 0 only subtracts
`g 0 * o` from the recomposed value, once. For `G_b`, `g a = b^a` and `g 0 = 1`. -/
theorem plane0_recompose {δ : ℕ} (hδ : 0 < δ) (g w : ℕ → R) (o : R) :
    ∑ a ∈ range δ, g a * (w a - if a = 0 then o else 0) = ∑ a ∈ range δ, g a * w a - g 0 * o := by
  simp [mul_sub, sum_sub_distrib, hδ]

theorem plane0_recompose_pow {δ : ℕ} (hδ : 0 < δ) (b : R) (w : ℕ → R) (o : R) :
    ∑ a ∈ range δ, b ^ a * (w a - if a = 0 then o else 0) = ∑ a ∈ range δ, b ^ a * w a - o := by
  rw [plane0_recompose hδ, pow_zero, one_mul]

/-- The matrix form for a general gadget `G`: the leaf correction `ū` with `G ū = o` turns the
row on the shifted digits into the row on `G ŷ − o`. -/
theorem row_leaf {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n R) (G : Matrix n k R) (yhat ubar : k → R) (o : n → R)
    (hu : G.mulVec ubar = o) : A.mulVec (G.mulVec (yhat - ubar)) = A.mulVec (G.mulVec yhat - o) := by
  rw [Matrix.mulVec_sub, hu]

/-- The vector `ū` of (125′): `o_u` at the plane-0 cell `p0 u`, zero elsewhere. -/
noncomputable def planeZero {X U : Type*} (p0 : U → X) (o : U → R) : X → R :=
  Function.extend p0 o 0

theorem sum_mul_planeZero {X U : Type*} [Fintype X] [Fintype U] {p0 : U → X}
    (hp : Function.Injective p0) (m : X → R) (o : U → R) :
    ∑ x, m x * planeZero p0 o x = ∑ u, m (p0 u) * o u := by
  refine (Fintype.sum_of_injective p0 hp _ _ (fun x hx ↦ ?_) (fun u ↦ ?_)).symm
  · rw [planeZero, Function.extend_apply' _ _ _ (by simpa using hx)]
    simp
  · rw [planeZero, hp.extend_apply]

/-- Lemma 3.5(b), the algebra: if the batched rows give `∑ m w + ∑ κ o = V` and the multiplier
at the plane-0 response cell is `m(π(u,0)) = −κ_u`, then `∑ m (w − ū) = V`. -/
theorem relation_shift {X U : Type*} [Fintype X] [Fintype U] {p0 : U → X}
    (hp : Function.Injective p0) (m w : X → R) (κ o : U → R) (V : R)
    (hm : ∀ u, m (p0 u) = -κ u) (hrows : ∑ x, m x * w x + ∑ u, κ u * o u = V) :
    ∑ x, m x * (w x - planeZero p0 o x) = V := by
  simp only [mul_sub, sum_sub_distrib, sum_mul_planeZero hp, hm]
  rw [← hrows]
  simp

end Rows

section Norm

variable {R : Type*} [CommRing R]

theorem sq_sum_range (n : ℕ) (x : ℕ → R) :
    (∑ a ∈ range n, x a) ^ 2
      = ∑ a ∈ range n, x a ^ 2 + 2 * ∑ a' ∈ range n, ∑ a ∈ range a', x a * x a' := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, add_sq, ih, ← sum_mul]
    ring

variable {U T : Type*}

/-- (86), (86′): the claim `p_{t,a,a′}` over the segment `I_t = blk⁻¹(t)`. -/
def pairClaim [Fintype U] [DecidableEq T] (blk : U → T) (z : ℕ → U → R) (t : T) (a a' : ℕ) : R :=
  ∑ u with blk u = t, z a u * z a' u

theorem block_sq (S : Finset U) (δ : ℕ) (b : R) (z : ℕ → U → R) :
    ∑ u ∈ S, (∑ a ∈ range δ, b ^ a * z a u) ^ 2
      = ∑ a ∈ range δ, b ^ (2 * a) * ∑ u ∈ S, z a u * z a u
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a', b ^ (a + a') * ∑ u ∈ S, z a u * z a' u := by
  have h1 : ∀ u, (∑ a ∈ range δ, b ^ a * z a u) ^ 2
      = ∑ a ∈ range δ, b ^ (2 * a) * (z a u * z a u)
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a', b ^ (a + a') * (z a u * z a' u) := by
    intro u
    rw [sq_sum_range]
    congr 1
    · exact sum_congr rfl fun a _ ↦ by ring
    · congr 1
      exact sum_congr rfl fun a' _ ↦ sum_congr rfl fun a _ ↦ by ring
  simp only [h1, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm]
    refine sum_congr rfl fun a' _ ↦ ?_
    rw [sum_comm]

/-- (88), (88′), Proposition 6.5′: the digit-expanded reconstruction equals `∑_u (∑_a b^a z_a(u))²`,
for any number of planes, any partition into segments and any commutative ring. -/
theorem norm_reconstruction [Fintype U] [Fintype T] [DecidableEq T] (blk : U → T) (δ : ℕ) (b : R)
    (z : ℕ → U → R) :
    ∑ t, (∑ a ∈ range δ, b ^ (2 * a) * pairClaim blk z t a a
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a', b ^ (a + a') * pairClaim blk z t a a')
      = ∑ u, (∑ a ∈ range δ, b ^ a * z a u) ^ 2 := by
  rw [← sum_fiberwise univ blk]
  exact sum_congr rfl fun t _ ↦ (block_sq _ δ b z).symm

/-- The planes of (86′) under convention count `k`: plane 0 carries `− k·o`. -/
def shifted (k : R) (w : ℕ → U → R) (o : U → R) : ℕ → U → R :=
  fun a u ↦ w a u - if a = 0 then k * o u else 0

/-- (81′), (82′), (88′) and the first claim of 6.4: the reconstruction on the planes with
`k·o` subtracted on plane 0 is `∑_u ((G_b ŷ)_u − k·o_u)²`. Convention N is `k = 1`. -/
theorem shifted_norm_reconstruction [Fintype U] [Fintype T] [DecidableEq T] (blk : U → T) {δ : ℕ}
    (hδ : 0 < δ) (b k : R) (w : ℕ → U → R) (o : U → R) :
    ∑ t, (∑ a ∈ range δ, b ^ (2 * a) * pairClaim blk (shifted k w o) t a a
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a',
            b ^ (a + a') * pairClaim blk (shifted k w o) t a a')
      = ∑ u, (∑ a ∈ range δ, b ^ a * w a u - k * o u) ^ 2 := by
  rw [norm_reconstruction]
  refine sum_congr rfl fun u _ ↦ ?_
  have := plane0_recompose_pow hδ b (fun a ↦ w a u) (k * o u)
  simp only [shifted]
  rw [this]

/-- Proposition G3 step 5 at `k = 1`: the reconstruction is `∑_u (G_b ŷ − o)_u²`. -/
theorem g3_reconstruction [Fintype U] [Fintype T] [DecidableEq T] (blk : U → T) {δ : ℕ}
    (hδ : 0 < δ) (b : R) (w : ℕ → U → R) (o : U → R) :
    ∑ t, (∑ a ∈ range δ, b ^ (2 * a) * pairClaim blk (shifted 1 w o) t a a
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a',
            b ^ (a + a') * pairClaim blk (shifted 1 w o) t a a')
      = ∑ u, (∑ a ∈ range δ, b ^ a * w a u - o u) ^ 2 := by
  simpa using shifted_norm_reconstruction blk hδ b 1 w o

/-- Lemma 3.7 step 3: with honest digits `G_b ŷ = z + o` the reconstruction is `‖z‖²`. -/
theorem honest_reconstruction [Fintype U] [Fintype T] [DecidableEq T] (blk : U → T) {δ : ℕ}
    (hδ : 0 < δ) (b : R) (w : ℕ → U → R) (z o : U → R)
    (hy : ∀ u, ∑ a ∈ range δ, b ^ a * w a u = z u + o u) :
    ∑ t, (∑ a ∈ range δ, b ^ (2 * a) * pairClaim blk (shifted 1 w o) t a a
        + 2 * ∑ a' ∈ range δ, ∑ a ∈ range a',
            b ^ (a + a') * pairClaim blk (shifted 1 w o) t a a')
      = ∑ u, z u ^ 2 := by
  rw [g3_reconstruction blk hδ]
  exact sum_congr rfl fun u _ ↦ by rw [hy]; ring

/-- Lemma 6.4′, size: an inner product over a segment of limbs bounded by `B_a`, `B_{a′}`. -/
theorem abs_claim_le (S : Finset U) (x y : U → ℤ) {Ba Ba' : ℤ}
    (hx : ∀ u ∈ S, |x u| ≤ Ba) (hy : ∀ u ∈ S, |y u| ≤ Ba') :
    |∑ u ∈ S, x u * y u| ≤ #S * (Ba * Ba') := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun u hu ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (hx u hu) (hy u hu) (abs_nonneg _) ((abs_nonneg _).trans (hx u hu))

/-- Lemma 6.4′, unique lift: two integers of absolute value at most `B` with `2B < q` and the
same residue are equal. So (87′) makes the centred lift `p̄′` the integer inner product. -/
theorem eq_of_abs_le_of_cast_eq {q : ℕ} {B p p' : ℤ} (hp : |p| ≤ B) (hp' : |p'| ≤ B)
    (hq : 2 * B < q) (h : (p : ZMod q) = (p' : ZMod q)) : p = p' := by
  have hd : (q : ℤ) ∣ p' - p := (ZMod.intCast_eq_intCast_iff_dvd_sub p p' q).1 h
  have habs : |p' - p| < q := by
    have := abs_sub p' p
    linarith
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- (87′) at C1: `4096 · 63 · 63 = 16,257,024` and twice it is below `q = 2^32 − 99`. -/
theorem r7_no_wrap : (4096 : ℤ) * (63 * 63) = 16257024 ∧ (2 : ℤ) * 16257024 < 2 ^ 32 - 99 := by
  norm_num

/-- (84′) and Proposition G3 step 6 at `b = 64`: `|z_u^Z| ≤ 63 + 64·32 = 2111 < q/2`. -/
theorem abs_response_le {d0 d1 o : ℤ} (h0 : |d0 - o| ≤ 63) (h1 : |d1| ≤ 32) :
    |d0 - o + 64 * d1| ≤ 2111 ∧ (2 : ℤ) * 2111 < 2 ^ 32 - 99 := by
  rw [abs_le] at h0 h1 ⊢
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- Lemma 3.7 step 4 and Section 6.4: with `s = 1` for a shifted binding and `l = 1` for a
subtracting leaf, the value the leaf uses is the evaluation of the extension of `z_0 − (s+l)·o`.
`e x` stands for `eq̃(r_virt, x)`. -/
theorem leaf_value {X : Type*} [Fintype X] (e z0 o : X → R) (s l : R) :
    (∑ x, e x * z0 x - s * ∑ x, e x * o x) - l * ∑ x, e x * o x
      = ∑ x, e x * (z0 x - (s + l) * o x) := by
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sub_sub, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ ↦ by ring

/-- (92), Lemma 3.7 step 5: the binding identity for the honest `ẑ_a = ∑_u eq̃(r_v,u) w(π(u,a))`. -/
theorem binding [Fintype U] (δ : ℕ) (η : R) (e : U → R) (w : ℕ → U → R) :
    ∑ a ∈ range δ, η ^ (a + 1) * ∑ u, e u * w a u
      = ∑ u, ∑ a ∈ range δ, η ^ (a + 1) * e u * w a u := by
  simp only [mul_sum, mul_assoc]
  rw [sum_comm]

/-- Section 6.4: the sibling difference does not see `k·o`, for every `k` and every gadget. -/
theorem sibling_difference {n kz : Type*} [Fintype kz] (G : Matrix n kz R) (y1 y0 : kz → R)
    (o : n → R) (k : R) :
    (G.mulVec y1 - k • o) - (G.mulVec y0 - k • o) = G.mulVec (y1 - y0) := by
  rw [Matrix.mulVec_sub]
  abel

/-- Section 6.4: two accepted siblings under one convention `k`, each certified with
`‖G ŷ − k·o‖² ≤ S`, differ by a vector of squared norm at most `4 S`. -/
theorem sibling_norm {n kz : Type*} [Fintype n] [Fintype kz] (G : Matrix n kz ℤ)
    (y1 y0 : kz → ℤ) (o : n → ℤ) (k S : ℤ)
    (h1 : ∑ u, (G.mulVec y1 u - k * o u) ^ 2 ≤ S) (h0 : ∑ u, (G.mulVec y0 u - k * o u) ^ 2 ≤ S) :
    ∑ u, (G.mulVec (y1 - y0) u) ^ 2 ≤ 4 * S := by
  have hpt : ∀ u, (G.mulVec (y1 - y0) u) ^ 2
      ≤ 2 * (G.mulVec y1 u - k * o u) ^ 2 + 2 * (G.mulVec y0 u - k * o u) ^ 2 := by
    intro u
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    nlinarith [sq_nonneg (G.mulVec y1 u - k * o u + (G.mulVec y0 u - k * o u))]
  calc ∑ u, (G.mulVec (y1 - y0) u) ^ 2
      ≤ ∑ u, (2 * (G.mulVec y1 u - k * o u) ^ 2 + 2 * (G.mulVec y0 u - k * o u) ^ 2) :=
        sum_le_sum fun u _ ↦ hpt u
    _ = 2 * ∑ u, (G.mulVec y1 u - k * o u) ^ 2 + 2 * ∑ u, (G.mulVec y0 u - k * o u) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 4 * S := by linarith

end Norm

section Fused

variable {R : Type*} [CommRing R] {X : Type*}

/-- Lemma 3.6: the binary sum vanishes when `eq̃_Ibin` is supported on `I_bin` and the honest
cells of `I_bin` hold `0` or `−1`. -/
theorem binary_sum_eq_zero [Fintype X] (I : Finset X) (eqI w : X → R)
    (hsupp : ∀ x ∉ I, eqI x = 0) (hbin : ∀ x ∈ I, w x = 0 ∨ w x = -1) :
    ∑ x, eqI x * (w x * (w x + 1)) = 0 := by
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ I
  · rcases hbin x hx with h | h <;> simp [h]
  · simp [hsupp x hx]

/-- Lemma 3.8, the claim of (125′): the sum of `g` is `V^Q + C_bind + γ·s_claim`. `ζ_bin`
contributes nothing and `γ` multiplies `s_claim` only. -/
theorem fused_claim [Fintype X] (I : Finset X) (m mbind eqv eqI w ubar : X → R) (γ ζ V C s : R)
    (hrel : ∑ x, m x * (w x - ubar x) = V) (hbind : ∑ x, mbind x * w x = C)
    (hs : ∑ x, eqv x * (w x * (w x + 1)) = s)
    (hsupp : ∀ x ∉ I, eqI x = 0) (hbin : ∀ x ∈ I, w x = 0 ∨ w x = -1) :
    ∑ x, (m x * (w x - ubar x) + mbind x * w x
        + (γ * eqv x + ζ * eqI x) * (w x * (w x + 1))) = V + C + γ * s := by
  have h0 := binary_sum_eq_zero I eqI w hsupp hbin
  have hsplit : ∀ x, (γ * eqv x + ζ * eqI x) * (w x * (w x + 1))
      = γ * (eqv x * (w x * (w x + 1))) + ζ * (eqI x * (w x * (w x + 1))) := fun x ↦ by ring
  simp only [hsplit, sum_add_distrib, ← mul_sum, hrel, hbind, hs, h0]
  ring

/-- The claim of (125′) without the binding (L2 and L3). -/
theorem fused_claim_no_binding [Fintype X] (I : Finset X) (m eqv eqI w ubar : X → R)
    (γ ζ V s : R) (hrel : ∑ x, m x * (w x - ubar x) = V)
    (hs : ∑ x, eqv x * (w x * (w x + 1)) = s)
    (hsupp : ∀ x ∉ I, eqI x = 0) (hbin : ∀ x ∈ I, w x = 0 ∨ w x = -1) :
    ∑ x, (m x * (w x - ubar x) + (γ * eqv x + ζ * eqI x) * (w x * (w x + 1))) = V + γ * s := by
  have := fused_claim I m 0 eqv eqI w ubar γ ζ V 0 s hrel (by simp) hs hsupp hbin
  simpa using this

/-- Lemma 3.8, the misplaced `γ`: the two last-round values differ by
`(γ − 1)·ζ_bin·eq̃_Ibin·v(v+1)`. -/
theorem misplaced_gamma (γ ζ e eI v : R) :
    γ * (e + ζ * eI) * (v * (v + 1)) - (γ * e + ζ * eI) * (v * (v + 1))
      = (γ - 1) * ζ * (eI * (v * (v + 1))) := by
  ring

/-- Over a field the two last-round values differ exactly when `γ ≠ 1`, `ζ_bin ≠ 0` and
`eq̃_Ibin·v(v+1) ≠ 0`. -/
theorem misplaced_gamma_ne {F : Type*} [Field F] (γ ζ e eI v : F) :
    γ * (e + ζ * eI) * (v * (v + 1)) ≠ (γ * e + ζ * eI) * (v * (v + 1)) ↔
      γ ≠ 1 ∧ ζ ≠ 0 ∧ eI * (v * (v + 1)) ≠ 0 := by
  rw [← sub_ne_zero, misplaced_gamma, mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero, and_assoc]

end Fused

#print axioms recompose_add_carry
#print axioms carry_eq_zero
#print axioms recompose_digit
#print axioms inRange_recompose
#print axioms offset_recompose_int
#print axioms lift_inRange
#print axioms offset_recompose_zmod
#print axioms offset_recompose_lift
#print axioms abs_digit_le
#print axioms abs_lowDigit_sub_le
#print axioms top_add_window
#print axioms top_add_offset_bounds
#print axioms top_digit_range
#print axioms two_digit
#print axioms c1_depths
#print axioms c1_intervals
#print axioms row_inner
#print axioms row_eval
#print axioms row_inner_iff
#print axioms row_chain
#print axioms row_scalar
#print axioms plane0_recompose
#print axioms row_leaf
#print axioms sum_mul_planeZero
#print axioms relation_shift
#print axioms norm_reconstruction
#print axioms shifted_norm_reconstruction
#print axioms g3_reconstruction
#print axioms honest_reconstruction
#print axioms abs_claim_le
#print axioms eq_of_abs_le_of_cast_eq
#print axioms r7_no_wrap
#print axioms abs_response_le
#print axioms leaf_value
#print axioms binding
#print axioms sibling_difference
#print axioms sibling_norm
#print axioms binary_sum_eq_zero
#print axioms fused_claim
#print axioms fused_claim_no_binding
#print axioms misplaced_gamma
#print axioms misplaced_gamma_ne

end Accept
