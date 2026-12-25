import Mathlib

/-! The open hypothesis of the L4 entry row: `NormLaw (z3 bl3 s)` for the model's L3 fold, that is,
Steps 4 and 5 of `offset/completeness-v2.md` Lemma 5.4, and from it `C1.Row4in` with no hypothesis.

`lean-check.sh` checks one file, so `l3norm/build.sh` copies these blocks by line range, with
identical text: `L4Entry.lean` (all of it: the digit laws, `Chain.FinProb`, Bernstein, Lemma 5.4
under the coupled law, the `Model.lean` definitions and `row4in_of_normLaw`), the body of
`FieldDigits.lean` (namespace `FieldDigits`), `packenergy/part1_pack.lean` (the packing matrix `pc`
and its two Gram identities) and `Colex.lean` (the `TopRows` mask law and namespace `ColexLaw`).
The new text starts at `namespace AkitaOffset.L3`. -/

open Finset


namespace OffsetDigit

/-- Half of the base, `h = b / 2`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit `((x + h) mod b) - h`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Top digit, so that `x = lowDigit b x + b * top b x`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

/-- The `b` balanced offsets `[-h, h)`. -/
def offsets (b : ℕ) : Finset ℤ := Ico (-half b) (half b)

variable {b : ℕ}

theorem two_mul_half (hb : Even b) : 2 * half b = b := by
  obtain ⟨k, rfl⟩ := hb
  unfold half
  omega

theorem card_offsets (hb : Even b) : #(offsets b) = b := by
  have h2 := two_mul_half hb
  rw [offsets, Int.card_Ico]
  omega

theorem lowDigit_modEq (x : ℤ) : lowDigit b x ≡ x [ZMOD b] := by
  have h := (Int.mod_modEq (x + half b) b).sub_right (half b)
  simpa [lowDigit] using h

theorem lowDigit_congr {x y : ℤ} (h : x ≡ y [ZMOD b]) : lowDigit b x = lowDigit b y := by
  unfold lowDigit
  rw [show (x + half b) % b = (y + half b) % b from h.add_right _]

theorem lowDigit_mem (hb : Even b) (hb0 : 0 < b) (x : ℤ) : lowDigit b x ∈ offsets b := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have h1 := Int.emod_nonneg (x + half b) hb'.ne'
  have h3 := Int.emod_lt_of_pos (x + half b) hb'
  simp only [offsets, lowDigit, mem_Ico]
  constructor <;> linarith

theorem lowDigit_of_mem (hb : Even b) {d : ℤ} (hd : d ∈ offsets b) : lowDigit b d = d := by
  have h2 := two_mul_half hb
  simp only [offsets, mem_Ico] at hd
  unfold lowDigit
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

/-- D1: the shifted low digit `u ↦ lowDigit b (x + u)` permutes the offsets. -/
theorem lowDigit_bijOn (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    Set.BijOn (fun u ↦ lowDigit b (x + u)) (offsets b) (offsets b) := by
  refine Set.InvOn.bijOn (f' := fun d ↦ lowDigit b (d - x)) ⟨?_, ?_⟩
    (fun _ _ ↦ lowDigit_mem hb hb0 _) (fun _ _ ↦ lowDigit_mem hb hb0 _)
  · intro u hu
    have h := (lowDigit_modEq (b := b) (x + u)).sub_right x
    rw [add_sub_cancel_left] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hu]
  · intro d hd
    have h := (lowDigit_modEq (b := b) (d - x)).add_left x
    rw [add_sub_cancel] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hd]

theorem sum_lowDigit {M : Type*} [AddCommMonoid M] (hb : Even b) (hb0 : 0 < b) (x : ℤ)
    (f : ℤ → M) : ∑ u ∈ offsets b, f (lowDigit b (x + u)) = ∑ d ∈ offsets b, f d :=
  let h := lowDigit_bijOn hb hb0 x
  sum_nbij _ (fun _ hu ↦ h.mapsTo hu) h.injOn h.surjOn (fun _ _ ↦ rfl)

theorem six_mul_sum_range_sq (n : ℕ) (c : ℤ) :
    6 * ∑ k ∈ range n, ((k : ℤ) - c) ^ 2
      = (n - 1) * n * (2 * n - 1) - 6 * c * n * (n - 1) + 6 * n * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem twelve_mul_sum_sq (hb : Even b) : 12 * ∑ d ∈ offsets b, d ^ 2 = b * (b ^ 2 + 2) := by
  have h2 := two_mul_half hb
  have hn : (half b - -half b).toNat = b := by omega
  have hsum : ∑ d ∈ offsets b, d ^ 2 = ∑ k ∈ range b, ((k : ℤ) - half b) ^ 2 := by
    rw [offsets, Int.Ico_eq_finset_map, sum_map, hn]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
    ring
  have h6 := six_mul_sum_range_sq b (half b)
  rw [hsum]
  rw [← h2] at h6 ⊢
  linarith

/-- D1 corollary: the second moment of the shifted low digit does not depend on `x`. -/
theorem twelve_mul_sum_lowDigit_sq (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    12 * ∑ u ∈ offsets b, lowDigit b (x + u) ^ 2 = b * (b ^ 2 + 2) := by
  rw [sum_lowDigit hb hb0 x (· ^ 2), twelve_mul_sum_sq hb]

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

theorem top_add_offset (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m + if half b - r ≤ u then 1 else 0 := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  simp only [offsets, mem_Ico] at hu
  rw [top_eq hb0, hx, show b * m + r + u + half b = r + u + half b + b * m by ring,
    Int.add_mul_ediv_left _ _ hb'.ne', add_comm m]
  congr 1
  split_ifs with h
  · exact ((Int.ediv_emod_unique (r := r + u + half b - b) (q := 1) hb').2
      ⟨by ring, by linarith, by linarith⟩).1
  · exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)

/-- D2: over the offsets the top digit takes only the values `m` and `m + 1`. -/
theorem top_add_offset_cases (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m ∨ top b (x + u) = m + 1 := by
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs <;> simp

theorem card_filter_le (hb : Even b) {r : ℤ} (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | half b - r ≤ u} : ℤ) = r := by
  have h2 := two_mul_half hb
  rw [offsets, Ico_filter_le, max_eq_right (by linarith), Int.card_Ico]
  omega

/-- D2: the top digit equals `m + 1` for exactly `r` of the `b` offsets. -/
theorem card_top_succ (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | top b (x + u) = m + 1} : ℤ) = r := by
  rw [← card_filter_le hb hr0 hrb]
  congr 2
  refine filter_congr fun u hu ↦ ?_
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs with h <;> simp [h]

/-- D2 closed form: `∑ top² = (b - r) m² + r (m + 1)²`. -/
theorem sum_top_sq (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    ∑ u ∈ offsets b, top b (x + u) ^ 2 = b * m ^ 2 + r * (2 * m + 1) := by
  calc ∑ u ∈ offsets b, top b (x + u) ^ 2
      = ∑ u ∈ offsets b, (m ^ 2 + (2 * m + 1) * if half b - r ≤ u then 1 else 0) :=
        sum_congr rfl fun u hu ↦ by
          rw [top_add_offset hb hb0 hx hr0 hrb hu]
          split_ifs <;> ring
    _ = b * m ^ 2 + r * (2 * m + 1) := by
        rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole, card_filter_le hb hr0 hrb,
          card_offsets hb, nsmul_eq_mul]
        ring

/-- D2 bound: the mean of `top²` over the offsets is at most `x² / b² + 1 / 4`. -/
theorem sum_top_sq_le (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    4 * b ^ 2 * ∑ u ∈ offsets b, top b (x + u) ^ 2 ≤ b * (4 * x ^ 2 + b ^ 2) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have key : ∀ m r : ℤ, 0 ≤ r → r < b →
      4 * b ^ 2 * ∑ u ∈ offsets b, top b (b * m + r + u) ^ 2
        ≤ b * (4 * (b * m + r) ^ 2 + b ^ 2) := by
    intro m r hr0 hrb
    rw [sum_top_sq hb hb0 rfl hr0 hrb]
    nlinarith [mul_nonneg hb'.le (sq_nonneg ((b : ℤ) - 2 * r))]
  have := key (x / b) (x % b) (Int.emod_nonneg _ hb'.ne') (Int.emod_lt_of_pos _ hb')
  rwa [Int.mul_ediv_add_emod] at this


end OffsetDigit

open scoped Classical

noncomputable section

namespace Chain

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- Expectation. -/
def E (X : Ω → ℝ) : ℝ := ∑ ω, P.w ω * X ω

/-- Probability of an event. -/
def Pr (A : Ω → Prop) : ℝ := P.E fun ω => if A ω then 1 else 0

lemma E_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.E X ≤ P.E Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

lemma E_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ P.E X :=
  sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

lemma E_const (c : ℝ) : P.E (fun _ => c) = c := by
  simp [E, ← sum_mul, P.sum_one]

lemma E_add (X Y : Ω → ℝ) : P.E (fun ω => X ω + Y ω) = P.E X + P.E Y := by
  simp [E, mul_add, sum_add_distrib]

lemma E_sub (X Y : Ω → ℝ) : P.E (fun ω => X ω - Y ω) = P.E X - P.E Y := by
  simp [E, mul_sub, sum_sub_distrib]

lemma E_const_mul (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => c * X ω) = c * P.E X := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

lemma E_mul_const (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => X ω * c) = P.E X * c := by
  simp only [E, sum_mul]
  exact sum_congr rfl fun ω _ => by ring

lemma E_sum {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) :
    P.E (fun ω => ∑ i, X i ω) = ∑ i, P.E (X i) := by
  simp only [E, mul_sum]
  exact sum_comm

lemma E_le_of_le {X : Ω → ℝ} {c : ℝ} (h : ∀ ω, X ω ≤ c) : P.E X ≤ c :=
  (P.E_mono h).trans_eq (P.E_const c)

lemma Pr_nonneg (A : Ω → Prop) : 0 ≤ P.Pr A :=
  P.E_nonneg fun ω => by split_ifs <;> norm_num

lemma Pr_le_one (A : Ω → Prop) : P.Pr A ≤ 1 :=
  P.E_le_of_le fun ω => by split_ifs <;> norm_num

lemma Pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.Pr A ≤ P.Pr B :=
  P.E_mono fun ω => by
    by_cases hA : A ω
    · simp [hA, h ω hA]
    · simp only [hA, ↓reduceIte]
      split_ifs <;> norm_num

lemma E_one_sub_indicator (A : Ω → Prop) :
    P.E (fun ω => 1 - if A ω then (1 : ℝ) else 0) = 1 - P.Pr A := by
  rw [E_sub, E_const]
  rfl

lemma Pr_not (A : Ω → Prop) : P.Pr (fun ω => ¬ A ω) = 1 - P.Pr A := by
  rw [← E_one_sub_indicator]
  unfold Pr
  congr 1
  funext ω
  by_cases hA : A ω <;> simp [hA]

/-- Finite union bound. -/
theorem Pr_exists_le {ι : Type*} [Fintype ι] (A : ι → Ω → Prop) :
    P.Pr (fun ω => ∃ i, A i ω) ≤ ∑ i, P.Pr (A i) := by
  unfold Pr
  rw [← E_sum]
  refine P.E_mono fun ω => ?_
  have h0 : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ if A i ω then 1 else 0 := fun i _ => by
    split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc (1 : ℝ) = if A i ω then 1 else 0 := by simp [hi]
      _ ≤ ∑ j, if A j ω then (1 : ℝ) else 0 := single_le_sum h0 (mem_univ i)
  · exact sum_nonneg h0

theorem Pr_or_le (A B : Ω → Prop) : P.Pr (fun ω => A ω ∨ B ω) ≤ P.Pr A + P.Pr B := by
  unfold Pr
  rw [← E_add]
  refine P.E_mono fun ω => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- Union bound for an event covered by finitely many events with individual bounds. This is the
probability step of completeness-v2.md Lemma 4.4 (`Pr[R_n | 𝒢] ≤ B`, `B` the sum of the rows)
and of the counts `Pr[Pow] ≤ 6,419,200·e^-128`, `Pr[Pre] ≤ M_0·2^-161`. -/
theorem Pr_le_sum_of_cover {ι : Type*} [Fintype ι] (R : Ω → Prop) (Ev : ι → Ω → Prop)
    (b : ι → ℝ) (hcover : ∀ ω, R ω → ∃ i, Ev i ω) (hb : ∀ i, P.Pr (Ev i) ≤ b i) :
    P.Pr R ≤ ∑ i, b i :=
  (P.Pr_mono hcover).trans ((P.Pr_exists_le Ev).trans (sum_le_sum fun i _ => hb i))

theorem Pr_le_card_mul_of_cover {ι : Type*} [Fintype ι] (R : Ω → Prop) (Ev : ι → Ω → Prop)
    (c : ℝ) (hcover : ∀ ω, R ω → ∃ i, Ev i ω) (hc : ∀ i, P.Pr (Ev i) ≤ c) :
    P.Pr R ≤ Fintype.card ι * c := by
  have h := P.Pr_le_sum_of_cover R Ev (fun _ => c) hcover hc
  simpa using h

/-- Identical-until-bad, the step used twice in completeness-final.md Lemma 1.1. -/
theorem abs_Pr_sub_le_bad (A₁ A₂ Bad : Ω → Prop) (h : ∀ ω, ¬ Bad ω → (A₁ ω ↔ A₂ ω)) :
    |P.Pr A₁ - P.Pr A₂| ≤ P.Pr Bad := by
  have h1 : P.Pr A₁ ≤ P.Pr A₂ + P.Pr Bad :=
    (P.Pr_mono fun ω hω => by
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl ((h ω hb).1 hω)).trans (P.Pr_or_le A₂ Bad)
  have h2 : P.Pr A₂ ≤ P.Pr A₁ + P.Pr Bad :=
    (P.Pr_mono fun ω hω => by
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl ((h ω hb).2 hω)).trans (P.Pr_or_le A₁ Bad)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Markov's inequality, as used for "Markov over the state" (completeness-v2.md 7.4) and for
`Q > 1024 q` (Lemma 5.4 Step 6). -/
theorem markov (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    P.Pr (fun ω => t ≤ X ω) ≤ P.E X / t := by
  have h : P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => X ω * t⁻¹) := P.E_mono fun ω => by
    split_ifs with hω
    · rw [← div_eq_mul_inv, le_div_iff₀ ht]
      linarith
    · exact mul_nonneg (hX ω) (inv_nonneg.2 ht.le)
  rwa [E_mul_const, ← div_eq_mul_inv] at h

/-- One-sided Chebyshev (Cantelli) in the form used in completeness-v2.md Lemma 5.4 Steps 3
and 6: `E X = 0` (here `E X ≤ 0` suffices) and `E X² ≤ V` give `Pr[X ≥ t] ≤ V / (V + t²)`. -/
theorem cantelli (X : Ω → ℝ) {V t : ℝ} (hmean : P.E X ≤ 0) (hsq : P.E (fun ω => X ω ^ 2) ≤ V)
    (ht : 0 < t) : P.Pr (fun ω => t ≤ X ω) ≤ V / (V + t ^ 2) := by
  have hV : 0 ≤ V := (P.E_nonneg fun ω => sq_nonneg (X ω)).trans hsq
  set u : ℝ := V / t with hu
  have hu0 : 0 ≤ u := div_nonneg hV ht.le
  have htu : 0 < t + u := by linarith
  have h1 : P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => (X ω + u) ^ 2 * ((t + u) ^ 2)⁻¹) :=
    P.E_mono fun ω => by
      split_ifs with hω
      · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      · positivity
  have h2 : P.E (fun ω => (X ω + u) ^ 2) ≤ V + u ^ 2 := by
    have hexp : (fun ω => (X ω + u) ^ 2) = fun ω => X ω ^ 2 + (2 * u * X ω + u ^ 2) := by
      funext ω
      ring
    rw [hexp, E_add, E_add, E_const_mul, E_const]
    nlinarith
  have h3 : (V + u ^ 2) * ((t + u) ^ 2)⁻¹ = V / (V + t ^ 2) := by
    rw [hu]
    have hpos : 0 < V + t ^ 2 := by positivity
    field_simp
    ring
  calc P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => (X ω + u) ^ 2) * ((t + u) ^ 2)⁻¹ := by
        rwa [E_mul_const] at h1
    _ ≤ (V + u ^ 2) * ((t + u) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = V / (V + t ^ 2) := h3

/-- The strict form printed in the document, `Pr[X > t] ≤ V / (V + t²)`. -/
theorem cantelli_strict (X : Ω → ℝ) {V t : ℝ} (hmean : P.E X = 0)
    (hsq : P.E (fun ω => X ω ^ 2) ≤ V) (ht : 0 < t) :
    P.Pr (fun ω => t < X ω) ≤ V / (V + t ^ 2) :=
  (P.Pr_mono fun _ h => le_of_lt h).trans (P.cantelli X hmean.le hsq ht)

section Products

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Draw `a` from `P`, then `b` from the kernel `Q a`. -/
def prod (P : FinProb α) (Q : α → FinProb β) : FinProb (α × β) where
  w p := P.w p.1 * (Q p.1).w p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((Q p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, sum_one]

lemma E_prod (P : FinProb α) (Q : α → FinProb β) (X : α × β → ℝ) :
    (P.prod Q).E X = P.E fun a => (Q a).E fun b => X (a, b) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma Pr_prod (P : FinProb α) (Q : α → FinProb β) (A : α × β → Prop) :
    (P.prod Q).Pr A = P.E fun a => (Q a).Pr fun b => A (a, b) :=
  E_prod P Q _

lemma E_comm (P : FinProb α) (Q : FinProb β) (X : α → β → ℝ) :
    P.E (fun a => Q.E fun b => X a b) = Q.E fun b => P.E fun a => X a b := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Independent coordinates with laws `Q i`. -/
def pi (Q : ι → FinProb D) : FinProb (ι → D) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset D)) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

/-- Independent events on independent coordinates multiply. -/
theorem Pr_pi_forall (Q : ι → FinProb D) (A : ι → D → Prop) :
    (pi Q).Pr (fun x => ∀ i, A i (x i)) = ∏ i, (Q i).Pr (A i) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset D))
    fun i d => (Q i).w d * if A i d then (1 : ℝ) else 0
  simp only [Fintype.piFinset_univ] at h
  unfold Pr E
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  simp only [pi, prod_mul_distrib]
  congr 1
  by_cases hall : ∀ i, A i (x i)
  · simp only [hall, ↓reduceIte, implies_true, prod_const_one]
  · simp only [hall, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.1 hall
    exact (prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])).symm

end Products

end FinProb

open FinProb

section Transfer

variable {G D : Type*} [Fintype G] [Fintype D] {N : ℕ}

/-- The model of completeness-v2.md Lemma 4.2: `g` is the `𝒢`-history, and given `g` the oracle
restrictions `x n` to the disjoint input sets `D_n` are independent with laws `ν n g`. -/
def chainSpace (μ : FinProb G) (ν : Fin N → G → FinProb D) : FinProb (G × (Fin N → D)) :=
  μ.prod fun g => FinProb.pi fun n => ν n g

/-- Product bound: if every chain fails with conditional probability at most `B` for every
`𝒢`-history, all `N` chains fail with probability at most `B ^ N`. -/
theorem Pr_all_chains_fail_le (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (R : Fin N → G → D → Prop) {B : ℝ} (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B) :
    (chainSpace μ ν).Pr (fun p => ∀ n, R n p.1 (p.2 n)) ≤ B ^ N := by
  unfold chainSpace
  rw [Pr_prod]
  refine μ.E_le_of_le fun g => ?_
  rw [Pr_pi_forall (fun n => ν n g) (fun n => R n g)]
  calc ∏ n, (ν n g).Pr (R n g) ≤ ∏ _n : Fin N, B :=
        by
          gcongr with n _
          · exact fun n _ => (ν n g).Pr_nonneg _
          · exact hB n g
    _ = B ^ N := by simp

/-- completeness-v2.md Corollary 4.3 with Lemma 4.1 as the hypothesis `hincl` and Lemma 4.2 as
the shape of the space. `Pow` and `Pre` may read every coordinate. -/
theorem transfer (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (abort Pow Pre : G × (Fin N → D) → Prop) (R : Fin N → G → D → Prop) {B : ℝ}
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B) :
    (chainSpace μ ν).Pr abort
      ≤ (chainSpace μ ν).Pr Pow + (chainSpace μ ν).Pr Pre + B ^ N := by
  have h1 := (chainSpace μ ν).Pr_mono hincl
  have h2 := (chainSpace μ ν).Pr_or_le Pow fun p => Pre p ∨ ∀ n, R n p.1 (p.2 n)
  have h3 := (chainSpace μ ν).Pr_or_le Pre fun p => ∀ n, R n p.1 (p.2 n)
  have h4 := Pr_all_chains_fail_le μ ν R hB
  linarith

/-- Assembly of completeness-final.md Theorem 8.1. `PM` is the model `M` and `chainSpace μ ν` is
`M*`. The hypothesis `hmodel` is Lemma 1.1 with `X = {abort}`. -/
theorem epsilon_bound {ΩM : Type*} [Fintype ΩM] (PM : FinProb ΩM) (abortM : ΩM → Prop)
    (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (abort Pow Pre : G × (Fin N → D) → Prop) (R : Fin N → G → D → Prop)
    {B εpow εpre εsamp εcoll : ℝ}
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B)
    (hpow : (chainSpace μ ν).Pr Pow ≤ εpow)
    (hpre : (chainSpace μ ν).Pr Pre ≤ εpre)
    (hmodel : |PM.Pr abortM - (chainSpace μ ν).Pr abort| ≤ εcoll + εsamp) :
    PM.Pr abortM ≤ B ^ N + εpow + εpre + εsamp + εcoll := by
  have h := transfer μ ν abort Pow Pre R hincl hB
  have h' := (abs_sub_le_iff.1 hmodel).1
  linarith

/-- Theorem 8.1 with the document's constants: 256 chains and `εpre = M₀ · 2^-161`. -/
theorem epsilon_bound_256 {ΩM : Type*} [Fintype ΩM] (PM : FinProb ΩM) (abortM : ΩM → Prop)
    (μ : FinProb G) (ν : Fin 256 → G → FinProb D)
    (abort Pow Pre : G × (Fin 256 → D) → Prop) (R : Fin 256 → G → D → Prop)
    {B εpow εsamp εcoll : ℝ} (M₀ : ℕ)
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B)
    (hpow : (chainSpace μ ν).Pr Pow ≤ εpow)
    (hpre : (chainSpace μ ν).Pr Pre ≤ M₀ * (2 : ℝ)⁻¹ ^ 161)
    (hmodel : |PM.Pr abortM - (chainSpace μ ν).Pr abort| ≤ εcoll + εsamp) :
    PM.Pr abortM ≤ B ^ 256 + εpow + M₀ * (2 : ℝ)⁻¹ ^ 161 + εsamp + εcoll :=
  epsilon_bound PM abortM μ ν abort Pow Pre R hincl hB hpow hpre hmodel

end Transfer

section FirstAdmitted

/-- `f (ω_{k*}) · 1{k* exists}` for the first admitted index `k*` of the attempts `x`. -/
def sel {W : Type*} (adm : W → Prop) (f : W → ℝ) : (K : ℕ) → (Fin K → W) → ℝ
  | 0, _ => 0
  | K + 1, x => if adm (x 0) then f (x 0) else sel adm f K (Fin.tail x)

theorem sel_of_first {W : Type*} (adm : W → Prop) (f : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W) (k : Fin K), adm (x k) → (∀ j, j < k → ¬ adm (x j)) →
      sel adm f K x = f (x k)
  | 0, _, k, _, _ => k.elim0
  | K + 1, x, k, hk, hlt => by
    refine Fin.cases ?_ (fun j => ?_) k (motive := fun k =>
      adm (x k) → (∀ j, j < k → ¬ adm (x j)) → sel adm f (K + 1) x = f (x k)) hk hlt
    · intro h0 _
      simp [sel, h0]
    · intro hj hltj
      have h0 : ¬ adm (x 0) := hltj 0 (Fin.succ_pos j)
      simp only [sel]
      simp only [h0, ↓reduceIte]
      exact sel_of_first adm f K (Fin.tail x) j hj fun i hi =>
        hltj i.succ (Fin.succ_lt_succ_iff.2 hi)

theorem sel_of_none {W : Type*} (adm : W → Prop) (f : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W), (∀ j, ¬ adm (x j)) → sel adm f K x = 0
  | 0, _, _ => rfl
  | K + 1, x, h => by
    simp only [sel]
    simp only [h 0, ↓reduceIte]
    exact sel_of_none adm f K (Fin.tail x) fun j => h j.succ

theorem sel_add {W : Type*} (adm : W → Prop) (f g : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W),
      sel adm (fun ω => f ω + g ω) K x = sel adm f K x + sel adm g K x
  | 0, _ => by simp [sel]
  | K + 1, x => by
    by_cases h0 : adm (x 0)
    · simp [sel, h0]
    · simp only [sel, h0, ↓reduceIte]
      exact sel_add adm f g K (Fin.tail x)

theorem sel_nonneg {W : Type*} (adm : W → Prop) (f : W → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ∀ (K : ℕ) (x : Fin K → W), 0 ≤ sel adm f K x
  | 0, _ => le_rfl
  | K + 1, x => by
    by_cases h0 : adm (x 0)
    · simpa [sel, h0] using hf (x 0)
    · simp only [sel, h0, ↓reduceIte]
      exact sel_nonneg adm f hf K (Fin.tail x)

variable {W F : Type*} [Fintype W] [Fintype F]

/-- `K` i.i.d. attempts with law `Λ`. -/
def attempts (Λ : FinProb W) (K : ℕ) : FinProb (Fin K → W) := FinProb.pi fun _ => Λ

lemma E_attempts_succ (Λ : FinProb W) (K : ℕ) (X : (Fin (K + 1) → W) → ℝ) :
    (attempts Λ (K + 1)).E X
      = Λ.E fun w => (attempts Λ K).E fun y => X (Fin.cons w y) := by
  simp only [FinProb.E, attempts, FinProb.pi]
  rw [← (Fin.consEquiv fun _ : Fin (K + 1) => W).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum,
    mul_assoc]

/-- completeness-v2.md Lemma 5.3, identity, before the geometric sum is closed. -/
theorem E_sel (Λ : FinProb W) (adm : W → Prop) (f : W → ℝ) (K : ℕ) :
    (attempts Λ K).E (sel adm f K)
      = Λ.E (fun w => if adm w then f w else 0) * ∑ k ∈ range K, (1 - Λ.Pr adm) ^ k := by
  induction K with
  | zero => simp [FinProb.E, sel]
  | succ K ih =>
    rw [E_attempts_succ]
    have hinner : ∀ w, ((attempts Λ K).E fun y => sel adm f (K + 1) (Fin.cons w y))
        = (if adm w then f w else 0)
          + (attempts Λ K).E (sel adm f K) * (1 - if adm w then 1 else 0) := by
      intro w
      by_cases hw : adm w
      · simp [sel, hw, FinProb.E_const]
      · simp [sel, hw]
    simp only [hinner]
    rw [FinProb.E_add, FinProb.E_const_mul]
    rw [FinProb.E_one_sub_indicator, ih, geom_sum_succ]
    ring

/-- Exhaustion: all `K` attempts are rejected with probability `(1 - p)^K`. -/
theorem Pr_exhaust (Λ : FinProb W) (adm : W → Prop) (K : ℕ) :
    (attempts Λ K).Pr (fun x => ∀ k, ¬ adm (x k)) = (1 - Λ.Pr adm) ^ K := by
  unfold attempts
  rw [FinProb.Pr_pi_forall (fun _ : Fin K => Λ) fun _ w => ¬ adm w]
  simp [FinProb.Pr_not]

theorem one_sub_pow_le_exp {p : ℝ} (hp : p ≤ 1) (K : ℕ) : (1 - p) ^ K ≤ Real.exp (-(K * p)) := by
  have h : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ K ≤ Real.exp (-p) ^ K := pow_le_pow_left₀ (by linarith) h K
    _ = Real.exp (-(K * p)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- completeness-final.md Lemma 5.3′, exhaustion clause. -/
theorem Pr_exhaust_le_exp (Λ : FinProb W) (adm : W → Prop) (K : ℕ) :
    (attempts Λ K).Pr (fun x => ∀ k, ¬ adm (x k)) ≤ Real.exp (-(K * Λ.Pr adm)) :=
  (Pr_exhaust Λ adm K).le.trans (one_sub_pow_le_exp (Λ.Pr_le_one adm) K)

/-- The space of completeness-final.md Section 5 with the `𝒜_h`-history fixed: `Φ` has law `ν`,
the attempts are i.i.d. `Λ` and independent of `Φ` (hypothesis (i)), and admission reads only the
attempt (hypothesis (ii)). -/
def stage (ν : FinProb F) (Λ : FinProb W) (K : ℕ) : FinProb (F × (Fin K → W)) :=
  ν.prod fun _ => attempts Λ K

/-- completeness-final.md Lemma 5.3′, the identity, with `f̄ ω = ν.E (f ω)`. -/
theorem first_admitted (ν : FinProb F) (Λ : FinProb W) (adm : W → Prop) (f : W → F → ℝ)
    (K : ℕ) (hp : 0 < Λ.Pr adm) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
      = (1 - (1 - Λ.Pr adm) ^ K) / Λ.Pr adm
        * Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) := by
  unfold stage
  rw [FinProb.E_prod]
  simp only [E_sel]
  rw [FinProb.E_mul_const, FinProb.E_comm]
  have hgeom : ∑ k ∈ range K, (1 - Λ.Pr adm) ^ k = (1 - (1 - Λ.Pr adm) ^ K) / Λ.Pr adm := by
    rw [eq_div_iff hp.ne']
    have h := geom_sum_mul_neg (1 - Λ.Pr adm) K
    rwa [sub_sub_cancel] at h
  have hite : ∀ ω, (ν.E fun φ => if adm ω then f ω φ else 0)
      = if adm ω then ν.E (f ω) else 0 := by
    intro ω
    by_cases hω : adm ω
    · simp [hω]
    · simp [hω, FinProb.E_const]
  simp only [hite, hgeom]
  ring

/-- Ratio form of Lemma 5.3′, first inequality: for `adm ⊆ A'` and `f ≥ 0`,
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ (1/p) · E_Λ[1_{A'} f̄]`, which is `(Λ(A')/p) · E_Λ[f̄ | A']`. -/
theorem first_admitted_ratio (ν : FinProb F) (Λ : FinProb W) (adm A' : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) (hsub : ∀ ω, adm ω → A' ω)
    (hf : ∀ ω φ, 0 ≤ f ω φ) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
      ≤ Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) / Λ.Pr adm := by
  rw [first_admitted ν Λ adm f K hp]
  have hbar : ∀ ω, 0 ≤ ν.E (f ω) := fun ω => ν.E_nonneg (hf ω)
  have h1 : Λ.E (fun ω => if adm ω then ν.E (f ω) else 0)
      ≤ Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) := Λ.E_mono fun ω => by
    by_cases hω : adm ω
    · simp [hω, hsub ω hω]
    · simp only [hω, ↓reduceIte]
      split_ifs
      · exact hbar ω
      · exact le_rfl
  have h0 : 0 ≤ Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) := Λ.E_nonneg fun ω => by
    split_ifs
    · exact hbar ω
    · exact le_rfl
  have hpow : 0 ≤ (1 - Λ.Pr adm) ^ K := pow_nonneg (by linarith [Λ.Pr_le_one adm]) K
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  nlinarith

/-- Ratio form, second inequality: a bound `c` on `E_Λ[f̄ | A']` and `Λ(A') ≤ r · p` give
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ r · c`. -/
theorem first_admitted_ratio_bound (ν : FinProb F) (Λ : FinProb W) (adm A' : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) (hsub : ∀ ω, adm ω → A' ω)
    (hf : ∀ ω φ, 0 ≤ f ω φ) {r c : ℝ} (hc : 0 ≤ c)
    (hcond : Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) ≤ Λ.Pr A' * c)
    (hr : Λ.Pr A' ≤ r * Λ.Pr adm) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2) ≤ r * c := by
  refine (first_admitted_ratio ν Λ adm A' f K hp hsub hf).trans ?_
  rw [div_le_iff₀ hp]
  nlinarith

/-- The supremum step of the ratio form. An attempt is `(m, o)` with `o` independent of the
masks `m`, and `A'` reads only `m`. A bound `c` on the `o`-average of `f̄` for every `m` bounds
the conditional expectation given `A'`. -/
theorem cond_le_of_forall_masks {Mk O : Type*} [Fintype Mk] [Fintype O]
    (ΛM : FinProb Mk) (ΛO : FinProb O) (A' : Mk → Prop) (fbar : Mk × O → ℝ) {c : ℝ}
    (h : ∀ m, A' m → (ΛO.E fun o => fbar (m, o)) ≤ c) :
    (ΛM.prod fun _ => ΛO).E (fun ω => if A' ω.1 then fbar ω else 0)
      ≤ (ΛM.prod fun _ => ΛO).Pr (fun ω => A' ω.1) * c := by
  rw [FinProb.E_prod, FinProb.Pr_prod, ← FinProb.E_mul_const]
  refine ΛM.E_mono fun m => ?_
  by_cases hm : A' m
  · simpa [hm, FinProb.Pr, FinProb.E_const] using h m hm
  · simp [hm, FinProb.Pr, FinProb.E_const]

/-- "The odd L5 term without the ratio": if `f̄ ≤ c` on every admitted attempt, then
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ (1 - (1 - p)^K) · c ≤ c`. -/
theorem first_admitted_no_ratio (ν : FinProb F) (Λ : FinProb W) (adm : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) {c : ℝ} (hc : 0 ≤ c)
    (hbar : ∀ ω, adm ω → ν.E (f ω) ≤ c) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
        ≤ (1 - (1 - Λ.Pr adm) ^ K) * c
      ∧ (1 - (1 - Λ.Pr adm) ^ K) * c ≤ c := by
  have hpow : 0 ≤ (1 - Λ.Pr adm) ^ K := pow_nonneg (by linarith [Λ.Pr_le_one adm]) K
  have hpow1 : (1 - Λ.Pr adm) ^ K ≤ 1 :=
    pow_le_one₀ (by linarith [Λ.Pr_le_one adm]) (by linarith)
  refine ⟨?_, by nlinarith⟩
  rw [first_admitted ν Λ adm f K hp]
  have h1 : Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) ≤ Λ.Pr adm * c := by
    unfold FinProb.Pr
    rw [← FinProb.E_mul_const]
    refine Λ.E_mono fun ω => ?_
    by_cases hω : adm ω
    · simpa [hω] using hbar ω hω
    · simp [hω]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  have hk : 0 ≤ 1 - (1 - Λ.Pr adm) ^ K := by linarith
  nlinarith

end FirstAdmitted

section StageComposition

variable {A W F : Type*} [Fintype A] [Fintype W] [Fintype F]

/-- One retry stage inside a chain: the history `a` (the `𝒜_h`-history) has law `μ`, and given
`a` the stage is `stage (ν a) (Λ a) K`. -/
def retryStage (μ : FinProb A) (ν : A → FinProb F) (Λ : A → FinProb W) (K : ℕ) :
    FinProb (A × (F × (Fin K → W))) :=
  μ.prod fun a => stage (ν a) (Λ a) K

/-- Exhaustion rows `T_4ex`, `T_5ex`, `T_Tex` (completeness-v2.md 7.2, 7.5, 7.7): on the good
histories one attempt is admitted with probability at least `pmin`, so
`Pr[Good and all K attempts rejected] ≤ exp(-K · pmin)`. -/
theorem exhaustion_row (μ : FinProb A) (ν : A → FinProb F) (Λ : A → FinProb W) (K : ℕ)
    (Good : A → Prop) (adm : A → W → Prop) {pmin : ℝ}
    (hpmin : ∀ a, Good a → pmin ≤ (Λ a).Pr (adm a)) :
    (retryStage μ ν Λ K).Pr (fun q => Good q.1 ∧ ∀ k, ¬ adm q.1 (q.2.2 k))
      ≤ Real.exp (-(K * pmin)) := by
  unfold retryStage stage
  rw [FinProb.Pr_prod]
  refine μ.E_le_of_le fun a => ?_
  rw [FinProb.Pr_prod]
  refine (ν a).E_le_of_le fun _ => ?_
  by_cases ha : Good a
  · simp only [ha, true_and]
    refine (Pr_exhaust_le_exp (Λ a) (adm a) K).trans (Real.exp_le_exp.2 ?_)
    have := hpmin a ha
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  · simp only [ha, false_and]
    simpa [FinProb.Pr, FinProb.E_const] using (Real.exp_pos _).le

/-- Entry rows through the ratio form (completeness-v2.md 7.4 energy and even terms, 7.6): on
every good history the hypotheses of `first_admitted_ratio_bound` hold with the same `r` and
`c`, so `E[1{Good} · f(ω_{k*}, Φ) · 1{k* exists}] ≤ r · c`. -/
theorem entry_row (μ : FinProb A) (ν : A → FinProb F) (Λ : A → FinProb W) (K : ℕ)
    (Good : A → Prop) (adm A' : A → W → Prop) (f : A → W → F → ℝ) {r c : ℝ}
    (hr0 : 0 ≤ r) (hc : 0 ≤ c)
    (hp : ∀ a, Good a → 0 < (Λ a).Pr (adm a))
    (hsub : ∀ a ω, adm a ω → A' a ω)
    (hf : ∀ a ω φ, 0 ≤ f a ω φ)
    (hcond : ∀ a, Good a →
      (Λ a).E (fun ω => if A' a ω then (ν a).E (f a ω) else 0) ≤ (Λ a).Pr (A' a) * c)
    (hr : ∀ a, Good a → (Λ a).Pr (A' a) ≤ r * (Λ a).Pr (adm a)) :
    (retryStage μ ν Λ K).E
        (fun q => if Good q.1 then sel (adm q.1) (fun ω => f q.1 ω q.2.1) K q.2.2 else 0)
      ≤ r * c := by
  unfold retryStage
  rw [FinProb.E_prod]
  refine μ.E_le_of_le fun a => ?_
  by_cases ha : Good a
  · simp only [ha, ↓reduceIte]
    exact first_admitted_ratio_bound (ν a) (Λ a) (adm a) (A' a) (f a) K (hp a ha) (hsub a)
      (hf a) hc (hcond a ha) (hr a ha)
  · simp only [ha, ↓reduceIte, FinProb.E_const]
    exact mul_nonneg hr0 hc

/-- Entry row without the ratio (the odd L5 term): on every good history `f̄ ≤ c` on the
admitted attempts, so `E[1{Good} · f(ω_{k*}, Φ) · 1{k* exists}] ≤ c`. -/
theorem entry_row_no_ratio (μ : FinProb A) (ν : A → FinProb F) (Λ : A → FinProb W) (K : ℕ)
    (Good : A → Prop) (adm : A → W → Prop) (f : A → W → F → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ a, Good a → 0 < (Λ a).Pr (adm a))
    (hbar : ∀ a, Good a → ∀ ω, adm a ω → (ν a).E (f a ω) ≤ c) :
    (retryStage μ ν Λ K).E
        (fun q => if Good q.1 then sel (adm q.1) (fun ω => f q.1 ω q.2.1) K q.2.2 else 0)
      ≤ c := by
  unfold retryStage
  rw [FinProb.E_prod]
  refine μ.E_le_of_le fun a => ?_
  by_cases ha : Good a
  · simp only [ha, ↓reduceIte]
    obtain ⟨h1, h2⟩ :=
      first_admitted_no_ratio (ν a) (Λ a) (adm a) (f a) K (hp a ha) hc (hbar a ha)
    exact h1.trans h2
  · simp only [ha, ↓reduceIte, FinProb.E_const]
    exact hc

/-- Range-state part of `T_5in` (completeness-v2.md 7.4): Markov over the selected state, with
the even term through the ratio form and the odd term without it, gives
`Pr[Good, k* exists, π^even + π^odd > θ] ≤ (r · even + odd) / θ`. -/
theorem range_state_row (μ : FinProb A) (ν : A → FinProb F) (Λ : A → FinProb W) (K : ℕ)
    (Good : A → Prop) (adm A' : A → W → Prop) (f₁ f₂ : A → W → F → ℝ) {r c₁ c₂ θ : ℝ}
    (hr0 : 0 ≤ r) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hθ : 0 < θ)
    (hp : ∀ a, Good a → 0 < (Λ a).Pr (adm a))
    (hsub : ∀ a ω, adm a ω → A' a ω)
    (hf₁ : ∀ a ω φ, 0 ≤ f₁ a ω φ) (hf₂ : ∀ a ω φ, 0 ≤ f₂ a ω φ)
    (hcond : ∀ a, Good a →
      (Λ a).E (fun ω => if A' a ω then (ν a).E (f₁ a ω) else 0) ≤ (Λ a).Pr (A' a) * c₁)
    (hr : ∀ a, Good a → (Λ a).Pr (A' a) ≤ r * (Λ a).Pr (adm a))
    (hbar : ∀ a, Good a → ∀ ω, adm a ω → (ν a).E (f₂ a ω) ≤ c₂) :
    (retryStage μ ν Λ K).Pr
        (fun q => Good q.1 ∧
          θ < sel (adm q.1) (fun ω => f₁ q.1 ω q.2.1 + f₂ q.1 ω q.2.1) K q.2.2)
      ≤ (r * c₁ + c₂) / θ := by
  set X₁ : A × (F × (Fin K → W)) → ℝ :=
    fun q => if Good q.1 then sel (adm q.1) (fun ω => f₁ q.1 ω q.2.1) K q.2.2 else 0
  set X₂ : A × (F × (Fin K → W)) → ℝ :=
    fun q => if Good q.1 then sel (adm q.1) (fun ω => f₂ q.1 ω q.2.1) K q.2.2 else 0
  have hX₁ : ∀ q, 0 ≤ X₁ q := fun q => by
    by_cases hq : Good q.1
    · simpa [X₁, hq] using sel_nonneg (adm q.1) _ (fun ω => hf₁ q.1 ω q.2.1) K q.2.2
    · simp [X₁, hq]
  have hX₂ : ∀ q, 0 ≤ X₂ q := fun q => by
    by_cases hq : Good q.1
    · simpa [X₂, hq] using sel_nonneg (adm q.1) _ (fun ω => hf₂ q.1 ω q.2.1) K q.2.2
    · simp [X₂, hq]
  have hmono : (retryStage μ ν Λ K).Pr
      (fun q => Good q.1 ∧
        θ < sel (adm q.1) (fun ω => f₁ q.1 ω q.2.1 + f₂ q.1 ω q.2.1) K q.2.2)
      ≤ (retryStage μ ν Λ K).Pr (fun q => θ ≤ X₁ q + X₂ q) :=
    FinProb.Pr_mono _ fun q hq => by
      obtain ⟨hg, hlt⟩ := hq
      rw [sel_add] at hlt
      simpa [X₁, X₂, hg] using hlt.le
  have hmarkov := (retryStage μ ν Λ K).markov (fun q => X₁ q + X₂ q)
    (fun q => add_nonneg (hX₁ q) (hX₂ q)) hθ
  have h₁ := entry_row μ ν Λ K Good adm A' f₁ hr0 hc₁ hp hsub hf₁ hcond hr
  have h₂ := entry_row_no_ratio μ ν Λ K Good adm f₂ hc₂ hp hbar
  rw [FinProb.E_add] at hmarkov
  refine hmono.trans (hmarkov.trans ?_)
  rw [div_le_div_iff_of_pos_right hθ]
  exact add_le_add h₁ h₂

end StageComposition

section Numbers

/-- The rows of completeness-final.md Section 7 sum to the printed `B`. -/
theorem rows_sum :
    (0.003279282600 + 0.000000001500 + 0.008561429385 + 0.119194000000 + 0.089525291961
      + 0.000000000001 + 0.001466622266 + 0.229019266418 + 0.000441711531 + 0.000000000001
      + 0.000000000001 + 0.000000000001 : ℚ) = 0.451487605665 := by
  norm_num

/-- `B^256 ≤ 2^-293` for the printed `B`. -/
theorem B_pow_256_le : (0.451487605665 : ℚ) ^ 256 ≤ (1 / 2) ^ 293 := by
  have h : (451487605665 : ℕ) ^ 256 * 2 ^ 293 ≤ (10 ^ 12) ^ 256 := by decide +kernel
  have e : (0.451487605665 : ℚ) = 451487605665 / 10 ^ 12 := by norm_num
  rw [e, div_pow, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The smallest `N` with `B^N ≤ 2^-128` is 112. -/
theorem B_pow_112 :
    (0.451487605665 : ℚ) ^ 112 ≤ (1 / 2) ^ 128 ∧ (1 / 2 : ℚ) ^ 128 < 0.451487605665 ^ 111 := by
  constructor <;> norm_num

end Numbers

end Chain

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

end AkitaOffset

open MeasureTheory ProbabilityTheory

namespace Bernstein

/-! ### The scalar inequality -/

private lemma exp_mul_one_sub_le_one (y : ℝ) : Real.exp y * (1 - y) ≤ 1 := by
  have h := Real.add_one_le_exp (-y)
  have h1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos y).le]

private lemma hasDerivAt_psi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) (1 - Real.exp y * (1 - y)) y := by
  have h := ((hasDerivAt_id' y).const_add 2).sub
    ((Real.hasDerivAt_exp y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id' y)))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma psi_monotone : Monotone (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) :=
  monotone_of_deriv_nonneg (fun y => (hasDerivAt_psi y).differentiableAt) fun y => by
    rw [(hasDerivAt_psi y).deriv]
    linarith [exp_mul_one_sub_le_one y]

private lemma hasDerivAt_phi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y))
      ((2 + y - Real.exp y * (2 - y)) / 3) y := by
  have h := ((((hasDerivAt_id' y).const_mul (2 / 3 : ℝ)).const_add 1).add
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul (1 / 6 : ℝ))).sub
    ((Real.hasDerivAt_exp y).mul
      ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul (1 / 3 : ℝ))))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma phi_nonneg (y : ℝ) :
    0 ≤ 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y) := by
  set φ : ℝ → ℝ := fun y => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y)
    with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hdiff : Differentiable ℝ φ := fun y => (hasDerivAt_phi y).differentiableAt
  have hderiv : ∀ y, deriv φ y = (2 + y - Real.exp y * (2 - y)) / 3 :=
    fun y => (hasDerivAt_phi y).deriv
  change 0 ≤ φ y
  rcases le_total 0 y with hy | hy
  · have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Ici] at hx
          rw [hderiv]
          have h : 2 + 0 - Real.exp 0 * (2 - 0) ≤ 2 + x - Real.exp x * (2 - x) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonneg (by linarith) (by norm_num)
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    linarith
  · have hanti : AntitoneOn φ (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Iic] at hx
          rw [hderiv]
          have h : 2 + x - Real.exp x * (2 - x) ≤ 2 + 0 - Real.exp 0 * (2 - 0) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    have := hanti (Set.mem_Iic.2 hy) (Set.mem_Iic.2 le_rfl) hy
    linarith

/-- For `y ≤ b < 3`, `exp y ≤ 1 + y + y² / (2 (1 - b / 3))`. -/
theorem exp_le_one_add_add_sq {y b : ℝ} (hy : y ≤ b) (hb : b < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - b / 3)) := by
  have hc : 0 < 1 - y / 3 := by linarith
  have hd : 0 < 1 - b / 3 := by linarith
  have hφ := phi_nonneg y
  have h1 : Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - y / 3)) := by
    have e : 1 + y + y ^ 2 / (2 * (1 - y / 3))
        = ((1 + y) * (1 - y / 3) + y ^ 2 / 2) / (1 - y / 3) := by
      have h3 : (3 : ℝ) - y ≠ 0 := by linarith
      field_simp
    rw [e, le_div_iff₀ hc]
    nlinarith
  have h2 : y ^ 2 / (2 * (1 - y / 3)) ≤ y ^ 2 / (2 * (1 - b / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by linarith) (by linarith)
  linarith

/-! ### Bernstein's inequality over a probability measure -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The moment generating function of a centred variable bounded above by `M`, for
`0 ≤ l < 3 / M`. -/
theorem mgf_le_of_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} {M l : ℝ} (hL2 : MemLp Y 2 μ)
    (hc : ∫ ω, Y ω ∂μ = 0) (hM : ∀ ω, Y ω ≤ M) (hl : 0 ≤ l) (hlM : l * M < 3) :
    mgf Y μ l ≤ Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
  have hint1 : Integrable Y μ := hL2.integrable one_le_two
  have hint2 : Integrable (fun ω => Y ω ^ 2) μ := hL2.integrable_sq
  set c : ℝ := l ^ 2 / (2 * (1 - l * M / 3)) with hcdef
  have hbound : ∀ ω, Real.exp (l * Y ω) ≤ 1 + l * Y ω + c * Y ω ^ 2 := fun ω => by
    have h := exp_le_one_add_add_sq (mul_le_mul_of_nonneg_left (hM ω) hl) hlM
    have e : c * Y ω ^ 2 = (l * Y ω) ^ 2 / (2 * (1 - l * M / 3)) := by
      rw [hcdef]
      ring
    rw [e]
    exact h
  have hexp : Integrable (fun ω => Real.exp (l * Y ω)) μ := by
    refine (integrable_const (Real.exp (l * M))).mono'
      (Real.measurable_exp.comp_aemeasurable
        (hL2.aestronglyMeasurable.aemeasurable.const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM ω) hl)
  have hR : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := by
    have h1 : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ
        = ∫ ω, (1 + l * Y ω) ∂μ + ∫ ω, c * Y ω ^ 2 ∂μ :=
      integral_add (f := fun ω => 1 + l * Y ω) (g := fun ω => c * Y ω ^ 2)
        ((integrable_const 1).add (hint1.const_mul l)) (hint2.const_mul c)
    have h2 : ∫ ω, (1 + l * Y ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, l * Y ω ∂μ :=
      integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => l * Y ω) (integrable_const 1)
        (hint1.const_mul l)
    rw [h1, h2, integral_const_mul, integral_const_mul, hc]
    simp
  calc mgf Y μ l = ∫ ω, Real.exp (l * Y ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ :=
        integral_mono hexp
          (((integrable_const 1).add (hint1.const_mul l)).add (hint2.const_mul c)) hbound
    _ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := hR
    _ ≤ Real.exp (c * ∫ ω, Y ω ^ 2 ∂μ) := by
        have := Real.add_one_le_exp (c * ∫ ω, Y ω ^ 2 ∂μ)
        linarith
    _ = Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
        rw [hcdef]
        ring_nf

/-- **Bernstein's inequality**, centred form: independent variables with mean zero, each bounded
above by `M`, with second moments summing to at most `V`. -/
theorem measure_sum_ge_le_centered [IsProbabilityMeasure μ] {ι : Type*} {Y : ι → Ω → ℝ}
    (s : Finset ι) {V M t : ℝ} (hindep : iIndepFun Y μ) (hL2 : ∀ i, MemLp (Y i) 2 μ)
    (hc : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0) (hM : ∀ i ∈ s, ∀ ω, Y i ω ≤ M)
    (hV : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, Y i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hW0 : 0 < V + M * t / 3 := by positivity
  set W : ℝ := V + M * t / 3 with hW
  set l : ℝ := t / W with hldef
  have hl : 0 ≤ l := div_nonneg ht hW0.le
  have hlM : l * M < 3 := by
    rw [hldef, div_mul_eq_mul_div, div_lt_iff₀ hW0, hW]
    nlinarith
  have hd : 1 - l * M / 3 = V / W := by
    rw [hldef, hW]
    field_simp
    ring
  have hmeas : ∀ i, AEMeasurable (Y i) μ := fun i => (hL2 i).aestronglyMeasurable.aemeasurable
  have hmgf : mgf (∑ i ∈ s, Y i) μ l ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
    rw [hindep.mgf_sum₀ hmeas s]
    calc ∏ i ∈ s, mgf (Y i) μ l
        ≤ ∏ i ∈ s, Real.exp (l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi =>
            mgf_le_of_le (hL2 i) (hc i hi) (hM i hi) hl hlM
      _ = Real.exp (∑ i ∈ s, l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
          refine Real.exp_le_exp.2 ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg l)) ?_
          rw [hd]
          positivity
  have hint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Y i) ω)) μ := by
    refine (integrable_const (Real.exp (l * (s.card * M)))).mono'
      (Real.measurable_exp.comp_aemeasurable
        ((Finset.aemeasurable_sum s fun i _ => hmeas i).const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
    rw [Finset.sum_apply]
    calc ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, M := Finset.sum_le_sum fun i hi => hM i hi ω
      _ = s.card * M := by simp
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, Y i) t hl hint
  have hset : {ω | t ≤ ∑ i ∈ s, Y i ω} = {ω | t ≤ (∑ i ∈ s, Y i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  calc Real.exp (-l * t) * mgf (∑ i ∈ s, Y i) μ l
      ≤ Real.exp (-l * t) * Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2) / (2 * W)) := by
        rw [← Real.exp_add, hd, hldef]
        congr 1
        field_simp
        ring

/-- **Bernstein's inequality** (Boucheron, Lugosi and Massart 2013, Corollary 2.11): independent
variables with `X i - E (X i) ≤ M`, means summing to at most `m` and variances summing to at most
`V`. -/
theorem measure_sum_ge_le [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    (s : Finset ι) {m V M t : ℝ} (hindep : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ m) (hM : ∀ i ∈ s, ∀ ω, X i ω - ∫ ω, X i ω ∂μ ≤ M)
    (hV : ∑ i ∈ s, variance (X i) μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | m + t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hYindep : iIndepFun (fun i ω => X i ω - ∫ ω, X i ω ∂μ) μ :=
    hindep.comp (fun i x => x - ∫ ω, X i ω ∂μ) fun i => measurable_id.sub_const _
  have hYL2 : ∀ i, MemLp (fun ω => X i ω - ∫ ω, X i ω ∂μ) 2 μ :=
    fun i => (hL2 i).sub (memLp_const _)
  have hYc : ∀ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ∂μ = 0 := fun i _ => by
    rw [integral_sub ((hL2 i).integrable one_le_two) (integrable_const _)]
    simp
  have hYV : ∑ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ^ 2 ∂μ ≤ V := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hV
    exact (variance_eq_integral (hL2 i).aestronglyMeasurable.aemeasurable).symm
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (measure_sum_ge_le_centered s hYindep hYL2 hYc hM hYV hV0 hM0 ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib]
  linarith

end Bernstein

/-! ### `Chain.lean` and `Target.lean`, restated -/

namespace Chain

namespace FinProb

section Bridge

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- The measure with mass `P.w ω` at `ω`. -/
def toMeasure (P : FinProb Ω) : Measure Ω := ∑ ω, ENNReal.ofReal (P.w ω) • Measure.dirac ω

instance (P : FinProb Ω) : IsProbabilityMeasure P.toMeasure :=
  ⟨by
    simp only [toMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => P.nonneg ω, P.sum_one, ENNReal.ofReal_one]⟩

variable [MeasurableSingletonClass Ω] (P : FinProb Ω)

theorem toMeasure_singleton (ω : Ω) : P.toMeasure {ω} = ENNReal.ofReal (P.w ω) := by
  simp only [toMeasure, sum_apply, smul_apply, MeasurableSet.singleton, Measure.dirac_apply',
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem toMeasure_real_singleton (ω : Ω) : P.toMeasure.real {ω} = P.w ω := by
  rw [measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg ω)]

/-- Expectations under `P` are integrals against `P.toMeasure`. -/
theorem integral_toMeasure (X : Ω → ℝ) : ∫ ω, X ω ∂P.toMeasure = P.E X := by
  rw [integral_fintype Integrable.of_finite]
  simp only [toMeasure_real_singleton, smul_eq_mul, E]

/-- Probabilities under `P` are measures under `P.toMeasure`. -/
theorem toMeasure_real (A : Ω → Prop) : P.toMeasure.real {ω | A ω} = P.Pr A := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_toMeasure]
  unfold Pr
  congr 1

/-- The weights of a probability measure on a finite type. -/
def ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] : FinProb Ω where
  w ω := μ.real {ω}
  nonneg _ := measureReal_nonneg
  sum_one := by simp

theorem toMeasure_ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (ofMeasure μ).toMeasure = μ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton]
    exact ENNReal.ofReal_toReal (measure_ne_top μ {ω})

theorem ofMeasure_toMeasure : ofMeasure P.toMeasure = P := by
  obtain ⟨w, h1, h2⟩ := P
  simp only [ofMeasure, FinProb.mk.injEq]
  funext ω
  exact toMeasure_real_singleton ⟨w, h1, h2⟩ ω

/-- Integrals against a probability measure on a finite type are `FinProb` expectations. -/
theorem ofMeasure_E (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    (ofMeasure μ).E X = ∫ ω, X ω ∂μ := by
  rw [← integral_toMeasure, toMeasure_ofMeasure]

/-- Measures of events under a probability measure on a finite type are `FinProb`
probabilities. -/
theorem ofMeasure_Pr (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Prop) :
    (ofMeasure μ).Pr A = μ.real {ω | A ω} := by
  rw [← toMeasure_real, toMeasure_ofMeasure]

end Bridge

section Uniform

variable (Ω : Type*) [Fintype Ω] [Nonempty Ω]

/-- The uniform law. -/
def uniform : FinProb Ω where
  w _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_one := by simp

/-- `Target.lean`'s counting probability is the probability under `uniform`. -/
theorem uniform_Pr (A : Ω → Prop) : (uniform Ω).Pr A = AkitaOffset.uniformPr Ω A := by
  simp only [Pr, E, uniform, AkitaOffset.uniformPr, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The uniform law as a measure is Mathlib's `uniformOn Set.univ`. -/
theorem toMeasure_uniform [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    (uniform Ω).toMeasure = uniformOn Set.univ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton, uniformOn_univ, Measure.count_singleton]
    simp only [uniform]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

end Uniform

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- Independent coordinates of different types with laws `Q i`. With a constant family of types
this is `pi` (`pi_eq_piD`). -/
def piD (Q : ∀ i, FinProb (D i)) : FinProb (∀ i, D i) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun i => (univ : Finset (D i))) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

theorem pi_eq_piD {D : Type*} [Fintype D] (Q : ι → FinProb D) : pi Q = piD Q := rfl

/-- The uniform law on a product is the product of the uniform laws. -/
theorem piD_uniform [∀ i, Nonempty (D i)] :
    piD (fun i => uniform (D i)) = uniform (∀ i, D i) := by
  simp only [piD, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

/-- The uniform law on a pair is the product of the uniform laws. -/
theorem prod_uniform {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (uniform α).prod (fun _ => uniform β) = uniform (α × β) := by
  simp only [prod, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp

variable [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]

/-- `piD` is Mathlib's product measure. -/
theorem toMeasure_piD (Q : ∀ i, FinProb (D i)) :
    (piD Q).toMeasure = Measure.pi fun i => (Q i).toMeasure :=
  Measure.ext_of_singleton fun x => by
    rw [toMeasure_singleton, Measure.pi_singleton]
    simp only [toMeasure_singleton, piD]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => (Q i).nonneg _

/-- Functions of distinct coordinates are independent under `piD`. -/
theorem iIndepFun_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) :
    iIndepFun (fun i (x : ∀ i, D i) => X i (x i)) (piD Q).toMeasure := by
  rw [toMeasure_piD]
  exact iIndepFun_pi fun i => Measurable.of_discrete.aemeasurable

/-- The law of one coordinate under `piD`. -/
theorem integral_piD_eval (Q : ∀ i, FinProb (D i)) (i : ι) (f : D i → ℝ) :
    ∫ x, f (x i) ∂(piD Q).toMeasure = (Q i).E f := by
  rw [toMeasure_piD, integral_comp_eval (μ := fun i => (Q i).toMeasure)
    (Measurable.of_discrete.aestronglyMeasurable), integral_toMeasure]

end Pi

end FinProb

end Chain

/-! ### Certified exponentials -/

namespace Bernstein

/-- `exp (-x) ≤ c` from `k + f ≤ x`, the lower bound `2.7182818283 < e` and a Taylor partial sum
of `exp f`. -/
theorem exp_neg_le (k n : ℕ) {f x c : ℝ} (hf : 0 ≤ f) (hx : k + f ≤ x) (hc : 0 ≤ c)
    (h : 1 ≤ c * ((2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ))) :
    Real.exp (-x) ≤ c := by
  have h1 : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have h2 := Real.sum_le_exp_of_nonneg hf n
  have h3 : Real.exp k * Real.exp f ≤ Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hx
  have h4 : (2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ)
      ≤ Real.exp k * Real.exp f :=
    mul_le_mul h1 h2 (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

/-- `tail_LF(δ_F)` of completeness-v2.md Lemma 5.4 Step 2 at `V_LF ≤ 2,838,639,496`,
`M_LF ≤ 2,051`, `δ_F = 192,871`. -/
theorem tail_LF_le :
    Real.exp (-((192871 : ℝ) ^ 2) / (2 * (2838639496 + 2051 * 192871 / 3))) ≤ 0.001908489 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.2614434512) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_5(E*_5 - μ_5)` of completeness-v2.md Section 7.4 at `V_5 ≤ 22,595,696,813`,
`M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem tail_5_le :
    Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) ≤ 0.001049355 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.85958) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_T(x_T - m*)` of completeness-v2.md Section 7.6 at `V_T ≤ 17,413,516,453`,
`M_T ≤ 6,830`, `x_T - m* ≥ 1,400,000`. -/
theorem tail_T_le :
    Real.exp (-((1400000 : ℝ) ^ 2) / (2 * (17413516453 + 6830 * 1400000 / 3)))
      ≤ 2.189 / 10 ^ 21 := by
  rw [neg_div]
  refine exp_neg_le 47 14 (f := 0.57085) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Bernstein

/-! ### Bernstein's inequality over `FinProb` products -/

namespace Chain

namespace FinProb

/-- Variance. -/
def Var {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  P.E fun ω => (X ω - P.E X) ^ 2

section BernsteinPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- **Bernstein's inequality on a finite product space.** Unit `i` is a function `X i` of
coordinate `i` alone, with `X i - E (X i) ≤ M`; the means sum to at most `m` and the variances to
at most `V`. -/
theorem bernstein_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let _ : ∀ i, MeasurableSpace (D i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (D i) :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hint : ∀ i, ∫ x, X i (x i) ∂(piD Q).toMeasure = (Q i).E (X i) :=
    fun i => integral_piD_eval Q i (X i)
  rw [← toMeasure_real]
  refine Bernstein.measure_sum_ge_le (μ := (piD Q).toMeasure)
    (X := fun i (x : ∀ i, D i) => X i (x i)) univ (iIndepFun_piD Q X)
    (fun i => MemLp.of_discrete) ?_ ?_ ?_ hV0 hM0 ht
  · simpa only [hint] using hmean
  · intro i _ x
    rw [hint]
    exact hM i (x i)
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hV
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint]
    exact integral_piD_eval Q i fun d => (X i d - (Q i).E (X i)) ^ 2

/-- `bernstein_piD` for `Chain.lean`'s `pi`. -/
theorem bernstein_pi {D : Type*} [Fintype D] (Q : ι → FinProb D) (X : ι → D → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (pi Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  bernstein_piD Q X hmean hM hV hV0 hM0 ht

/-- **Conditional form.** The history `h` has law `μ`; given `h` the units are independent with
laws `Q h i`, and the unit functions may depend on `h`. If the hypotheses hold on every history
of `G` with the same `m`, `V`, `M`, the tail bound holds jointly with `G`. -/
theorem bernstein_cond {H : Type*} [Fintype H] (μ : FinProb H) (Q : H → ∀ i, FinProb (D i))
    (X : H → ∀ i, D i → ℝ) (G : H → Prop) {m V M t : ℝ}
    (hmean : ∀ h, G h → ∑ i, (Q h i).E (X h i) ≤ m)
    (hM : ∀ h, G h → ∀ i d, X h i d - (Q h i).E (X h i) ≤ M)
    (hV : ∀ h, G h → ∑ i, (Q h i).Var (X h i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (μ.prod fun h => piD (Q h)).Pr (fun p => G p.1 ∧ m + t ≤ ∑ i, X p.1 i (p.2 i))
      ≤ μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  rw [Pr_prod, show μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3)))
    = μ.E (fun h => (if G h then 1 else 0) * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))))
    from (μ.E_mul_const _ _).symm]
  refine μ.E_mono fun h => ?_
  by_cases hG : G h
  · simp only [hG, true_and, ↓reduceIte, one_mul]
    exact bernstein_piD (Q h) (X h) (hmean h hG) (hM h hG) (hV h hG) hV0 hM0 ht
  · simp [hG, Pr, E_const]

end BernsteinPi

section TwoBlocks

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- A product over `ι₁ ⊕ ι₂` is the product of the two blocks. -/
theorem E_piD_sum {D : ι₁ ⊕ ι₂ → Type*} [∀ k, Fintype (D k)] (Q : ∀ k, FinProb (D k))
    (g : (∀ i, D (Sum.inl i)) → (∀ j, D (Sum.inr j)) → ℝ) :
    (piD Q).E (fun x => g (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)))
      = (piD fun i => Q (Sum.inl i)).E fun o => (piD fun j => Q (Sum.inr j)).E fun φ => g o φ := by
  simp only [E, piD]
  rw [← (Equiv.sumPiEquivProdPi D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumPiEquivProdPi, Equiv.coe_fn_symm_mk]
  ring

universe u

variable {D₁ : ι₁ → Type u} {D₂ : ι₂ → Type u} [∀ i, Fintype (D₁ i)] [∀ j, Fintype (D₂ j)]

/-- **Bernstein's inequality for two independent blocks of units** with different coordinate
types, in the nested form `E_o Pr_φ` that `Chain.cond_le_of_forall_masks` consumes. -/
theorem bernstein_two_blocks (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ M) (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ M)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let inst : ∀ k, Fintype (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => Fintype (Sum.elim D₁ D₂ k))
      (fun i => (inferInstance : Fintype (D₁ i))) (fun j => (inferInstance : Fintype (D₂ j))) k
  let Q : ∀ k, FinProb (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => FinProb (Sum.elim D₁ D₂ k)) Q₁ Q₂ k
  let X : ∀ k, Sum.elim D₁ D₂ k → ℝ :=
    fun k => Sum.rec (motive := fun k => Sum.elim D₁ D₂ k → ℝ) X₁ X₂ k
  have h := bernstein_piD Q X (m := m) (V := V) (M := M) (t := t)
    (by rw [Fintype.sum_sum_type]; exact hmean)
    (by rintro (i | j) d; exacts [hM₁ i d, hM₂ j d])
    (by rw [Fintype.sum_sum_type]; exact hV) hV0 hM0 ht
  calc (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      = (piD Q).E (fun x => if m + t ≤ ∑ i, X₁ i (x (Sum.inl i)) + ∑ j, X₂ j (x (Sum.inr j))
          then 1 else 0) :=
        (E_piD_sum Q fun o φ => if m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j) then 1 else 0).symm
    _ = (piD Q).Pr (fun x => m + t ≤ ∑ k, X k (x k)) :=
        congrArg (piD Q).E (funext fun x =>
          congrArg (fun s : ℝ => if m + t ≤ s then (1 : ℝ) else 0)
            (Fintype.sum_sum_type fun k => X k (x k)).symm)
    _ ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := h

/-- The hypothesis `hcond` of `Chain.first_admitted_ratio_bound` and `Chain.entry_row` for an
energy tail, with `Λ = ΛM.prod fun _ => piD Q₁` (masks, then the response offset), `ν = piD Q₂`
(the fresh field cells), `A'` reading the masks only and
`f ω φ = 1{m + t ≤ energy}`. The unit functions may depend on the masks. -/
theorem entry_hcond_of_bernstein {Mk : Type*} [Fintype Mk] (ΛM : FinProb Mk) (A' : Mk → Prop)
    (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : Mk → ∀ i, D₁ i → ℝ) (X₂ : Mk → ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∀ k, A' k → ∑ i, (Q₁ i).E (X₁ k i) + ∑ j, (Q₂ j).E (X₂ k j) ≤ m)
    (hM₁ : ∀ k, A' k → ∀ i d, X₁ k i d - (Q₁ i).E (X₁ k i) ≤ M)
    (hM₂ : ∀ k, A' k → ∀ j d, X₂ k j d - (Q₂ j).E (X₂ k j) ≤ M)
    (hV : ∀ k, A' k → ∑ i, (Q₁ i).Var (X₁ k i) + ∑ j, (Q₂ j).Var (X₂ k j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (ΛM.prod fun _ => piD Q₁).E (fun ω => if A' ω.1 then
        (piD Q₂).E (fun φ =>
          if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0) else 0)
      ≤ (ΛM.prod fun _ => piD Q₁).Pr (fun ω => A' ω.1)
        * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  cond_le_of_forall_masks ΛM (piD Q₁) A'
    (fun ω => (piD Q₂).E fun φ =>
      if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0)
    fun k hk => bernstein_two_blocks Q₁ Q₂ (X₁ k) (X₂ k) (hmean k hk) (hM₁ k hk) (hM₂ k hk)
      (hV k hk) hV0 hM0 ht

/-! ### The three tails -/

/-- completeness-v2.md Lemma 5.4 Step 2: `Pr[U + Φ_4 ≥ m + δ_F] ≤ 0.001908489`, where `m` bounds
the mean (`μ_U + μ_F`), block 1 is the low digits and block 2 the field cells. -/
theorem tail_LF_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 2051)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 2051)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 2838639496) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 192871 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001908489 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_LF_le

/-- completeness-v2.md Section 7.4, energy: `Pr[E(S_5) ≥ m + δ_5] ≤ 0.001049355`, where `m`
bounds the mean (`μ_5`), block 1 is the response units and block 2 the field units. -/
theorem tail_5_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 22595696813) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 572607 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001049355 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_5_le

/-- completeness-v2.md Section 7.6: `Pr[E(S_T) ≥ x_T] ≤ 2.189e-21` at `x_T = 36,098,785`, with
the mean at most `34,698,785` (`m*` rounded up). -/
theorem tail_T_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ)
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ 34698785)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 17413516453) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => 36098785 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 2.189 / 10 ^ 21 := by
  have h := bernstein_two_blocks Q₁ Q₂ X₁ X₂ (t := 1400000) hmean hM₁ hM₂ hV (by norm_num)
    (by norm_num) (by norm_num)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e] at h
  exact h.trans Bernstein.tail_T_le

end TwoBlocks

end FinProb

end Chain

/-! ## Moments on a finite probability space -/

namespace Chain

namespace FinProb

section Moments

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  unfold Var
  have h : (fun ω => (X ω - P.E X) ^ 2)
      = fun ω => X ω ^ 2 + (-(2 * P.E X) * X ω + P.E X ^ 2) := by
    funext ω
    ring
  rw [h, E_add, E_add, E_const_mul, E_const]
  ring

theorem Var_nonneg (X : Ω → ℝ) : 0 ≤ P.Var X := P.E_nonneg fun _ => sq_nonneg _

/-- The variance is the least mean square deviation from a constant. -/
theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : P.Var X ≤ P.E fun ω => (X ω - c) ^ 2 := by
  have h : (fun ω => (X ω - c) ^ 2) = fun ω => X ω ^ 2 + (-(2 * c) * X ω + c ^ 2) := by
    funext ω
    ring
  rw [Var_eq, h, E_add, E_add, E_const_mul, E_const]
  nlinarith [sq_nonneg (P.E X - c)]

theorem Var_const_mul (c : ℝ) (X : Ω → ℝ) : P.Var (fun ω => c * X ω) = c ^ 2 * P.Var X := by
  have h : (fun ω => (c * X ω) ^ 2) = fun ω => c ^ 2 * X ω ^ 2 := by
    funext ω
    ring
  rw [Var_eq, Var_eq, E_const_mul, h, E_const_mul]
  ring

/-- The Cauchy–Schwarz inequality. -/
theorem E_mul_le_sqrt (X Y : Ω → ℝ) :
    P.E (fun ω => X ω * Y ω)
      ≤ Real.sqrt (P.E fun ω => X ω ^ 2) * Real.sqrt (P.E fun ω => Y ω ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω => Real.sqrt (P.w ω) * X ω)
    (fun ω => Real.sqrt (P.w ω) * Y ω)
  have e1 : ∑ ω, Real.sqrt (P.w ω) * X ω * (Real.sqrt (P.w ω) * Y ω)
      = P.E fun ω => X ω * Y ω := by
    unfold E
    refine sum_congr rfl fun ω _ => ?_
    have hs := Real.mul_self_sqrt (P.nonneg ω)
    calc Real.sqrt (P.w ω) * X ω * (Real.sqrt (P.w ω) * Y ω)
        = Real.sqrt (P.w ω) * Real.sqrt (P.w ω) * (X ω * Y ω) := by ring
      _ = P.w ω * (X ω * Y ω) := by rw [hs]
  have e2 : ∀ Z : Ω → ℝ, ∑ ω, (Real.sqrt (P.w ω) * Z ω) ^ 2 = P.E fun ω => Z ω ^ 2 := by
    intro Z
    unfold E
    exact sum_congr rfl fun ω _ => by rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  rw [e1, e2, e2] at h
  rw [← Real.sqrt_mul (P.E_nonneg fun ω => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- Minkowski's inequality for second moments. -/
theorem E_add_sq_le (X Y : Ω → ℝ) {a b : ℝ} (ha : P.E (fun ω => X ω ^ 2) ≤ a)
    (hb : P.E (fun ω => Y ω ^ 2) ≤ b) :
    P.E (fun ω => (X ω + Y ω) ^ 2) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
  have hX0 := P.E_nonneg fun ω => sq_nonneg (X ω)
  have hY0 := P.E_nonneg fun ω => sq_nonneg (Y ω)
  have hc := P.E_mul_le_sqrt X Y
  have h : (fun ω => (X ω + Y ω) ^ 2) = fun ω => X ω ^ 2 + (2 * (X ω * Y ω) + Y ω ^ 2) := by
    funext ω
    ring
  rw [h, E_add, E_add, E_const_mul]
  have sa := Real.sq_sqrt (hX0.trans ha)
  have sb := Real.sq_sqrt (hY0.trans hb)
  have hm : Real.sqrt (P.E fun ω => X ω ^ 2) * Real.sqrt (P.E fun ω => Y ω ^ 2)
      ≤ Real.sqrt a * Real.sqrt b :=
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  nlinarith

/-- Jensen's inequality for the square root. -/
theorem E_sqrt_le (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) :
    P.E (fun ω => Real.sqrt (Z ω)) ≤ Real.sqrt (P.E Z) := by
  have h := P.E_mul_le_sqrt (fun ω => Real.sqrt (Z ω)) (fun _ => 1)
  have e : (fun ω => Real.sqrt (Z ω) ^ 2) = Z := funext fun ω => Real.sq_sqrt (hZ ω)
  simp only [mul_one, one_pow, E_const, Real.sqrt_one] at h
  rwa [e] at h

/-- The second moment of a sum is the sum of the mixed second moments. -/
theorem E_sq_sum {κ : Type*} [Fintype κ] (X : κ → Ω → ℝ) :
    P.E (fun ω => (∑ p, X p ω) ^ 2) = ∑ p, ∑ p', P.E (fun ω => X p ω * X p' ω) := by
  have h : (fun ω => (∑ p, X p ω) ^ 2) = fun ω => ∑ p, ∑ p', X p ω * X p' ω := by
    funext ω
    rw [sq, sum_mul_sum]
  rw [h, E_sum]
  exact sum_congr rfl fun p _ => E_sum P _

theorem E_mul_sum {κ κ' : Type*} [Fintype κ] [Fintype κ'] (X : κ → Ω → ℝ) (Y : κ' → Ω → ℝ) :
    P.E (fun ω => (∑ p, X p ω) * ∑ p', Y p' ω) = ∑ p, ∑ p', P.E (fun ω => X p ω * Y p' ω) := by
  have h : (fun ω => (∑ p, X p ω) * ∑ p', Y p' ω) = fun ω => ∑ p, ∑ p', X p ω * Y p' ω := by
    funext ω
    rw [sum_mul_sum]
  rw [h, E_sum]
  exact sum_congr rfl fun p _ => E_sum P _

theorem uniform_E [Nonempty Ω] (X : Ω → ℝ) :
    (uniform Ω).E X = (∑ ω, X ω) / Fintype.card Ω := by
  simp only [E, uniform]
  rw [← mul_sum]
  ring

end Moments

/-! ### Product laws: resampling one coordinate -/

section PiTools

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Resampling one coordinate does not change an expectation under a product law. -/
theorem E_pi_resample (Q : ι → FinProb D) (j : ι) (F : (ι → D) → ℝ) :
    (pi Q).E F = (pi Q).E fun x => (Q j).E fun d => F (Function.update x j d) := by
  have hw : ∀ (x : ι → D) (d : D),
      (pi Q).w x * (Q j).w d = (pi Q).w (Function.update x j d) * (Q j).w (x j) := by
    intro x d
    simp only [pi]
    rw [← Finset.mul_prod_erase univ (fun i => (Q i).w (x i)) (mem_univ j),
      ← Finset.mul_prod_erase univ (fun i => (Q i).w (Function.update x j d i)) (mem_univ j),
      Function.update_self]
    have h : ∏ i ∈ univ.erase j, (Q i).w (Function.update x j d i)
        = ∏ i ∈ univ.erase j, (Q i).w (x i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [h]
    ring
  let e : (ι → D) × D → (ι → D) × D := fun p => (Function.update p.1 j p.2, p.1 j)
  have he : Function.Involutive e := fun p => by
    simp only [e, Function.update_idem, Function.update_eq_self, Function.update_self]
  calc (pi Q).E F = ∑ x, ∑ d, (pi Q).w x * (Q j).w d * F x := by
        simp only [E]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, ← mul_sum, sum_one, mul_one]
    _ = ∑ p : (ι → D) × D, (pi Q).w p.1 * (Q j).w p.2 * F p.1 :=
        (Fintype.sum_prod_type fun p : (ι → D) × D => (pi Q).w p.1 * (Q j).w p.2 * F p.1).symm
    _ = ∑ p : (ι → D) × D, (pi Q).w (e p).1 * (Q j).w (e p).2 * F (e p).1 :=
        (Equiv.sum_comp he.toPerm
          fun p : (ι → D) × D => (pi Q).w p.1 * (Q j).w p.2 * F p.1).symm
    _ = ∑ x, ∑ d, (pi Q).w x * ((Q j).w d * F (Function.update x j d)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
        show (pi Q).w (Function.update x j d) * (Q j).w (x j) * F (Function.update x j d) = _
        rw [← hw]
        ring
    _ = _ := by simp only [E, mul_sum]

/-- A function of coordinate `j` is independent of a function that does not read it. -/
theorem E_pi_factor (Q : ι → FinProb D) (j : ι) (f : D → ℝ) (R : (ι → D) → ℝ)
    (hR : ∀ x d, R (Function.update x j d) = R x) :
    (pi Q).E (fun x => f (x j) * R x) = (Q j).E f * (pi Q).E R := by
  rw [E_pi_resample Q j]
  have h : ∀ x : ι → D,
      (Q j).E (fun d => f (Function.update x j d j) * R (Function.update x j d))
        = (Q j).E f * R x := by
    intro x
    simp only [Function.update_self, hR]
    exact E_mul_const _ _ _
  simp only [h]
  exact E_const_mul _ _ _

theorem E_pi_centered (Q : ι → FinProb D) (j : ι) (f : D → ℝ) (hf : (Q j).E f = 0)
    (R : (ι → D) → ℝ) (hR : ∀ x d, R (Function.update x j d) = R x) :
    (pi Q).E (fun x => f (x j) * R x) = 0 := by
  rw [E_pi_factor Q j f R hR, hf, zero_mul]

theorem E_pi_eval (Q : ι → FinProb D) (j : ι) (f : D → ℝ) :
    (pi Q).E (fun x => f (x j)) = (Q j).E f := by
  have h := E_pi_factor Q j f (fun _ => 1) (fun _ _ => rfl)
  simpa [E_const] using h

theorem E_pi_two (Q : ι → FinProb D) {j l : ι} (hjl : j ≠ l) (f g : D → ℝ) :
    (pi Q).E (fun x => f (x j) * g (x l)) = (Q j).E f * (Q l).E g := by
  rw [E_pi_factor Q j f (fun x => g (x l))
    (fun x d => by rw [Function.update_of_ne hjl.symm]), E_pi_eval]

end PiTools

end FinProb

end Chain

/-! ## Step 5b of Lemma 5.4: the variance of a quadratic form in independent centered entries

For independent centered `ξ_j` with variance `s` and fourth moment at most `3 s²`, and a symmetric
`G`, `Var(ξᵀ G ξ) ≤ 2 s² ‖G‖_F²` and `E ξᵀ G ξ = s · tr G`. -/

namespace Chain

namespace FinProb

section QuadForm

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- The diagonal part of the centered quadratic form. -/
def qfA (ξ : D → ℝ) (s : ℝ) (G : ι → ι → ℝ) (x : ι → D) : ℝ :=
  ∑ j, G j j * (ξ (x j) ^ 2 - s)

/-- The off-diagonal part of the quadratic form. -/
def qfB (ξ : D → ℝ) (G : ι → ι → ℝ) (x : ι → D) : ℝ :=
  ∑ p : ι × ι, if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))

omit [Fintype D] in
theorem qf_split (ξ : D → ℝ) (s : ℝ) (G : ι → ι → ℝ) (x : ι → D) :
    ∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j = qfA ξ s G x + qfB ξ G x := by
  unfold qfA qfB
  rw [Fintype.sum_prod_type, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ k, G j k * (ξ (x j) * ξ (x k))
      = (if j = k then G j k * (ξ (x j) * ξ (x k)) else 0)
        + (if j = k then 0 else G j k * (ξ (x j) * ξ (x k))) := by
    intro k
    split_ifs <;> simp
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq univ j]
  simp only [mem_univ, ↓reduceIte]
  ring

variable (Q : ι → FinProb D) (ξ : D → ℝ) {s : ℝ}

theorem E_qfA (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s) (G : ι → ι → ℝ) :
    (pi Q).E (qfA ξ s G) = 0 := by
  show (pi Q).E (fun x => ∑ j, G j j * (ξ (x j) ^ 2 - s)) = 0
  rw [E_sum]
  refine sum_eq_zero fun j _ => ?_
  refine (E_pi_eval Q j (fun d => G j j * (ξ d ^ 2 - s))).trans ?_
  rw [E_const_mul, E_sub, hm2, E_const, sub_self, mul_zero]

theorem E_qfA_sq (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfA ξ s G x ^ 2) ≤ 2 * s ^ 2 * ∑ j, G j j ^ 2 := by
  show (pi Q).E (fun x => (∑ j, G j j * (ξ (x j) ^ 2 - s)) ^ 2) ≤ _
  rw [E_sq_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hc : (Q j).E (fun d => G j j * (ξ d ^ 2 - s)) = 0 := by
    rw [E_const_mul, E_sub, hm2, E_const, sub_self, mul_zero]
  refine (sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (mem_univ j) h)).trans_le ?_
  · exact (E_pi_two Q (Ne.symm hl) (fun d => G j j * (ξ d ^ 2 - s))
      (fun d => G l l * (ξ d ^ 2 - s))).trans (by rw [hc, zero_mul])
  · refine (E_pi_eval Q j
      (fun d => G j j * (ξ d ^ 2 - s) * (G j j * (ξ d ^ 2 - s)))).trans_le ?_
    have h2 : (fun d => G j j * (ξ d ^ 2 - s) * (G j j * (ξ d ^ 2 - s)))
        = fun d => G j j ^ 2 * (ξ d ^ 4 + (-(2 * s) * ξ d ^ 2 + s ^ 2)) := by
      funext d
      ring
    rw [h2, E_const_mul, E_add, E_add, E_const_mul, hm2, E_const]
    nlinarith [mul_nonneg (sq_nonneg (G j j)) (sub_nonneg.2 (hm4 j))]

theorem E_four_zero (hm1 : ∀ i, (Q i).E ξ = 0) {j k l m : ι} (hk : k ≠ j) (hl : l ≠ j)
    (hm : m ≠ j) (c : ℝ) :
    (pi Q).E (fun x => c * (ξ (x j) * ξ (x k) * (ξ (x l) * ξ (x m)))) = 0 := by
  have h := E_pi_centered Q j ξ (hm1 j) (fun x => c * (ξ (x k) * (ξ (x l) * ξ (x m))))
    (by
      intro x d
      simp only [Function.update_of_ne hk, Function.update_of_ne hl, Function.update_of_ne hm])
  rw [← h]
  congr 1
  funext x
  ring

theorem E_qfB (hm1 : ∀ i, (Q i).E ξ = 0) (G : ι → ι → ℝ) : (pi Q).E (qfB ξ G) = 0 := by
  show (pi Q).E (fun x => ∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) = 0
  rw [E_sum]
  refine sum_eq_zero fun p _ => ?_
  obtain ⟨j, k⟩ := p
  dsimp only
  by_cases hjk : j = k
  · simp [hjk, E_const]
  · simp only [hjk, ↓reduceIte]
    have h := E_pi_two Q hjk (fun d => G j k * ξ d) ξ
    rw [hm1 k, mul_zero] at h
    rw [← h]
    congr 1
    funext x
    ring

theorem E_qfB_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfB ξ G x ^ 2)
      = ∑ p : ι × ι, if p.1 = p.2 then 0
          else s ^ 2 * (G p.1 p.2 ^ 2 + G p.1 p.2 * G p.2 p.1) := by
  show (pi Q).E (fun x => (∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) ^ 2) = _
  rw [E_sq_sum]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨j, k⟩ := p
  dsimp only
  by_cases hjk : j = k
  · simp [hjk, E_const]
  · simp only [hjk, ↓reduceIte]
    have hne : ((j, k) : ι × ι) ≠ (k, j) := fun h => hjk (Prod.ext_iff.1 h).1
    have hsq : ∀ c c' : ℝ, (pi Q).E (fun x => c * (ξ (x j) * ξ (x k)) * (c' * (ξ (x k) * ξ (x j))))
        = c * c' * s ^ 2 := by
      intro c c'
      have h := E_pi_two Q hjk (fun d => c * ξ d ^ 2) (fun d => c' * ξ d ^ 2)
      rw [E_const_mul, E_const_mul, hm2, hm2] at h
      rw [show c * c' * s ^ 2 = c * s * (c' * s) by ring, ← h]
      congr 1
      funext x
      ring
    rw [sum_eq_add (j, k) (k, j) hne ?_ (fun h => absurd (mem_univ _) h)
      (fun h => absurd (mem_univ _) h)]
    · dsimp only
      simp only [hjk, Ne.symm hjk, ↓reduceIte]
      have h1 : (pi Q).E (fun x => G j k * (ξ (x j) * ξ (x k)) * (G j k * (ξ (x j) * ξ (x k))))
          = G j k * G j k * s ^ 2 := by
        rw [← hsq (G j k) (G j k)]
        congr 1
        funext x
        ring
      rw [h1, hsq]
      ring
    · rintro ⟨l, m⟩ - ⟨h1, h2⟩
      dsimp only
      by_cases hlm : l = m
      · simp [hlm, E_const]
      · simp only [hlm, ↓reduceIte]
        by_cases hj : l ≠ j ∧ m ≠ j
        · have h := E_four_zero Q ξ hm1 (Ne.symm hjk) hj.1 hj.2 (G j k * G l m)
          rw [← h]
          congr 1
          funext x
          ring
        · by_cases hk : l ≠ k ∧ m ≠ k
          · have h := E_four_zero Q ξ hm1 hjk hk.1 hk.2 (G j k * G l m)
            rw [← h]
            congr 1
            funext x
            ring
          · exfalso
            have h1' : ¬ (l = j ∧ m = k) := fun h => h1 (Prod.ext h.1 h.2)
            have h2' : ¬ (l = k ∧ m = j) := fun h => h2 (Prod.ext h.1 h.2)
            by_cases a1 : l = j <;> by_cases a2 : m = j <;> by_cases a3 : l = k <;>
              by_cases a4 : m = k <;> simp_all

theorem E_qfA_mul_qfB (hm1 : ∀ i, (Q i).E ξ = 0) (G : ι → ι → ℝ) :
    (pi Q).E (fun x => qfA ξ s G x * qfB ξ G x) = 0 := by
  show (pi Q).E (fun x => (∑ j, G j j * (ξ (x j) ^ 2 - s)) * ∑ p : ι × ι,
    if p.1 = p.2 then 0 else G p.1 p.2 * (ξ (x p.1) * ξ (x p.2))) = 0
  rw [E_mul_sum]
  refine sum_eq_zero fun j _ => sum_eq_zero fun p _ => ?_
  obtain ⟨l, m⟩ := p
  dsimp only
  by_cases hlm : l = m
  · simp [hlm, E_const]
  · simp only [hlm, ↓reduceIte]
    by_cases hl : l = j
    · have hmj : m ≠ j := fun h => hlm (hl.trans h.symm)
      have h := E_pi_centered Q m ξ (hm1 m)
        (fun x => G j j * (ξ (x j) ^ 2 - s) * G l m * ξ (x l))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hmj), Function.update_of_ne hlm])
      rw [← h]
      congr 1
      funext x
      ring
    · have h := E_pi_centered Q l ξ (hm1 l)
        (fun x => G j j * (ξ (x j) ^ 2 - s) * G l m * ξ (x m))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hl), Function.update_of_ne (Ne.symm hlm)])
      rw [← h]
      congr 1
      funext x
      ring

/-- The mean of the quadratic form is `s · tr G`. -/
theorem E_quadForm (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (G : ι → ι → ℝ) :
    (pi Q).E (fun x => ∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j) = 0 := by
  simp only [qf_split]
  rw [E_add, E_qfA Q ξ hm2, E_qfB Q ξ hm1, add_zero]

/-- **Variance of a quadratic form** (completeness-v2.md Lemma 5.4 Step 5b, first bound). -/
theorem E_quadForm_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (G : ι → ι → ℝ)
    (hG : ∀ j k, G j k = G k j) :
    (pi Q).E (fun x => (∑ j, ∑ k, G j k * (ξ (x j) * ξ (x k)) - s * ∑ j, G j j) ^ 2)
      ≤ 2 * s ^ 2 * ∑ j, ∑ k, G j k ^ 2 := by
  simp only [qf_split]
  have h : (fun x => (qfA ξ s G x + qfB ξ G x) ^ 2)
      = fun x => qfA ξ s G x ^ 2 + (2 * (qfA ξ s G x * qfB ξ G x) + qfB ξ G x ^ 2) := by
    funext x
    ring
  rw [h, E_add, E_add, E_const_mul, E_qfA_mul_qfB Q ξ hm1, E_qfB_sq Q ξ hm1 hm2]
  have hA := E_qfA_sq Q ξ hm2 hm4 G
  have hB : (∑ p : ι × ι, if p.1 = p.2 then 0
        else s ^ 2 * (G p.1 p.2 ^ 2 + G p.1 p.2 * G p.2 p.1))
      = 2 * s ^ 2 * ∑ j, ∑ k, (if j = k then 0 else G j k ^ 2) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    split_ifs
    · simp
    · rw [hG k j]
      ring
  have hD : ∑ j, ∑ k, G j k ^ 2
      = ∑ j, G j j ^ 2 + ∑ j, ∑ k, (if j = k then 0 else G j k ^ 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h : ∀ k, G j k ^ 2
        = (if j = k then G j k ^ 2 else 0) + (if j = k then 0 else G j k ^ 2) := by
      intro k
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq univ j]
    simp only [mem_univ, ↓reduceIte]
  rw [hB, hD]
  linarith

end QuadForm

end FinProb

end Chain

/-! ## Step 5c of Lemma 5.4: the cross term

`T = Σ_j ξ_j a_j`, where the coefficient `a_j` of a coordinate in column `e` may read the
coordinates of column `e'` only if `Rd e e'`, and never those of its own column. Then
`E T = 0` and `E T² ≤ n · s · E Σ_j a_j²`, with `n` a bound on the number of columns `e'` that
read `e` and are read by it, `e` included. -/

namespace Chain

namespace FinProb

section CrossTerm

variable {ι D Ec : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec] [DecidableEq Ec]

theorem E_cross (Q : ι → FinProb D) (ξ : D → ℝ) (hm1 : ∀ i, (Q i).E ξ = 0)
    (a : (ι → D) → ι → ℝ) (hself : ∀ j x d, a (Function.update x j d) j = a x j) :
    (pi Q).E (fun x => ∑ j, ξ (x j) * a x j) = 0 := by
  rw [E_sum]
  exact sum_eq_zero fun j _ => E_pi_centered Q j ξ (hm1 j) (fun x => a x j) (hself j)

theorem E_cross_sq (Q : ι → FinProb D) (ξ : D → ℝ) {s : ℝ} (hm1 : ∀ i, (Q i).E ξ = 0)
    (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s) (col : ι → Ec) (Rd : Ec → Ec → Prop)
    (hirr : ∀ e, ¬ Rd e e) (a : (ι → D) → ι → ℝ)
    (hdep : ∀ j l, ¬ Rd (col j) (col l) → ∀ x d, a (Function.update x l d) j = a x j)
    {n : ℕ} (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ n) :
    (pi Q).E (fun x => (∑ j, ξ (x j) * a x j) ^ 2)
      ≤ n * (s * (pi Q).E fun x => ∑ j, a x j ^ 2) := by
  set T : Ec → (ι → D) → ℝ := fun e x => ∑ j, if col j = e then ξ (x j) * a x j else 0 with hT
  have hsum : ∀ x, ∑ j, ξ (x j) * a x j = ∑ e, T e x := by
    intro x
    simp only [hT]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq univ (col j)]
    simp
  have hterm0 : ∀ j l, j ≠ l → (¬ Rd (col j) (col l) ∨ ¬ Rd (col l) (col j)) →
      (pi Q).E (fun x => ξ (x j) * a x j * (ξ (x l) * a x l)) = 0 := by
    intro j l hjl h
    rcases h with h | h
    · have h0 := E_pi_centered Q l ξ (hm1 l) (fun x => ξ (x j) * a x j * a x l)
        (by
          intro x d
          simp only [Function.update_of_ne hjl, hdep j l h, hdep l l (hirr _)])
      rw [← h0]
      congr 1
      funext x
      ring
    · have h0 := E_pi_centered Q j ξ (hm1 j) (fun x => a x j * (ξ (x l) * a x l))
        (by
          intro x d
          simp only [Function.update_of_ne (Ne.symm hjl), hdep j j (hirr _), hdep l j h])
      rw [← h0]
      congr 1
      funext x
      ring
  have hTT0 : ∀ e e', e' ≠ e → ¬ (Rd e e' ∧ Rd e' e) →
      (pi Q).E (fun x => T e x * T e' x) = 0 := by
    intro e e' hne hR
    simp only [hT]
    rw [E_mul_sum]
    refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    by_cases hj : col j = e
    · by_cases hl : col l = e'
      · simp only [hj, hl, ite_true]
        refine hterm0 j l (fun h => hne (by rw [← hl, ← hj, h])) ?_
        rw [hj, hl]
        exact not_and_or.1 hR
      · simp [hl, E_const]
    · simp [hj, E_const]
  have hTsq : ∀ e, (pi Q).E (fun x => T e x ^ 2)
      = ∑ j, if col j = e then s * (pi Q).E (fun x => a x j ^ 2) else 0 := by
    intro e
    simp only [hT]
    rw [E_sq_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : col j = e
    · simp only [hj, ite_true]
      refine (sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (mem_univ j) h)).trans ?_
      · by_cases hl' : col l = e
        · simp only [hl', ite_true]
          exact hterm0 j l (Ne.symm hl) (Or.inl (by rw [hj, hl']; exact hirr e))
        · simp [hl', E_const]
      · simp only [hj, ite_true]
        have h0 := E_pi_factor Q j (fun d => ξ d ^ 2) (fun x => a x j ^ 2)
          (by
            intro x d
            simp only [hdep j j (hirr _)])
        rw [hm2] at h0
        rw [← h0]
        congr 1
        funext x
        ring
    · simp [hj, E_const]
  have hc0 : ∀ e, 0 ≤ (pi Q).E (fun x => T e x ^ 2) := fun e =>
    E_nonneg _ fun _ => sq_nonneg _
  have hpair : ∀ e e', (pi Q).E (fun x => T e x * T e' x)
      ≤ if (e' = e ∨ (Rd e e' ∧ Rd e' e))
        then ((pi Q).E (fun x => T e x ^ 2) + (pi Q).E (fun x => T e' x ^ 2)) / 2 else 0 := by
    intro e e'
    split_ifs with h
    · have h1 : (pi Q).E (fun x => T e x * T e' x)
          ≤ (pi Q).E (fun x => 1 / 2 * (T e x ^ 2 + T e' x ^ 2)) :=
        E_mono _ fun x => by nlinarith [sq_nonneg (T e x - T e' x)]
      rw [E_const_mul, E_add] at h1
      linarith
    · exact (hTT0 e e' (not_or.1 h).1 (not_or.1 h).2).le
  obtain ⟨c, hc⟩ : ∃ c : Ec → ℝ, c = fun e => (pi Q).E (fun x => T e x ^ 2) := ⟨_, rfl⟩
  have hcT : ∀ e, (pi Q).E (fun x => T e x ^ 2) = c e := fun e => by rw [hc]
  simp only [hcT] at hpair hc0 hTsq
  have hPsymm : ∀ e e', (e' = e ∨ (Rd e e' ∧ Rd e' e)) ↔ (e = e' ∨ (Rd e' e ∧ Rd e e')) :=
    fun e e' => ⟨fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  have hfun : (fun x => (∑ j, ξ (x j) * a x j) ^ 2) = fun x => (∑ e, T e x) ^ 2 :=
    funext fun x => by rw [hsum x]
  rw [hfun, E_sq_sum]
  calc ∑ e, ∑ e', (pi Q).E (fun x => T e x * T e' x)
      ≤ ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then (c e + c e') / 2 else 0) :=
        sum_le_sum fun e _ => sum_le_sum fun e' _ => hpair e e'
    _ = ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0) := by
        have h1 : ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e' else 0)
            = ∑ e, ∑ e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
          simp only [hPsymm e' e]
        have h2 : ∀ e e', (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then (c e + c e') / 2 else 0)
            = 1 / 2 * (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e else 0)
              + 1 / 2 * (if (e' = e ∨ (Rd e e' ∧ Rd e' e)) then c e' else 0) := by
          intro e e'
          split_ifs <;> ring
        simp only [h2, sum_add_distrib, ← mul_sum]
        rw [h1]
        ring
    _ = ∑ e, (#(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) : ℝ) * c e := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ e, (n : ℝ) * c e :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hn e) (hc0 e)
    _ = n * (s * (pi Q).E fun x => ∑ j, a x j ^ 2) := by
        rw [E_sum, ← mul_sum]
        congr 1
        simp only [hTsq]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite_eq univ (col j)]
        simp

end CrossTerm

end FinProb

end Chain

/-! ## Step 5 of Lemma 5.4 on a product space: `‖z_3‖²_w = D + X + Q`

`γ` holds everything but the centered digits (the L3 masks, the L2 masks, the binary cells), with
any law `Λ`; `x` holds the centered digits `ξ`, independent of `γ` and of each other. The weighted
norm is `ξᵀ G_γ ξ + 2 Σ_j ξ_j a_j + Q`. -/

namespace Chain

namespace FinProb

section Norm

variable {Γ ι D Ec : Type*} [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec]
  [DecidableEq Ec]

/-- `X = Ξ − D + 2 Σ_e T_e` of Step 5e. -/
def normX (ξ : D → ℝ) (Dc : ℝ) (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ)
    (p : Γ × (ι → D)) : ℝ :=
  (∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) - Dc) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j

variable (Λ : FinProb Γ) (Q : ι → FinProb D) (ξ : D → ℝ) {s Dc : ℝ}
  (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ)

/-- Steps 5a and 5c: `E X = 0`. -/
theorem normX_mean (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hD : ∀ γ, s * ∑ j, G γ j j = Dc)
    (hself : ∀ γ j x d, a γ (Function.update x j d) j = a γ x j) :
    (Λ.prod fun _ => pi Q).E (normX ξ Dc G a) = 0 := by
  rw [E_prod]
  have h : ∀ γ, (pi Q).E (fun x => normX ξ Dc G a (γ, x)) = 0 := by
    intro γ
    show (pi Q).E (fun x => (∑ j, ∑ k, G γ j k * (ξ (x j) * ξ (x k)) - Dc)
      + 2 * ∑ j, ξ (x j) * a γ x j) = 0
    rw [E_add, E_const_mul, E_cross Q ξ hm1 (a γ) (hself γ), ← hD γ,
      E_quadForm Q ξ hm1 hm2 (G γ)]
    ring
  simp only [h]
  exact E_const _ 0

/-- Steps 5b, 5c and 5e: `E X² ≤ (sd(Ξ) + 2 sd(ΣT))²`. -/
theorem normX_sq (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = s)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * s ^ 2) (hs : 0 ≤ s)
    (hD : ∀ γ, s * ∑ j, G γ j j = Dc) (hGs : ∀ γ j k, G γ j k = G γ k j)
    {κ : ℝ} (hG : Λ.E (fun γ => ∑ j, ∑ k, G γ j k ^ 2) ≤ κ)
    (col : ι → Ec) (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hdep : ∀ γ j l, ¬ Rd (col j) (col l) → ∀ x d, a γ (Function.update x l d) j = a γ x j)
    {n : ℕ} (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ n)
    (Qr : Γ → (ι → D) → ℝ) {Kop EQ : ℝ} (hK : 0 ≤ Kop)
    (hop : ∀ γ x, ∑ j, a γ x j ^ 2 ≤ Kop * Qr γ x)
    (hQ : (Λ.prod fun _ => pi Q).E (fun p => Qr p.1 p.2) ≤ EQ) :
    (Λ.prod fun _ => pi Q).E (fun p => normX ξ Dc G a p ^ 2)
      ≤ (Real.sqrt (2 * s ^ 2 * κ) + Real.sqrt (4 * (n * (s * (Kop * EQ))))) ^ 2 := by
  refine E_add_sq_le _ (fun p : Γ × (ι → D) => ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) - Dc)
    (fun p => 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j) ?_ ?_
  · rw [E_prod]
    refine (Λ.E_mono fun γ => ?_).trans
      ((E_const_mul Λ (2 * s ^ 2) _).le.trans (mul_le_mul_of_nonneg_left hG (by positivity)))
    show (pi Q).E (fun x => (∑ j, ∑ k, G γ j k * (ξ (x j) * ξ (x k)) - Dc) ^ 2) ≤ _
    rw [← hD γ]
    exact E_quadForm_sq Q ξ hm1 hm2 hm4 (G γ) (hGs γ)
  · rw [E_prod]
    have h1 : ∀ γ, (pi Q).E (fun x => (2 * ∑ j, ξ (x j) * a γ x j) ^ 2)
        ≤ 4 * (n * (s * (Kop * (pi Q).E (Qr γ)))) := by
      intro γ
      have h2 : (fun x => (2 * ∑ j, ξ (x j) * a γ x j) ^ 2)
          = fun x => 4 * (∑ j, ξ (x j) * a γ x j) ^ 2 := by
        funext x
        ring
      rw [h2, E_const_mul]
      have h3 := E_cross_sq Q ξ hm1 hm2 col Rd hirr (a γ) (hdep γ) hn
      have h4 : (pi Q).E (fun x => ∑ j, a γ x j ^ 2) ≤ Kop * (pi Q).E (Qr γ) :=
        ((pi Q).E_mono (hop γ)).trans_eq (E_const_mul _ _ _)
      have h5 : (n : ℝ) * (s * (pi Q).E (fun x => ∑ j, a γ x j ^ 2))
          ≤ n * (s * (Kop * (pi Q).E (Qr γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hs) (Nat.cast_nonneg n)
      linarith
    refine (Λ.E_mono h1).trans ?_
    have h6 : (fun γ => 4 * (n * (s * (Kop * (pi Q).E (Qr γ)))))
        = fun γ => 4 * n * s * Kop * (pi Q).E (Qr γ) := by
      funext γ
      ring
    rw [h6, E_const_mul]
    rw [E_prod] at hQ
    have h7 : 4 * (n : ℝ) * s * Kop * Λ.E (fun γ => (pi Q).E (Qr γ))
        ≤ 4 * n * s * Kop * EQ :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    linarith

omit [Fintype Γ] [DecidableEq ι] [Fintype D] in
/-- The decomposition `ξᵀGξ + 2 Σ ξ_j a_j + Q = D + X + Q`. -/
theorem normX_decomp (Qr : Γ → (ι → D) → ℝ) (p : Γ × (ι → D)) :
    ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j
      + Qr p.1 p.2 = Dc + normX ξ Dc G a p + Qr p.1 p.2 := by
  unfold normX
  ring

end Norm

end FinProb

end Chain

/-! ## Steps 2 and 3 of Lemma 5.4: the two base-32 digits of `y_3 = z_3 + u^(3)`

`u^(3)` is uniform on `[−16, 15]`, coded as `d − 16` with `d : Fin 32` as in `C1.y3`. -/

namespace AkitaOffset

namespace L4

open OffsetDigit Chain Chain.FinProb

/-- The squared low digit of `x + (d − 16)`. -/
def lowSq (x : ℤ) (d : Fin 32) : ℝ := ((lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ^ 2

/-- The squared top digit of `x + (d − 16)`. -/
def topSq (x : ℤ) (d : Fin 32) : ℝ := ((top 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ^ 2

theorem even32 : Even 32 := ⟨16, rfl⟩

theorem half32 : half 32 = 16 := rfl

theorem mem_offsets (d : Fin 32) : (d.val : ℤ) - 16 ∈ offsets 32 := by
  have h := d.isLt
  simp only [offsets, half32, mem_Ico]
  omega

theorem sum_fin32 (F : ℤ → ℝ) : ∑ d : Fin 32, F ((d.val : ℤ) - 16) = ∑ u ∈ offsets 32, F u := by
  refine sum_nbij (fun d => (d.val : ℤ) - 16) (fun d _ => mem_offsets d) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    simp only at h
    exact Fin.ext (by omega)
  · intro u hu
    simp only [offsets, half32, coe_Ico, Set.mem_Ico] at hu
    refine ⟨⟨(u + 16).toNat, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    simp only
    omega

/-- D1: the low digit of `x + u` is uniform on `[−16, 15]` for every `x`. -/
theorem sum_low (g : ℤ → ℝ) (x : ℤ) :
    ∑ d : Fin 32, g (lowDigit 32 (x + ((d.val : ℤ) - 16))) = ∑ d : Fin 32, g ((d.val : ℤ) - 16) := by
  rw [sum_fin32 (fun u => g (lowDigit 32 (x + u))), sum_lowDigit even32 (by norm_num) x g,
    ← sum_fin32 g]

theorem lowSq_mean (x : ℤ) : (uniform (Fin 32)).E (lowSq x) = 171 / 2 := by
  rw [uniform_E]
  have h := sum_low (fun l => (l : ℝ) ^ 2) x
  have e : ∑ d : Fin 32, (((d.val : ℤ) - 16 : ℤ) : ℝ) ^ 2 = 2736 := by
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) - 16) ^ 2) 32]
    norm_num [Finset.sum_range_succ]
  rw [e] at h
  unfold lowSq
  rw [h]
  norm_num

theorem lowSq_sq_mean (x : ℤ) : (uniform (Fin 32)).E (fun d => lowSq x d ^ 2) = 26385 / 2 := by
  rw [uniform_E]
  have h := sum_low (fun l => ((l : ℝ) ^ 2) ^ 2) x
  have e : ∑ d : Fin 32, ((((d.val : ℤ) - 16 : ℤ) : ℝ) ^ 2) ^ 2 = 422160 := by
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun n => (((n : ℝ) - 16) ^ 2) ^ 2) 32]
    norm_num [Finset.sum_range_succ]
  rw [e] at h
  unfold lowSq
  rw [h]
  norm_num

/-- `Var(l²) = 23529/4` for a uniform low digit. -/
theorem lowSq_var (x : ℤ) : (uniform (Fin 32)).Var (lowSq x) = 23529 / 4 := by
  rw [Var_eq, lowSq_mean, lowSq_sq_mean]
  norm_num

theorem lowSq_nonneg (x : ℤ) (d : Fin 32) : 0 ≤ lowSq x d := sq_nonneg _

theorem lowSq_le (x : ℤ) (d : Fin 32) : lowSq x d ≤ 256 := by
  have h := lowDigit_mem even32 (by norm_num) (x + ((d.val : ℤ) - 16))
  simp only [offsets, half32, mem_Ico] at h
  have h1 : (-16 : ℝ) ≤ (lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) := by exact_mod_cast h.1
  have h2 : ((lowDigit 32 (x + ((d.val : ℤ) - 16)) : ℤ) : ℝ) ≤ 16 := by exact_mod_cast h.2.le
  unfold lowSq
  nlinarith

/-- D2: `E t² ≤ x²/1024 + 1/4`. -/
theorem topSq_mean_le (x : ℤ) :
    (uniform (Fin 32)).E (topSq x) ≤ (x : ℝ) ^ 2 / 1024 + 1 / 4 := by
  rw [uniform_E]
  have h := sum_fin32 (fun u => ((top 32 (x + u) : ℤ) : ℝ) ^ 2)
  have h2 := sum_top_sq_le even32 (by norm_num) x
  have h3 : (4 * ((32 : ℕ) : ℝ) ^ 2 * ∑ u ∈ offsets 32, ((top 32 (x + u) : ℤ) : ℝ) ^ 2)
      ≤ ((32 : ℕ) : ℝ) * (4 * (x : ℝ) ^ 2 + ((32 : ℕ) : ℝ) ^ 2) := by exact_mod_cast h2
  unfold topSq
  rw [h]
  simp only [Fintype.card_fin]
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h3 ⊢
  linarith

/-- D3: the top digit of `x + u` is `⌊x/32⌋` or `⌊x/32⌋ + 1`. -/
theorem topSq_cases (x : ℤ) (d : Fin 32) :
    topSq x d = ((x / 32 : ℤ) : ℝ) ^ 2 ∨ topSq x d = (((x / 32 : ℤ) : ℝ) + 1) ^ 2 := by
  have h := top_add_offset_cases even32 (by norm_num) (x := x) (m := x / 32) (r := x % 32)
    (by have := Int.mul_ediv_add_emod x 32; push_cast; omega) (Int.emod_nonneg _ (by norm_num))
    (Int.emod_lt_of_pos _ (by norm_num)) (mem_offsets d)
  unfold topSq
  rcases h with h | h
  · left
    rw [h]
  · right
    rw [h]
    push_cast
    ring

/-- Lemma 5.1, consequence of D3: `Var(t² | x) ≤ (|x|/32 + 1/2)²`. -/
theorem topSq_var_le (x : ℤ) :
    (uniform (Fin 32)).Var (topSq x) ≤ (|(x : ℝ)| / 32 + 1 / 2) ^ 2 := by
  set m : ℝ := ((x / 32 : ℤ) : ℝ) with hm
  have hlo : 32 * m ≤ (x : ℝ) := by
    have h : 32 * (x / 32) ≤ x := by
      have := Int.emod_nonneg x (show (32 : ℤ) ≠ 0 by norm_num)
      have := Int.mul_ediv_add_emod x 32
      omega
    rw [hm]
    exact_mod_cast h
  have hhi : (x : ℝ) < 32 * m + 32 := by
    have h : x < 32 * (x / 32) + 32 := by
      have := Int.emod_lt_of_pos x (show (0 : ℤ) < 32 by norm_num)
      have := Int.mul_ediv_add_emod x 32
      omega
    rw [hm]
    exact_mod_cast h
  have habs : |m + 1 / 2| ≤ |(x : ℝ)| / 32 + 1 / 2 := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (x : ℝ)
      linarith
    · have := le_abs_self (x : ℝ)
      linarith
  refine ((uniform (Fin 32)).Var_le_E_sq_sub (topSq x) ((m ^ 2 + (m + 1) ^ 2) / 2)).trans ?_
  refine (E_le_of_le _ fun d => ?_)
  have hc : (topSq x d - (m ^ 2 + (m + 1) ^ 2) / 2) ^ 2 = (m + 1 / 2) ^ 2 := by
    rcases topSq_cases x d with h | h <;> rw [h] <;> ring
  rw [hc]
  exact sq_le_sq' (by linarith [(abs_le.1 habs).1, abs_nonneg (m + 1 / 2), neg_abs_le (m + 1 / 2)])
    ((le_abs_self _).trans habs)

end L4

end AkitaOffset

/-! ## Steps 2, 3 and 6 of Lemma 5.4 over an abstract law of `z_3` -/

namespace Chain

namespace FinProb

theorem Pr_prod_fst {α β : Type*} [Fintype α] [Fintype β] (P : FinProb α) (Q : α → FinProb β)
    (A : α → Prop) : (P.prod Q).Pr (fun p => A p.1) = P.Pr A := by
  rw [Pr_prod]
  unfold Pr
  exact congrArg P.E (funext fun a => E_const (Q a) (if A a then 1 else 0))

section PiSum

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

theorem E_pi_sum (Q : ι → FinProb D) (f : ι → D → ℝ) :
    (pi Q).E (fun x => ∑ i, f i (x i)) = ∑ i, (Q i).E (f i) := by
  rw [E_sum]
  exact sum_congr rfl fun i _ => E_pi_eval Q i (f i)

/-- The variance of a sum of functions of distinct coordinates. -/
theorem E_pi_sum_centered_sq (Q : ι → FinProb D) (f : ι → D → ℝ) :
    (pi Q).E (fun x => (∑ i, f i (x i) - ∑ i, (Q i).E (f i)) ^ 2) = ∑ i, (Q i).Var (f i) := by
  have h : (fun x : ι → D => (∑ i, f i (x i) - ∑ i, (Q i).E (f i)) ^ 2)
      = fun x => (∑ i, (f i (x i) - (Q i).E (f i))) ^ 2 := by
    funext x
    rw [sum_sub_distrib]
  have hc : ∀ l, (Q l).E (fun d => f l d - (Q l).E (f l)) = 0 := fun l => by
    rw [E_sub, E_const, sub_self]
  rw [h, E_sq_sum]
  refine sum_congr rfl fun i _ => ?_
  refine (sum_eq_single i (fun l _ hl => ?_) (fun h => absurd (mem_univ i) h)).trans ?_
  · exact (E_pi_two Q (Ne.symm hl) (fun d => f i d - (Q i).E (f i))
      (fun d => f l d - (Q l).E (f l))).trans (by rw [hc, zero_mul])
  · refine (E_pi_eval Q i (fun d => (f i d - (Q i).E (f i)) * (f i d - (Q i).E (f i)))).trans ?_
    unfold Var
    congr 1
    funext d
    ring

end PiSum

end FinProb

end Chain

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

section Entry

variable {H : Type*} [Fintype H] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd]
  [DecidableEq Fd] [Fintype DF]

omit [DecidableEq I] in
/-- Step 3: `Var(H | z) ≤ 2 (‖z‖²_w/1024 + (W ‖z‖²_w)^{1/2}/32 + W/4)` for weights in `[0, 2]`. -/
theorem top_var_le (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw2 : ∀ i, w i ≤ 2) (z : I → ℤ) :
    ∑ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ 2 * ((∑ i, w i * (z i : ℝ) ^ 2) / 1024
          + Real.sqrt ((∑ i, w i) * ∑ i, w i * (z i : ℝ) ^ 2) / 32 + (∑ i, w i) / 4) := by
  have h1 : ∀ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ 2 * (w i * (z i : ℝ) ^ 2 / 1024 + w i * |(z i : ℝ)| / 32 + w i / 4) := by
    intro i
    rw [Var_const_mul]
    have hv := topSq_var_le (z i)
    have hsq : (|(z i : ℝ)| / 32 + 1 / 2) ^ 2
        = (z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4 := by
      rw [add_sq, div_pow, sq_abs]
      ring
    rw [hsq] at hv
    have hb0 : 0 ≤ (z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4 := by positivity
    have hw : w i ^ 2 ≤ 2 * w i := by nlinarith [hw0 i, hw2 i]
    calc w i ^ 2 * (uniform (Fin 32)).Var (topSq (z i))
        ≤ w i ^ 2 * ((z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4) :=
          mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ ≤ 2 * w i * ((z i : ℝ) ^ 2 / 1024 + |(z i : ℝ)| / 32 + 1 / 4) :=
          mul_le_mul_of_nonneg_right hw hb0
      _ = _ := by ring
  have hcs : ∑ i, w i * |(z i : ℝ)|
      ≤ Real.sqrt ((∑ i, w i) * ∑ i, w i * (z i : ℝ) ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * |(z i : ℝ)|)
    have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * |(z i : ℝ)|) = w i * |(z i : ℝ)| := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 i)]
    have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw0 i)
    have e3 : ∀ i, (Real.sqrt (w i) * |(z i : ℝ)|) ^ 2 = w i * (z i : ℝ) ^ 2 := by
      intro i
      rw [mul_pow, Real.sq_sqrt (hw0 i), sq_abs]
    simp only [e1, e2, e3] at h
    rwa [← Real.sqrt_mul (sum_nonneg fun i _ => hw0 i)] at h
  calc ∑ i, (uniform (Fin 32)).Var (fun d => w i * topSq (z i) d)
      ≤ ∑ i, 2 * (w i * (z i : ℝ) ^ 2 / 1024 + w i * |(z i : ℝ)| / 32 + w i / 4) :=
        sum_le_sum fun i _ => h1 i
    _ = 2 * ((∑ i, w i * (z i : ℝ) ^ 2) / 1024 + (∑ i, w i * |(z i : ℝ)|) / 32
          + (∑ i, w i) / 4) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_div, sum_div, sum_div]
    _ ≤ _ := by linarith

/-- **Lemma 5.4, Steps 2, 3 and 6**, for any law `μ` of the history that fixes `z_3 = z h`, a
fresh uniform `u^(3)` and fresh field units `XF`. `‖z_3‖²_w = Dc + X + Qr` with `E X = 0`,
`E X² ≤ VX`, `Qr ≥ 0` and `E Qr ≤ EQ` are the outputs of Step 5; `binB` bounds the binary cells. -/
theorem entry_abstract (μ : FinProb H) (z : H → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∀ i, w i ≤ 2) (QF : FinProb DF) (XF : Fd → DF → ℝ) {W1 W2 μF V M : ℝ}
    (hW1 : ∑ i, w i = W1) (hW2 : ∑ i, w i ^ 2 = W2) (hFmean : ∑ f, QF.E (XF f) ≤ μF)
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ M) (hM : 341 ≤ M)
    (hV : 23529 / 4 * W2 + ∑ f, QF.Var (XF f) ≤ V) (hV0 : 0 < V)
    (X Qr : H → ℝ) {Dc VX EQ : ℝ} (hN : ∀ h, ∑ i, w i * (z h i : ℝ) ^ 2 = Dc + X h + Qr h)
    (hQ0 : ∀ h, 0 ≤ Qr h) (hX0 : μ.E X = 0) (hX2 : μ.E (fun h => X h ^ 2) ≤ VX)
    (hQ : μ.E Qr ≤ EQ) {δF δt sX sQ binB e4 : ℝ} (hδF : 0 ≤ δF) (hδt : 0 < δt) (hsX : 0 < sX)
    (hsQ : 0 < sQ)
    (he4 : 171 / 2 * W1 + μF + binB + W1 / 4 + Dc / 1024 + δF + δt + sX + sQ ≤ e4) :
    ((μ.prod fun _ => pi fun _ : I => uniform (Fin 32)).prod fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + binB)
      ≤ Real.exp (-(δF ^ 2) / (2 * (V + M * δF / 3)))
        + 2 * ((Dc + EQ) / 1024 + Real.sqrt (W1 * (Dc + EQ)) / 32 + W1 / 4)
          / (2 * ((Dc + EQ) / 1024 + Real.sqrt (W1 * (Dc + EQ)) / 32 + W1 / 4) + δt ^ 2)
        + VX / (VX + (1024 * sX) ^ 2) + EQ / (1024 * sQ) := by
  set U : FinProb (I → Fin 32) := pi fun _ : I => uniform (Fin 32) with hU
  set Φ : FinProb (Fd → DF) := pi fun _ : Fd => QF with hΦ
  set HC : H → ℝ := fun h => ∑ i, (uniform (Fin 32)).E (fun d => w i * topSq (z h i) d) with hHC
  have hW10 : 0 ≤ W1 := hW1 ▸ sum_nonneg fun i _ => hw0 i
  have hHCle : ∀ h, HC h ≤ (Dc + X h + Qr h) / 1024 + W1 / 4 := by
    intro h
    rw [← hN h, ← hW1, sum_div, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [E_const_mul]
    have := mul_le_mul_of_nonneg_left (topSq_mean_le (z h i)) (hw0 i)
    linarith
  have hEN : μ.E (fun h => Dc + X h + Qr h) ≤ Dc + EQ := by
    rw [E_add, E_add, E_const, hX0]
    linarith
  have hcover : ∀ ω : (H × (I → Fin 32)) × (Fd → DF),
      e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + binB →
      ((171 / 2 * W1 + μF + δF ≤ ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f)
        ∨ δt ≤ ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) - HC ω.1.1)
        ∨ 1024 * sX ≤ X ω.1.1) ∨ 1024 * sQ ≤ Qr ω.1.1 := by
    intro ω hω
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    have := hHCle ω.1.1
    linarith
  refine (Pr_mono _ hcover).trans ?_
  refine (Pr_or_le _ _ _).trans (add_le_add ((Pr_or_le _ _ _).trans (add_le_add
    ((Pr_or_le _ _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [Pr_prod, E_prod]
    refine E_le_of_le _ fun h => ?_
    have hm : ∀ i, (uniform (Fin 32)).E (fun d => w i * lowSq (z h i) d) = w i * (171 / 2) :=
      fun i => by rw [E_const_mul, lowSq_mean]
    refine bernstein_two_blocks (fun _ : I => uniform (Fin 32)) (fun _ : Fd => QF)
      (fun i d => w i * lowSq (z h i) d) XF ?_ ?_ hFM ?_ hV0 (by linarith) hδF
    · simp only [hm]
      rw [← sum_mul, hW1]
      linarith
    · intro i d
      rw [hm]
      have h1 := mul_le_mul_of_nonneg_left (lowSq_le (z h i) d) (hw0 i)
      nlinarith [hw0 i, hw2 i]
    · have hv : ∀ i, (uniform (Fin 32)).Var (fun d => w i * lowSq (z h i) d)
          = w i ^ 2 * (23529 / 4) := fun i => by rw [Var_const_mul, lowSq_var]
      simp only [hv]
      rw [← sum_mul, hW2]
      linarith
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) =>
      δt ≤ ∑ i, w i * topSq (z p.1 i) (p.2 i) - HC p.1)]
    refine cantelli _ (fun p : H × (I → Fin 32) => ∑ i, w i * topSq (z p.1 i) (p.2 i) - HC p.1)
      ?_ ?_ hδt
    · rw [E_prod]
      refine (E_le_of_le _ fun h => le_of_eq ?_)
      show U.E (fun u => ∑ i, w i * topSq (z h i) (u i) - HC h) = 0
      rw [E_sub, E_const, hU,
        E_pi_sum (fun _ : I => uniform (Fin 32)) (fun i d => w i * topSq (z h i) d)]
      exact sub_self _
    · rw [E_prod]
      have h1 : ∀ h, U.E (fun u => (∑ i, w i * topSq (z h i) (u i) - HC h) ^ 2)
          ≤ 1 / 512 * (Dc + X h + Qr h)
            + (1 / 16 * Real.sqrt (W1 * (Dc + X h + Qr h)) + W1 / 2) := by
        intro h
        have h2 := E_pi_sum_centered_sq (fun _ : I => uniform (Fin 32))
          (fun i d => w i * topSq (z h i) d)
        have h3 := top_var_le w hw0 hw2 (z h)
        rw [hN h, hW1] at h3
        rw [hU, hHC]
        rw [h2]
        linarith
      refine (μ.E_mono h1).trans ?_
      rw [E_add, E_add, E_const_mul, E_const_mul, E_const]
      have h4 : μ.E (fun h => Real.sqrt (W1 * (Dc + X h + Qr h)))
          ≤ Real.sqrt (W1 * (Dc + EQ)) := by
        refine (E_sqrt_le μ _ fun h => ?_).trans (Real.sqrt_le_sqrt ?_)
        · rw [← hN h]
          exact mul_nonneg hW10 (sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))
        · rw [E_const_mul]
          exact mul_le_mul_of_nonneg_left hEN hW10
      linarith
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) => 1024 * sX ≤ X p.1),
      Pr_prod_fst _ _ (fun h : H => 1024 * sX ≤ X h)]
    exact cantelli μ X hX0.le hX2 (by positivity)
  · rw [Pr_prod_fst _ _ (fun p : H × (I → Fin 32) => 1024 * sQ ≤ Qr p.1),
      Pr_prod_fst _ _ (fun h : H => 1024 * sQ ≤ Qr h)]
    exact (markov μ Qr hQ0 (by positivity)).trans
      (div_le_div_of_nonneg_right hQ (by positivity))

end Entry

end L4

end AkitaOffset

/-! ## The constants of Lemma 5.4 at C1 and the value of `T_4in`

Parameters (completeness-v2.md Section 8): `δ_F = 192,871`, `δ_t = 37,656`, `s = 254,883`,
`q = 567,090`. Inputs, each rounded up from the exact rational of `completeness-v2/v2.py`
(`l4entry/numbers.py` prints them):
* `E_Q ≤ 39,879,985.9776081`,
* `E ‖G‖_F² = Σ_e (m_e · E‖K_r‖_F² + m_e (m_e − 1) · Σ_k d_k²) ≤ 60,945,032,805.4761`,
* `V_LF ≤ 2,838,639,495.5124`, `M_LF ≤ 2,050.99998066`. -/

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

/-- `Bernstein.exp_neg_le` with the lower bound for `e` as a parameter. -/
theorem exp_neg_le2 (k n : ℕ) {e0 f x c : ℝ} (he0 : 0 ≤ e0) (he : e0 ≤ Real.exp 1)
    (hf : 0 ≤ f) (hx : k + f ≤ x) (hc : 0 ≤ c)
    (h : 1 ≤ c * (e0 ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ))) :
    Real.exp (-x) ≤ c := by
  have h1 : e0 ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ he0 he k
  have h2 := Real.sum_le_exp_of_nonneg hf n
  have h3 : Real.exp k * Real.exp f ≤ Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hx
  have h4 : e0 ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ) ≤ Real.exp k * Real.exp f :=
    mul_le_mul h1 h2 (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

theorem e0_le : (2.718281828459 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 18
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_LF(δ_F)` to 15 digits. `Bernstein.tail_LF_le` gives `0.001908489`, which is too coarse
for the 12-digit table value of `T_4in`. -/
theorem tail_F_le :
    Real.exp (-((192871 : ℝ) ^ 2) / (2 * (2838639495.5124 + 2050.99998066 * 192871 / 3)))
      ≤ 0.001908488989709 := by
  rw [neg_div]
  refine exp_neg_le2 6 14 (e0 := 2.718281828459) (f := 0.261443454877) (by norm_num) e0_le
    (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem frac_mono {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    a / (a + c) ≤ b / (b + c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sqrt_le_of_sq {v r : ℝ} (hr : 0 ≤ r) (h : v ≤ r ^ 2) : Real.sqrt v ≤ r :=
  Real.sqrt_le_iff.2 ⟨hr, h⟩

/-- `(W · E‖z_3‖²_w)^{1/2}` of Step 3. -/
theorem r1_bound :
    Real.sqrt (114688 * (1210582240 + 39879985.9776081)) ≤ 11975517.181855652 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- `sd(Ξ)` of Step 5b. -/
theorem r2_bound :
    Real.sqrt (2 * (85 / 4 : ℝ) ^ 2 * 60945032805.4761) ≤ 7418961.029176903 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- `2 sd(ΣT)` of Step 5c. -/
theorem r3_bound :
    Real.sqrt (4 * (((5 : ℕ) : ℝ) * (85 / 4 * (38440 * 39879985.9776081))))
      ≤ 25524876.707169098 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- The four terms of Lemma 5.4 after the coupling, and the coupling cost
`TV = 42,240 · 99 / 2^32`, sum to at most the table value of `T_4in`. -/
theorem parts_sum :
    (0.001908488989709 : ℝ)
      + 2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32 + 114688 / 4)
        / (2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32 + 114688 / 4)
          + 37656 ^ 2)
      + (7418961.029176903 + 25524876.707169098) ^ 2
        / ((7418961.029176903 + 25524876.707169098) ^ 2 + (1024 * 254883) ^ 2)
      + 39879985.9776081 / (1024 * 567090)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  norm_num

/-- `E_Q ≤ W* · (262,528 + 229,376 (E z_2²/65,536 + 1/4) + 43,008)` at the sharp inputs. -/
theorem EQ0_of_inputs {Wstar ez2 : ℝ} (hW : Wstar ≤ 54.407602653973)
    (hz0 : 0 ≤ ez2) (hz : ez2 ≤ 105744.4398224) :
    Wstar * (262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008) ≤ 39879985.9776081 := by
  have h1 : 262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008
      ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by linarith
  have h2 : (0 : ℝ) ≤ 262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008 := by positivity
  calc Wstar * (262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008)
      ≤ 54.407602653973 * (262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008) :=
        mul_le_mul hW h1 h2 (by norm_num)
    _ ≤ 39879985.9776081 := by norm_num

/-- `E‖G‖_F² ≤ Σ_e (m_e · E‖K_r‖_F² + m_e (m_e − 1) Σ_k d_k²)` at the sharp inputs, with
`Σ_e m_e = 4,688`, `Σ_e m_e (m_e − 1) = 38,304` and
`E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960 = 2,996,656`. -/
theorem kappa0_of_inputs {Sd2 : ℝ} (h : Sd2 ≤ 1224329.299224) :
    4688 * (62 * 22568 + 4 * 416 * 960) + 38304 * Sd2 ≤ (60945032805.4761 : ℝ) := by
  linarith

end L4

end AkitaOffset

/-! ## Lemma 5.4 under the coupled law -/

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

section Units

variable {Fd DF : Type*} [Fintype Fd] [Fintype DF]

/-- The field units of `Φ_4`: coefficient `f` contributes `wF f · g`, with `g` the sum of the
seven squared base-32 digits. The three numbers are the field digit laws of slice 11
(`budget.field_stats(32, 7)`). -/
theorem field_units (QF : FinProb DF) (g : DF → ℝ) (wF : Fd → ℝ) (hw0 : ∀ f, 0 ≤ wF f)
    (hw2 : ∀ f, wF f ≤ 2) (hW1 : ∑ f, wF f = 108 * 224) (hW2 : ∑ f, wF f ^ 2 = 108 * 416)
    (hmean : QF.E g = 2209760664406 / 4294967197)
    (hvar : QF.Var g ≤ 651091574514910429520658 / 18446743223306036809)
    (hmax : ∀ d, g d ≤ 1540) :
    (∑ f, QF.E (fun d => wF f * g d) ≤ 108 * 224 * (2209760664406 / 4294967197))
      ∧ (∀ f d, wF f * g d - QF.E (fun d => wF f * g d) ≤ 2050.99998066)
      ∧ ∑ f, QF.Var (fun d => wF f * g d)
          ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [E_const_mul, hmean]
    rw [← sum_mul, hW1]
  · intro f d
    rw [E_const_mul, hmean]
    have h1 := mul_le_mul_of_nonneg_left (hmax d) (hw0 f)
    nlinarith [hw0 f, hw2 f]
  · simp only [Var_const_mul]
    calc ∑ f, wF f ^ 2 * QF.Var g
        ≤ ∑ f, wF f ^ 2 * (651091574514910429520658 / 18446743223306036809) :=
          sum_le_sum fun f _ => mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
      _ = _ := by rw [← sum_mul, hW2]

end Units

section EntryC1

variable {H : Type*} [Fintype H] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd]
  [DecidableEq Fd] [Fintype DF]

/-- `entry_abstract` at the constants of C1: Steps 2, 3 and 6 of Lemma 5.4 with the outputs of
Step 5 as hypotheses on the law `μ` of `z_3`. -/
theorem entry_C1 (μ : FinProb H) (z : H → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw2 : ∀ i, w i ≤ 2) (hW1 : ∑ i, w i = 114688) (hW2 : ∑ i, w i ^ 2 = 212992)
    (QF : FinProb DF) (XF : Fd → DF → ℝ)
    (hFmean : ∑ f, QF.E (XF f) ≤ 108 * 224 * (2209760664406 / 4294967197))
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ 2050.99998066)
    (hFV : ∑ f, QF.Var (XF f) ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809))
    (X Qr : H → ℝ) (hN : ∀ h, ∑ i, w i * (z h i : ℝ) ^ 2 = 1210582240 + X h + Qr h)
    (hQ0 : ∀ h, 0 ≤ Qr h) (hX0 : μ.E X = 0)
    (hX2 : μ.E (fun h => X h ^ 2) ≤ (7418961.029176903 + 25524876.707169098) ^ 2)
    (hQ : μ.E Qr ≤ 39879985.9776081)
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    ((μ.prod fun _ => pi fun _ : I => uniform (Fin 32)).prod fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + 43008)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  refine (entry_abstract μ z w hw0 hw2 QF XF hW1 hW2 hFmean hFM
    (M := 2050.99998066) (by norm_num) (V := 2838639495.5124) ?_ (by norm_num)
    X Qr hN hQ0 hX0 hX2 hQ
    (δF := 192871) (δt := 37656) (sX := 254883) (sQ := 567090) (binB := 43008) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_).trans ?_
  · have h : (23529 / 4 * 212992
        + 108 * 416 * (651091574514910429520658 / 18446743223306036809) : ℝ)
        ≤ 2838639495.5124 := by norm_num
    linarith
  · have h : (171 / 2 * 114688 + 108 * 224 * (2209760664406 / 4294967197) + 43008
        + 114688 / 4 + 1210582240 / 1024 + 192871 + 37656 + 254883 + 567090 : ℝ)
        = 3375362830429151595 / 137438950304 := by norm_num
    linarith
  · have hV0 : (0 : ℝ) ≤ 2 * ((1210582240 + 39879985.9776081) / 1024
        + Real.sqrt (114688 * (1210582240 + 39879985.9776081)) / 32 + 114688 / 4) := by
      positivity
    have hV1 : 2 * ((1210582240 + 39879985.9776081) / 1024
        + Real.sqrt (114688 * (1210582240 + 39879985.9776081)) / 32 + 114688 / 4)
        ≤ 2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32
          + 114688 / 4) := by
      have := r1_bound
      linarith
    have hB := frac_mono hV0 hV1 (show (0 : ℝ) < 37656 ^ 2 by norm_num)
    exact (add_le_add (add_le_add (add_le_add tail_F_le hB) le_rfl) le_rfl).trans parts_sum

end EntryC1

section Core

variable {Γ ι D Ec : Type*} [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype Ec]
  [DecidableEq Ec] {I Fd DF : Type} [Fintype I] [DecidableEq I] [Fintype Fd] [DecidableEq Fd]
  [Fintype DF]

/-- **completeness-v2.md Lemma 5.4 under the coupled law, at C1.**

The law is a product: `γ` (L3 masks, L2 masks, binary cells; any law `Λ`), the centered digits
`x` (independent, centered, variance `85/4`, fourth moment at most `3 (85/4)²`), the L3 response
offset `u^(3)` (uniform on `[−16, 15]^I`) and the field cells of `S_4` (independent units `XF`).
The hypotheses on `G`, `a` and `Qr` are the linear-algebra facts of Step 5 about the fold and the
mask law:
* `hz`: `‖z_3‖²_w = ξᵀ G ξ + 2 Σ_j ξ_j a_j + Q`;
* `hD`: Step 5a, `σ² tr G = D = 31 · 392 · σ² · 4,688` for every mask;
* `hG`: Step 5b after the average over the masks;
* `hdep`, `hn`: Step 5c, a coefficient `a_j` reads only the digits of the columns `Rd` allows,
  never its own, and at most 5 columns are mutually readable with a given one;
* `hop`: Step 5c, `‖K_e‖_op ≤ 4 · 31² · m_e ≤ 38,440`;
* `hQ`: Step 5d.
The conclusion is the sum of the four tail terms; with the coupling cost `42,240 · 99 / 2^32`
it is the table value `T_4in ≤ 0.089525291961`. -/
theorem lemma54_coupled (Λ : FinProb Γ) (Q : ι → FinProb D) (ξ : D → ℝ)
    (hm1 : ∀ i, (Q i).E ξ = 0) (hm2 : ∀ i, (Q i).E (fun d => ξ d ^ 2) = 85 / 4)
    (hm4 : ∀ i, (Q i).E (fun d => ξ d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2)
    (G : Γ → ι → ι → ℝ) (a : Γ → (ι → D) → ι → ℝ) (Qr : Γ → (ι → D) → ℝ)
    (z : Γ × (ι → D) → I → ℤ) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw2 : ∀ i, w i ≤ 2)
    (hW1 : ∑ i, w i = 114688) (hW2 : ∑ i, w i ^ 2 = 212992)
    (hz : ∀ p, ∑ i, w i * (z p i : ℝ) ^ 2
      = ∑ j, ∑ k, G p.1 j k * (ξ (p.2 j) * ξ (p.2 k)) + 2 * ∑ j, ξ (p.2 j) * a p.1 p.2 j
        + Qr p.1 p.2)
    (hD : ∀ γ, 85 / 4 * ∑ j, G γ j j = 1210582240) (hGs : ∀ γ j k, G γ j k = G γ k j)
    (hG : Λ.E (fun γ => ∑ j, ∑ k, G γ j k ^ 2) ≤ 60945032805.4761)
    (col : ι → Ec) (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hdep : ∀ γ j l, ¬ Rd (col j) (col l) → ∀ x d, a γ (Function.update x l d) j = a γ x j)
    (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5)
    (hop : ∀ γ x, ∑ j, a γ x j ^ 2 ≤ 38440 * Qr γ x) (hQ0 : ∀ γ x, 0 ≤ Qr γ x)
    (hQ : (Λ.prod fun _ => pi Q).E (fun p => Qr p.1 p.2) ≤ 39879985.9776081)
    (QF : FinProb DF) (XF : Fd → DF → ℝ)
    (hFmean : ∑ f, QF.E (XF f) ≤ 108 * 224 * (2209760664406 / 4294967197))
    (hFM : ∀ f d, XF f d - QF.E (XF f) ≤ 2050.99998066)
    (hFV : ∑ f, QF.Var (XF f) ≤ 108 * 416 * (651091574514910429520658 / 18446743223306036809))
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    (((Λ.prod fun _ => pi Q).prod fun _ => pi fun _ : I => uniform (Fin 32)).prod
        fun _ => pi fun _ : Fd => QF).Pr
        (fun ω => e4 < ∑ i, w i * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i, w i * topSq (z ω.1.1 i) (ω.1.2 i) + ∑ f, XF f (ω.2 f) + 43008)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  have hXm := normX_mean Λ Q ξ G a hm1 hm2 hD fun γ j x d => hdep γ j j (hirr _) x d
  have hXs := normX_sq Λ Q ξ G a hm1 hm2 hm4 (by norm_num) hD hGs hG col Rd hirr hdep hn Qr
    (by norm_num) hop hQ
  have hXs' : (Λ.prod fun _ => pi Q).E (fun p => normX ξ 1210582240 G a p ^ 2)
      ≤ (7418961.029176903 + 25524876.707169098) ^ 2 :=
    hXs.trans (pow_le_pow_left₀ (by positivity) (add_le_add r2_bound r3_bound) 2)
  exact entry_C1 (Λ.prod fun _ => pi Q) z w hw0 hw2 hW1 hW2 QF XF hFmean hFM hFV
    (normX ξ 1210582240 G a) (fun p => Qr p.1 p.2)
    (fun p => (hz p).trans (normX_decomp ξ G a Qr p)) (fun p => hQ0 _ _) hXm hXs' hQ he4

end Core

end L4

end AkitaOffset

/-! ## The definitions of `Model.lean` that `C1.Row4in` reads, restated -/

namespace AkitaOffset

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

namespace C1

open OffsetDigit

/-- `q = 2^32 − 99`. -/
def q : ℕ := 4294967197

theorem q_eq : q = 2 ^ 32 - 99 := by norm_num [q]

instance : NeZero q := ⟨by norm_num [q]⟩

abbrev Zq : Type := ZMod q

instance instNonemptyFinTwoPow (n : ℕ) : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩

/-! ### Digits (L4, L5, L6) -/

/-- Digit `i` of the balanced base-`b` decomposition of depth `δ`. The digits below the last are
balanced low digits; the last is the remaining carry, with no bound (the extended decomposition
of completeness.md Lemma 6.4). -/
def digit (b δ : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  if i + 1 < δ then lowDigit b ((top b)^[i] x) else (top b)^[δ - 1] x

/-- L6: the integer that represents a field element before decomposition, `x` if `x ≤ T` and
`x − q` otherwise, with `T = min(T_δ, ⌊q/2⌋)` and `T_δ = Σ_{i<δ} (b/2 − 1) b^i`. -/
def fieldRep (b δ : ℕ) (v : Zq) : ℤ :=
  if (v.val : ℤ) ≤ min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) then v.val
  else (v.val : ℤ) - q

/-! ### Packing (L2, L3) -/

/-- The coefficient of logical digit `4t + j` in committed coordinate `p`
(`pack_tensor_base_lift_i8_digits`, mirrored by `offset/range/gen_inputs.py` `pack`). -/
def packCoef (t j p : ℕ) : ℤ :=
  if t < 16 then
    if j = 0 then (if p = t then 1 else 0)
    else (if p = t + 16 * j then 1 else 0) - (if p = t + 128 - 16 * j then 1 else 0)
  else
    if j = 0 then (if p = t + 48 then 1 else 0)
    else (if p = t + 48 + 16 * j then 1 else 0) + (if p = t + 48 - 16 * j then 1 else 0)

/-- L2: committed cell = pack(logical cell). -/
def pack (l : Fin 128 → ℤ) (p : Fin 128) : ℤ :=
  ∑ t : Fin 32, ∑ j : Fin 4,
    packCoef t j p * l ⟨4 * t.val + j.val, by have h1 := t.isLt; have h2 := j.isLt; omega⟩

/-- Logical weights: `PᵀP = diag(w)`. -/
def wLog (j : ℕ) : ℤ := if j % 4 = 0 then 1 else 2

/-- Physical weights: `PPᵀ = diag(ω)`. -/
def wPhys (x : ℕ) : ℤ := if x < 16 ∨ (64 ≤ x ∧ x < 80) then 1 else 2

/-- L3: the overlap constant `A_j = Σ_k w_k ω_{k−j} = 392` for all 128 shifts. -/
theorem overlap_392 :
    ∀ j : Fin 128, ∑ k : Fin 128, wLog k.val * wPhys ((k.val + 128 - j.val) % 128) = 392 := by
  decide +kernel

/-! ### Ring arithmetic and masks (L1, L11, L15 to L17) -/

/-- The product in `ℤ[X]/(X^d + 1)`. The model tests the integer response; every honest
coordinate has magnitude below `q/2`. -/
def negMul {d : ℕ} (c s : Fin d → ℤ) (k : Fin d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if (i.val + j.val) % d = k.val then (if i.val + j.val < d then c i * s j else -(c i * s j))
    else 0

/-- The subring embedding `X ↦ X^stride` into dimension `d`. -/
def embed (m stride d : ℕ) (a : Fin m → ℤ) (i : Fin d) : ℤ :=
  if h : i.val % stride = 0 ∧ i.val / stride < m then a ⟨i.val / stride, h.2⟩ else 0

/-- The `m`-subsets of `Fin n` in the colexicographic order. -/
def colexSets (n m : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding

/-- The subset of colexicographic rank `r`; empty when `r` is out of range. -/
def colexSet (n m r : ℕ) : Finset (Fin n) :=
  if h : r < #(colexSets n m) then ofColex ((colexSets n m).orderEmbOfFin rfl ⟨r, h⟩)
  else ∅

/-- A signed set: the sign of the `t`-th smallest position is bit `t` of `signs`. -/
def signedMask {n : ℕ} (S : Finset (Fin n)) (signs : ℕ) (i : Fin n) : ℤ :=
  if i ∈ S then (if signs.testBit #(S.filter (· < i)) then -1 else 1) else 0

/-- L11: a candidate of the 31-of-128 family. Its low 31 bits are the signs and the other bits
are the colexicographic rank of the support. -/
def mask31 (cand : ℕ) : Fin 128 → ℤ :=
  signedMask (colexSet 128 31 (cand / 2 ^ 31)) (cand % 2 ^ 31)

/-- The rank of a candidate is the rank of a support. -/
def inRange31 (cand : ℕ) : Prop := cand / 2 ^ 31 < #(colexSets 128 31)

/-- The value of a candidate mask at odd 256th root of unity number `k`. -/
def evalOdd (c : Fin 128 → ℤ) (k : Fin 128) : ℂ :=
  ∑ j : Fin 128, (c j : ℂ) * Complex.exp (Real.pi * Complex.I * ((2 * k.val + 1) * j.val : ℕ) / 128)

/-- The inner level set `I = {ρ(c) < 13 − 351·2^-48}` of `admissionlaw/orbit.md`. -/
def Inner (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ < 13 - 351 / 2 ^ 48

/-- The outer level set `O = {ρ(c) ≤ 13}`. -/
def Outer (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ ≤ 13

/-- The operator-norm filter of L4, L5 and T: any acceptance set between the two level sets.
The code's integer filter is one such set (trust boundary, PLAN.md Section 1.3). -/
structure Filter where
  acc : (Fin 128 → ℤ) → Prop
  inner : ∀ c, Inner c → acc c
  outer : ∀ c, acc c → Outer c

/-- L11 at L4, L5 and T: the masks are the first `W` accepted candidates of the pool, in order;
`none` when the pool runs out (A2). -/
def poolMasks (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    Option (Fin W → Fin 128 → ℤ) :=
  if h : W ≤ ((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val)).length then
    some fun r => mask31
      (((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val))[r.val]'
        (lt_of_lt_of_le r.2 h)).val
  else none

/-- L15, L17: the supports of an L0 candidate, 31 positions of weight 1 and 10 of weight 2 among
the 64 of the challenge subring. The notes do not fix the map from the 87-bit rank to the
supports, and ρ_0 is claimed for every such map, so it is a parameter. -/
structure L0Unrank where
  ones : ℕ → Finset (Fin 64)
  twos : ℕ → Finset (Fin 64)
  card_ones : ∀ r, #(ones r) = 31
  card_twos : ∀ r, #(twos r) = 10
  disj : ∀ r, Disjoint (ones r) (twos r)

/-- An L0 candidate: the low 41 bits are the signs, the other 87 bits are the rank. -/
def mask0 (U : L0Unrank) (cand : ℕ) (i : Fin 64) : ℤ :=
  if i ∈ U.ones (cand / 2 ^ 41) then
    signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else if i ∈ U.twos (cand / 2 ^ 41) then
    2 * signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else 0

/-! ### Stage inputs (L7 to L10, L13) -/

/-- The root witness: 1,024 blocks of 2,560 ring elements of dimension 2,048, each coefficient a
base-2^7 digit `val − 64 ∈ [−64, 63]`. -/
abbrev S0 : Type := Fin 1024 → Fin 2560 → Fin 2048 → Fin 128

/-- `S_1`: 110 blocks of 256 ring elements of dimension 2,048, digits `val − 4 ∈ [−4, 3]`. -/
abbrev S1 : Type := Fin 110 → Fin 256 → Fin 2048 → Fin 8

/-- `S_2`, logical cells: 30 blocks of 1,024 cells of 128 digits `val − 8 ∈ [−8, 7]`. Every
value of this type is a legal `S_2`. -/
abbrev S2 : Type := Fin 30 → Fin 1024 → Fin 128 → Fin 16

/-- The values a stage input from `S_3` on holds: `nR` response ring elements (the tested value
`y = z + o`), `nF` field ring elements and `nB` field scalars with binary digits. -/
structure Wit (nR nF nB : ℕ) where
  y : Fin nR → Fin 128 → ℤ
  fld : Fin nF → Fin 128 → Zq
  bin : Fin nB → Zq

/-- The stage inputs. `St 7` is the kept terminal response. -/
def St : ℕ → Type
  | 0 => S0
  | 1 => S1
  | 2 => S2
  | 3 => Wit 1024 (30 + 300) (384 + 384)
  | 4 => Wit 512 (12 + 96) (384 + 384)
  | 5 => Wit 256 (8 + 56) (0 + 0)
  | 6 => Wit 128 (7 + 56) (0 + 0)
  | _ => Fin 128 → Fin 128 → ℤ

/-- Response base and depth, field (opening) base and depth of a stage input. -/
structure Lay where
  br : ℕ
  dr : ℕ
  bf : ℕ
  df : ℕ

/-- `S_3`: three base-16 digits of `y_2`, eight base-16 field digits. -/
def lay3 : Lay := ⟨16, 3, 16, 8⟩

/-- `S_4`: two base-32 digits of `y_3`, seven base-32 field digits. -/
def lay4 : Lay := ⟨32, 2, 32, 7⟩

/-- `S_5` and `S_T`: two base-64 response digits, six base-64 field digits. -/
def lay5 : Lay := ⟨64, 2, 64, 6⟩

/-- L4, L5, L7 to L10: logical cell `n` of a stage input. Response element `m` fills cells
`m·dr + d` with its digit `d`; then field element `f` fills `df` cells with its digits; then
`nBc` binary cells; then zero cells. `bl` says which bit of which scalar a binary cell
coefficient holds. -/
def cells (L : Lay) {nR nF nB nBc : ℕ} (bl : Fin nBc × Fin 128 → Fin nB × Fin 32)
    (S : Wit nR nF nB) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < nR * L.dr then
    digit L.br L.dr (S.y ⟨n / L.dr, Nat.div_lt_of_lt_mul (Nat.mul_comm nR L.dr ▸ h)⟩ j) (n % L.dr)
  else if h2 : n - nR * L.dr < nF * L.df then
    digit L.bf L.df (fieldRep L.bf L.df
      (S.fld ⟨(n - nR * L.dr) / L.df, Nat.div_lt_of_lt_mul (Nat.mul_comm nF L.df ▸ h2)⟩ j))
      ((n - nR * L.dr) % L.df)
  else if h3 : n - nR * L.dr - nF * L.df < nBc then
    digit 2 32 (fieldRep 2 32 (S.bin (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).1))
      (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).2.val
  else 0

/-- No binary cells (`S_5`, `S_T`). -/
def noBin : Fin 0 × Fin 128 → Fin (0 + 0) × Fin 32 := fun p => p.1.elim0

/-- L1: the fold `z[p] = Σ_r c_r · pack(S[r·P + p])` in `ℤ[X]/(X^128 + 1)`. -/
def foldZ {R P : ℕ} (masks : Fin R → Fin 128 → ℤ) (c : ℕ → Fin 128 → ℤ) (p : Fin P) :
    Fin 128 → ℤ :=
  fun k => ∑ r : Fin R, negMul (masks r) (pack (c (r.val * P + p.val))) k

/-- The physical energy `E(S) = Σ ‖pack(cell)‖²` of the first `n` cells. -/
def energy (n : ℕ) (c : ℕ → Fin 128 → ℤ) : ℝ :=
  ((∑ m ∈ range n, ∑ j : Fin 128, pack (c m) j ^ 2 : ℤ) : ℝ)

def normSq {P : ℕ} (z : Fin P → Fin 128 → ℤ) : ℤ := ∑ p, ∑ k, z p k ^ 2

/-- (A3): every coordinate of the tested value lies in the admitted interval. -/
def InRange {P d : ℕ} (lo hi : ℤ) (y : Fin P → Fin d → ℤ) : Prop :=
  ∀ p k, lo ≤ y p k ∧ y p k ≤ hi

/-- The `Z_q` offsets of one key: `n` ring elements and `nB` scalars with binary digits. -/
abbrev Offs (n nB : ℕ) : Type := (Fin n → Fin 128 → Zq) × (Fin nB → Zq)

/-- `Φ_h`: the `Z_q` offsets drawn between fold `h − 1` and the attempts of fold `h`, first
those of key `T_h` (`u_t`, `u_F1`, `u_F2`), then those of key `E_h` (`u_e`, `u_H1`, `u_H2`).
Lengths from `soundness/cost.log`. -/
def Ph : ℕ → Type
  | 1 => Fin 283136 → Zq
  | 2 => Offs 300 384 × Offs 30 384
  | 3 => Offs 96 384 × Offs 12 384
  | 4 => Offs 56 0 × Offs 8 0
  | 5 => Offs 56 0 × Offs 7 0
  | _ => Unit

instance fPh : ∀ h, Fintype (Ph h)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype (Fin 283136 → Zq))
  | 2 => inferInstanceAs (Fintype (Offs 300 384 × Offs 30 384))
  | 3 => inferInstanceAs (Fintype (Offs 96 384 × Offs 12 384))
  | 4 => inferInstanceAs (Fintype (Offs 56 0 × Offs 8 0))
  | 5 => inferInstanceAs (Fintype (Offs 56 0 × Offs 7 0))
  | _ + 6 => inferInstanceAs (Fintype Unit)

instance nPh : ∀ h, Nonempty (Ph h)
  | 0 => inferInstanceAs (Nonempty Unit)
  | 1 => inferInstanceAs (Nonempty (Fin 283136 → Zq))
  | 2 => inferInstanceAs (Nonempty (Offs 300 384 × Offs 30 384))
  | 3 => inferInstanceAs (Nonempty (Offs 96 384 × Offs 12 384))
  | 4 => inferInstanceAs (Nonempty (Offs 56 0 × Offs 8 0))
  | 5 => inferInstanceAs (Nonempty (Offs 56 0 × Offs 7 0))
  | _ + 6 => inferInstanceAs (Nonempty Unit)

/-- The other answers of one attempt (L11): the challenge message, as candidates of 128, 129
and 130 bits, and at L2 to L5 the response offset, one byte per coordinate reduced to the
window (E0: 256, 32, 64 and 64 values). -/
def At : ℕ → Type
  | 0 => Fin 1024 → Fin (2 ^ 128)
  | 1 => Fin 110 → Fin (2 ^ 129)
  | 2 => (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)
  | 3 => (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)
  | 4 => (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)
  | 5 => (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)
  | _ => Fin 151 → Fin (2 ^ 130)

instance fAt : ∀ h, Fintype (At h)
  | 0 => inferInstanceAs (Fintype (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Fintype (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Fintype ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Fintype ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Fintype ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Fintype ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Fintype (Fin 151 → Fin (2 ^ 130)))

instance nAt : ∀ h, Nonempty (At h)
  | 0 => inferInstanceAs (Nonempty (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Nonempty (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Nonempty ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Nonempty ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Nonempty ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Nonempty ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Nonempty (Fin 151 → Fin (2 ^ 130)))

/-- The next stage input from the tested value and the cells: the field elements are the
openings (key `E_h`) and then the images (key `T_h`); the binary scalars are those of `T_h` and
then those of `E_h`. The order of the openings and images is read from `l5scope/l5.md`
Section 2 for `S_5`. -/
def mkWit {nR nT nE nB : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT nB × Offs nE nB) :
    Wit nR (nE + nT) (nB + nB) where
  y := y
  fld f := if h : f.val < nE then c.2.1 ⟨f.val, h⟩ else c.1.1 ⟨f.val - nE, by omega⟩
  bin v := if h : v.val < nB then c.1.2 ⟨v.val, h⟩ else c.2.2 ⟨v.val - nB, by omega⟩

/-- The logical cells of `S_2`. -/
def cells2 (s : S2) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < 30 * 1024 then
    ((s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).val : ℤ) - 8
  else 0

/-- The tested value of L2: `y_2 = z_2 + o^(2)`, with `o^(2)` in `W_2 = [−136, 119]`. -/
def y2 (s : S2) (a : At 2) (p : Fin 1024) (k : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (a.1 r).val) (cells2 s) p k + ((a.2 p k).val - 136)

/-- (A3) at L2. -/
def ok2 (s : S2) (a : At 2) : Prop := InRange (-2184) 1911 (y2 s a)

/-- An L2 attempt on cells `c`. -/
def try2 (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) : Option (St 3) :=
  if ok2 s a then some (mkWit (y2 s a) c) else none

/-- The tested value of L3: `y_3 = z_3 + o^(3)`, with `o^(3)` in `W_3 = [−16, 15]`. -/
def y3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3) (a : At 3) (p : Fin 512)
    (k : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (a.1 r).val) (cells lay3 bl s) p k + ((a.2 p k).val - 16)

/-- (A3) at L3. -/
def ok3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3) (a : At 3) : Prop :=
  InRange (-528) 495 (y3 bl s a)

/-- The layouts of the binary cells: bijections between cell coefficients and scalar bits. -/
abbrev BinLay : Type := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32

/-- `E(S_4)`: the physical energy of the 8 × 256 cells of `S_4`. -/
def E4 (bl : BinLay) (s : St 4) : ℝ := energy 2048 (cells lay4 bl s)

/-- 𝔈_4 on the cells of `S_3` and `S_4` and the L2 and L3 attempts: both pass and
`E(S_4) > E*_4`. -/
def E4loc (bl3 bl4 : BinLay) (e4 : ℝ) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) : Prop :=
  ok2 s w.1.2 ∧ ok3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2 ∧
    e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1)

/-- Row T_4in: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`
and `S_4`, one L2 attempt and one L3 attempt. -/
def Row4in (e4 τ : ℝ) : Prop :=
  ∀ (bl3 bl4 : BinLay) (s : S2),
    uPr ((Ph 2 × At 2) × (Ph 3 × At 3)) (E4loc bl3 bl4 e4 s) ≤ τ

end C1

end AkitaOffset

/-! ## Step 1 of Lemma 5.4 on the model: the energy of `S_4` -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb

/-- The first committed coordinate that reads logical digit `4t + j`. -/
def packP1 (a : Fin 32 × Fin 4) : Fin 128 :=
  ⟨(if a.1.val < 16 then (if a.2.val = 0 then a.1.val else a.1.val + 16 * a.2.val)
    else (if a.2.val = 0 then a.1.val + 48 else a.1.val + 48 + 16 * a.2.val)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `4t + j`, for `j ≠ 0`. -/
def packP2 (a : Fin 32 × Fin 4) : Fin 128 :=
  ⟨(if a.1.val < 16 then a.1.val + 128 - 16 * a.2.val else a.1.val + 48 - 16 * a.2.val) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The sign at the second coordinate. -/
def packS2 (a : Fin 32 × Fin 4) : ℤ := if a.2.val = 0 then 0 else if a.1.val < 16 then -1 else 1

theorem packCoef_eq : ∀ (a : Fin 32 × Fin 4) (p : Fin 128),
    packCoef a.1.val a.2.val p.val
      = (if p = packP1 a then 1 else 0) + (if p = packP2 a then packS2 a else 0) := by
  decide +kernel

theorem pack_gram_pos : ∀ a b : Fin 32 × Fin 4,
    packCoef b.1.val b.2.val (packP1 a).val + packS2 a * packCoef b.1.val b.2.val (packP2 a).val
      = if a = b then wLog (4 * a.1.val + a.2.val) else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)` for the packing map (premise L, logical weights), over all 128² pairs. -/
theorem pack_gram (a b : Fin 32 × Fin 4) :
    ∑ p : Fin 128, packCoef a.1.val a.2.val p.val * packCoef b.1.val b.2.val p.val
      = if a = b then wLog (4 * a.1.val + a.2.val) else 0 := by
  rw [← pack_gram_pos a b]
  simp only [packCoef_eq a, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq' univ (packP1 a), sum_ite_eq' univ (packP2 a)]
  simp only [mem_univ, ↓reduceIte]

/-- The physical energy of a cell is its logical energy with the weights `w`. -/
theorem pack_sq (l : Fin 128 → ℤ) :
    ∑ p : Fin 128, pack l p ^ 2 = ∑ k : Fin 128, wLog k.val * l k ^ 2 := by
  have hidx : ∀ a : Fin 32 × Fin 4, 4 * a.1.val + a.2.val < 128 := fun a => by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    omega
  have hp : ∀ p : Fin 128, pack l p
      = ∑ a : Fin 32 × Fin 4, packCoef a.1.val a.2.val p.val * l ⟨4 * a.1.val + a.2.val, hidx a⟩ :=
    fun p => (Fintype.sum_prod_type fun a : Fin 32 × Fin 4 =>
      packCoef a.1.val a.2.val p.val * l ⟨4 * a.1.val + a.2.val, hidx a⟩).symm
  calc ∑ p : Fin 128, pack l p ^ 2
      = ∑ a : Fin 32 × Fin 4, ∑ b : Fin 32 × Fin 4,
          (∑ p : Fin 128, packCoef a.1.val a.2.val p.val * packCoef b.1.val b.2.val p.val)
            * (l ⟨4 * a.1.val + a.2.val, hidx a⟩ * l ⟨4 * b.1.val + b.2.val, hidx b⟩) := by
        simp only [hp, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun p _ => by ring
    _ = ∑ a : Fin 32 × Fin 4,
          wLog (4 * a.1.val + a.2.val) * l ⟨4 * a.1.val + a.2.val, hidx a⟩ ^ 2 := by
        refine sum_congr rfl fun a _ => ?_
        simp only [pack_gram, ite_mul, zero_mul]
        rw [sum_ite_eq univ a]
        simp only [mem_univ, ↓reduceIte]
        ring
    _ = ∑ k : Fin 128, wLog k.val * l k ^ 2 := by
        refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (by norm_num)))
          _ (fun k : Fin 128 => wLog k.val * l k ^ 2) fun a => ?_
        have h : (finProdFinEquiv.trans (finCongr (show 32 * 4 = 128 by norm_num))) a
            = ⟨4 * a.1.val + a.2.val, hidx a⟩ := by
          apply Fin.ext
          simp [finProdFinEquiv]
          omega
        rw [h]

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb L4

/-- The logical energy of a cell, `Σ_k w_k c_k²`. -/
def cellE (c : Fin 128 → ℤ) : ℤ := ∑ k : Fin 128, wLog k.val * c k ^ 2

theorem energy_eq (n : ℕ) (cl : ℕ → Fin 128 → ℤ) :
    energy n cl = ((∑ m ∈ range n, cellE (cl m) : ℤ) : ℝ) := by
  unfold energy cellE
  simp only [pack_sq]

theorem wLog_nonneg (j : ℕ) : 0 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem sum_wLog : ∑ k : Fin 128, wLog k.val = 224 := by decide +kernel

theorem sum_wLog_sq : ∑ k : Fin 128, wLog k.val ^ 2 = 416 := by decide +kernel

theorem cellE_le (c : Fin 128 → ℤ) (h : ∀ k, c k ^ 2 ≤ 1) : cellE c ≤ 224 := by
  rw [← sum_wLog]
  refine sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (h k) (wLog_nonneg k.val)
  linarith

/-! ### The binary cells: every digit of the 32-digit negative-binary form is `−1` or `0` -/

theorem lowDigit2_sq (y : ℤ) : lowDigit 2 y ^ 2 ≤ 1 := by
  have h : lowDigit 2 y = (y + 1) % 2 - 1 := rfl
  rcases Int.emod_two_eq_zero_or_one (y + 1) with h1 | h1 <;> rw [h, h1] <;> norm_num

theorem top2_bounds {N y : ℤ} (hlo : -(2 * N - 1) ≤ y) (hhi : y ≤ 0) :
    -(N - 1) ≤ top 2 y ∧ top 2 y ≤ 0 := by
  have h : top 2 y = (y + 1) / 2 := top_eq (by norm_num) y
  rw [h]
  constructor <;> omega

theorem top2_iter (k : ℕ) : ∀ {N y : ℤ}, -(2 ^ k * N - 1) ≤ y → y ≤ 0 →
    -(N - 1) ≤ (top 2)^[k] y ∧ (top 2)^[k] y ≤ 0 := by
  induction k with
  | zero =>
    intro N y h1 h2
    simp only [pow_zero, one_mul] at h1
    exact ⟨h1, h2⟩
  | succ k ih =>
    intro N y h1 h2
    rw [Function.iterate_succ_apply]
    have h := top2_bounds (N := 2 ^ k * N) (y := y) (by rw [pow_succ] at h1; linarith) h2
    exact ih h.1 h.2

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ 31 * 2 - 1) ≤ fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq2 : ((q / 2 : ℕ) : ℤ) = 2147483598 := rfl
  have hs : ∑ i ∈ range 32, (half 2 - 1) * ((2 : ℕ) : ℤ) ^ i = 0 := by
    have h0 : half 2 - 1 = 0 := rfl
    simp [h0]
  unfold fieldRep
  rw [hs, hq2]
  split_ifs with h
  · have := min_le_left (0 : ℤ) 2147483598
    constructor <;> omega
  · constructor <;> omega

theorem bin_digit_sq (v : Zq) (i : ℕ) : digit 2 32 (fieldRep 2 32 v) i ^ 2 ≤ 1 := by
  unfold digit
  split_ifs
  · exact lowDigit2_sq _
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 (N := 2) h.1 h.2
    show ((top 2)^[31] (fieldRep 2 32 v)) ^ 2 ≤ 1
    nlinarith [h2.1, h2.2]

/-! ### The cells of `S_4` (layout L8) -/

section Cells4

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))

theorem cells4_resp (p : Fin 512) (d : ℕ) (hd : d < 2) (k : Fin 128) :
    cells lay4 bl S (p.val * 2 + d) k = digit 32 2 (S.y p k) d := by
  have hp := p.isLt
  have h0 : p.val * 2 + d < 512 * 2 := by omega
  have h1 : (p.val * 2 + d) / 2 = p.val := by omega
  have h2 : (p.val * 2 + d) % 2 = d := by omega
  simp only [cells, lay4, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_field (f : Fin (12 + 96)) (d : ℕ) (hd : d < 7) (k : Fin 128) :
    cells lay4 bl S (512 * 2 + (f.val * 7 + d)) k
      = digit 32 7 (fieldRep 32 7 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 512 * 2 + (f.val * 7 + d) < 512 * 2 := by omega
  have h0' : 512 * 2 + (f.val * 7 + d) - 512 * 2 < (12 + 96) * 7 := by omega
  have h1 : (512 * 2 + (f.val * 7 + d) - 512 * 2) / 7 = f.val := by omega
  have h2 : (512 * 2 + (f.val * 7 + d) - 512 * 2) % 7 = d := by omega
  simp only [cells, lay4, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_bin_sq (n : ℕ) (hn : 1780 ≤ n) (k : Fin 128) : cells lay4 bl S n k ^ 2 ≤ 1 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact bin_digit_sq _ _
  · norm_num

theorem cells4_zero (n : ℕ) (hn : 1972 ≤ n) (k : Fin 128) : cells lay4 bl S n k = 0 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact absurd c (by simp only [lay4]; omega)
  · rfl

theorem sum_range_mul' (f : ℕ → ℤ) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n * k), f m = ∑ p ∈ range n, ∑ d ∈ range k, f (p * k + d)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_range_mul' f k n]

/-- Step 1: `E(S_4) = U + H + Φ_4 + Bin_4` with `Bin_4 ≤ 192 · 224 = 43,008`, in integers. -/
theorem energy4_le :
    ∑ m ∈ range 2048, cellE (cells lay4 bl S m)
      ≤ ∑ p : Fin 512, (cellE (fun k => lowDigit 32 (S.y p k)) + cellE (fun k => top 32 (S.y p k)))
        + ∑ f : Fin (12 + 96), ∑ d ∈ range 7,
            cellE (fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d)
        + 43008 := by
  rw [show (2048 : ℕ) = 512 * 2 + 108 * 7 + 192 + 76 from rfl, sum_range_add, sum_range_add,
    sum_range_add]
  have e1 : ∑ m ∈ range (512 * 2), cellE (cells lay4 bl S m)
      = ∑ p : Fin 512,
          (cellE (fun k => lowDigit 32 (S.y p k)) + cellE (fun k => top 32 (S.y p k))) := by
    rw [sum_range_mul',
      Finset.sum_range (fun p => ∑ d ∈ range 2, cellE (cells lay4 bl S (p * 2 + d)))]
    refine sum_congr rfl fun p _ => ?_
    have h0 : cells lay4 bl S (p.val * 2 + 0) = fun k => lowDigit 32 (S.y p k) :=
      funext fun k => by
        rw [cells4_resp bl S p 0 (by norm_num) k]
        simp [digit]
    have h1 : cells lay4 bl S (p.val * 2 + 1) = fun k => top 32 (S.y p k) :=
      funext fun k => by
        rw [cells4_resp bl S p 1 (by norm_num) k]
        simp [digit]
    rw [sum_range_succ, sum_range_one, h0, h1]
  have e2 : ∑ x ∈ range (108 * 7), cellE (cells lay4 bl S (512 * 2 + x))
      = ∑ f : Fin (12 + 96), ∑ d ∈ range 7,
          cellE (fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d) := by
    rw [sum_range_mul' (fun x => cellE (cells lay4 bl S (512 * 2 + x))) 7 108,
      Finset.sum_range (fun p => ∑ d ∈ range 7, cellE (cells lay4 bl S (512 * 2 + (p * 7 + d))))]
    refine sum_congr rfl fun f _ => sum_congr rfl fun d hd => ?_
    rw [show cells lay4 bl S (512 * 2 + (f.val * 7 + d))
      = fun k => digit 32 7 (fieldRep 32 7 (S.fld f k)) d from
      funext fun k => cells4_field bl S f d (mem_range.1 hd) k]
  have e3 : ∑ x ∈ range 192, cellE (cells lay4 bl S (512 * 2 + 108 * 7 + x)) ≤ 43008 := by
    refine (sum_le_sum fun x _ => cellE_le _ fun k =>
      cells4_bin_sq bl S _ (by omega) k).trans ?_
    simp
  have e4 : ∑ x ∈ range 76, cellE (cells lay4 bl S (512 * 2 + 108 * 7 + 192 + x)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    unfold cellE
    refine sum_eq_zero fun k _ => ?_
    rw [cells4_zero bl S _ (by omega) k]
    ring
  rw [e1, e2, e4]
  linarith

end Cells4

end C1

end AkitaOffset

/-! ## Steps 0, 1, 2, 3 and 6 of Lemma 5.4 on the model: `C1.Row4in` from the law of `‖z_3‖²_w` -/

namespace Chain

namespace FinProb

theorem uniform_Pr_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) (B : β → Prop) : (uniform α).Pr (fun a => B (e a)) = (uniform β).Pr B := by
  unfold Pr
  rw [uniform_E, uniform_E, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun b => if B b then (1 : ℝ) else 0)

theorem Pr_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (μ : FinProb α)
    (U : FinProb β) (Φ : FinProb γ) (A : α → β → γ → Prop) :
    ((μ.prod fun _ => U).prod fun _ => Φ).Pr (fun t => A t.1.1 t.1.2 t.2)
      = μ.E (fun a => U.E fun b => Φ.Pr fun c => A a b c) := by
  rw [Pr_prod, E_prod]

end FinProb

end Chain

namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb L4

/-- The logical weight of coefficient `k` as a real number. -/
def wL (k : Fin 128) : ℝ := ((wLog k.val : ℤ) : ℝ)

/-- The energy of the seven base-32 digits of a field element (layout L6, L8). -/
def f32 (v : Zq) : ℝ := ∑ d ∈ range 7, ((digit 32 7 (fieldRep 32 7 v) d : ℤ) : ℝ) ^ 2

theorem wL_nonneg (k : Fin 128) : 0 ≤ wL k := by
  unfold wL
  exact_mod_cast wLog_nonneg k.val

theorem wL_le_two (k : Fin 128) : wL k ≤ 2 := by
  unfold wL wLog
  split_ifs <;> norm_num

theorem sum_wL : ∑ k : Fin 128, wL k = 224 := by
  unfold wL
  exact_mod_cast sum_wLog

theorem sum_wL_sq : ∑ k : Fin 128, wL k ^ 2 = 416 := by
  unfold wL
  exact_mod_cast sum_wLog_sq

theorem sum_wL_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wL i.2 = n * 224 := by
  rw [Fintype.sum_prod_type]
  simp [sum_wL]

theorem sum_wL_sq_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wL i.2 ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  simp [sum_wL_sq]

theorem cellE_cast (c : Fin 128 → ℤ) :
    ((cellE c : ℤ) : ℝ) = ∑ k : Fin 128, wL k * ((c k : ℤ) : ℝ) ^ 2 := by
  unfold cellE wL
  push_cast
  rfl

/-- **Step 1 on the model**: `E(S_4) ≤ U + H + Φ_4 + 43,008` for `y_3 = z + (o − 16)`. -/
theorem E4_le (bl : BinLay) (z : Fin 512 → Fin 128 → ℤ) (o : Fin 512 → Fin 128 → Fin 32)
    (c : Offs 96 384 × Offs 12 384) :
    E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
      ≤ ∑ i : Fin 512 × Fin 128, wL i.2 * lowSq (z i.1 i.2) (o i.1 i.2)
        + ∑ i : Fin 512 × Fin 128, wL i.2 * topSq (z i.1 i.2) (o i.1 i.2)
        + (∑ x : Fin 12 × Fin 128, wL x.2 * f32 (c.2.1 x.1 x.2)
          + ∑ x : Fin 96 × Fin 128, wL x.2 * f32 (c.1.1 x.1 x.2))
        + 43008 := by
  unfold E4
  rw [energy_eq]
  have h := energy4_le bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
  have hA : ((∑ p : Fin 512,
        (cellE (fun k => lowDigit 32
            ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).y p k))
          + cellE (fun k => top 32
            ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).y p k))) : ℤ) : ℝ)
      = ∑ i : Fin 512 × Fin 128, wL i.2 * lowSq (z i.1 i.2) (o i.1 i.2)
        + ∑ i : Fin 512 × Fin 128, wL i.2 * topSq (z i.1 i.2) (o i.1 i.2) := by
    rw [Int.cast_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Int.cast_add, cellE_cast, cellE_cast]
    rfl
  have hB : ((∑ f : Fin (12 + 96), ∑ d ∈ range 7,
        cellE (fun k => digit 32 7 (fieldRep 32 7
          ((mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld f k)) d) : ℤ) : ℝ)
      = ∑ x : Fin 12 × Fin 128, wL x.2 * f32 (c.2.1 x.1 x.2)
        + ∑ x : Fin 96 × Fin 128, wL x.2 * f32 (c.1.1 x.1 x.2) := by
    rw [Fin.sum_univ_add, Int.cast_add, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Int.cast_sum, Int.cast_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun f _ => ?_
      have hf : (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld (Fin.castAdd 96 f)
          = c.2.1 f := by
        simp [mkWit]
      rw [Int.cast_sum]
      simp only [cellE_cast, hf, f32, mul_sum]
      exact sum_comm
    · refine sum_congr rfl fun f _ => ?_
      have hf : (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c).fld (Fin.natAdd 12 f)
          = c.1.1 f := by
        simp [mkWit]
      rw [Int.cast_sum]
      simp only [cellE_cast, hf, f32, mul_sum]
      exact sum_comm
  have h' := (Int.cast_le (R := ℝ)).2 h
  rw [Int.cast_add, Int.cast_add, hA, hB] at h'
  exact h'.trans (le_of_eq (by norm_num))

/-- The history that fixes `z_3`: the field cells of `S_3`, the L2 attempt and the L3 challenge. -/
abbrev H3 : Type := (Ph 2 × At 2) × (Fin 12 → Fin (2 ^ 129))

/-- The coordinates of `z_3`. -/
abbrev I3 : Type := Fin 512 × Fin 128

/-- The field coefficients of `S_4`: 12 openings and 96 images. -/
abbrev Fd4 : Type := (Fin 12 × Fin 128) ⊕ (Fin 96 × Fin 128)

/-- The scalars of the binary cells of `S_4`. -/
abbrev Jk4 : Type := (Fin 384 → Zq) × (Fin 384 → Zq)

/-- The L3 fold `z_3` as a function of the history. -/
def z3 (bl3 : BinLay) (s : S2) (h : H3) (i : I3) : ℤ :=
  foldZ (fun r => mask31 (h.2 r).val) (cells lay3 bl3 (mkWit (y2 s h.1.2) h.1.1)) i.1 i.2

/-- The outputs of Steps 4 and 5 of Lemma 5.4 for a fold `z` under the uniform law of its
history: a coupled law `μ'` and fold `z'` at total variation `42,240·99/2^32` from the real one
(Step 4), under which `‖z'‖²_w = 1,210,582,240 + X + Qr` with `E X = 0`,
`‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Qr ≥ 0` and `E Qr ≤ 39,879,985.98` (Step 5). -/
def NormLaw {H : Type} [Fintype H] [Nonempty H] (z : H → I3 → ℤ) : Prop :=
  ∃ (H' : Type) (_ : Fintype H') (μ' : FinProb H') (z' : H' → I3 → ℤ) (X Qr : H' → ℝ),
    (∀ f : (I3 → ℤ) → ℝ, (∀ ζ, 0 ≤ f ζ) → (∀ ζ, f ζ ≤ 1) →
      (uniform H).E (fun h => f (z h)) ≤ μ'.E (fun h => f (z' h)) + 42240 * 99 / 2 ^ 32) ∧
    (∀ h, ∑ i : I3, wL i.2 * (z' h i : ℝ) ^ 2 = 1210582240 + X h + Qr h) ∧
    (∀ h, 0 ≤ Qr h) ∧ μ'.E X = 0 ∧
    μ'.E (fun h => X h ^ 2) ≤ (7418961.029176903 + 25524876.707169098) ^ 2 ∧
    μ'.E Qr ≤ 39879985.9776081

/-- The sample space of row T_4in, reordered: history, `o^(3)`, field coefficients of `S_4`,
binary scalars of `S_4`. -/
def reorg : ((Ph 2 × At 2) × (Ph 3 × At 3))
    ≃ ((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4 where
  toFun w := ((((w.1, w.2.2.1), fun i => w.2.2.2 i.1 i.2),
    Sum.elim (fun x => w.2.1.2.1 x.1 x.2) (fun x => w.2.1.1.1 x.1 x.2)), (w.2.1.1.2, w.2.1.2.2))
  invFun t := (t.1.1.1.1, (((fun f k => t.1.2 (Sum.inr (f, k)), t.2.1),
    (fun f k => t.1.2 (Sum.inl (f, k)), t.2.2)), (t.1.1.1.2, fun p k => t.1.1.2 (p, k))))
  left_inv _ := rfl
  right_inv t := Prod.ext (Prod.ext rfl (funext fun x => by cases x <;> rfl)) rfl

/-- The weight of a field coefficient of `S_4`. -/
def wF : Fd4 → ℝ := Sum.elim (fun x => wL x.2) (fun x => wL x.2)

/-- `U`: the weighted energy of the low digits of `y_3 = ζ + (o − 16)`. Irreducible, as are
`topE` and `fldE`, so that elaboration never unfolds a sum over 65,536 coordinates. -/
@[irreducible] def lowE (ζ : I3 → ℤ) (o : I3 → Fin 32) : ℝ :=
  ∑ i : I3, wL i.2 * lowSq (ζ i) (o i)

/-- `H`: the weighted energy of the top digits of `y_3`. -/
@[irreducible] def topE (ζ : I3 → ℤ) (o : I3 → Fin 32) : ℝ :=
  ∑ i : I3, wL i.2 * topSq (ζ i) (o i)

/-- `Φ_4`: the weighted energy of the field digits of `S_4`. -/
@[irreducible] def fldE (φ : Fd4 → Zq) : ℝ := ∑ f, wF f * f32 (φ f)

theorem lowE_eq (ζ : I3 → ℤ) (o : I3 → Fin 32) :
    lowE ζ o = ∑ i : I3, wL i.2 * lowSq (ζ i) (o i) := by
  unfold lowE
  rfl

theorem topE_eq (ζ : I3 → ℤ) (o : I3 → Fin 32) :
    topE ζ o = ∑ i : I3, wL i.2 * topSq (ζ i) (o i) := by
  unfold topE
  rfl

theorem fldE_eq (φ : Fd4 → Zq) : fldE φ = ∑ f, wF f * f32 (φ f) := by
  unfold fldE
  rfl

/-- The upper bound of Step 1 exceeds the threshold. -/
def G4 (e4 : ℝ) (ζ : I3 → ℤ) (o : I3 → Fin 32) (φ : Fd4 → Zq) : Prop :=
  e4 < lowE ζ o + topE ζ o + fldE φ + 43008

theorem E4_G4 (bl : BinLay) (z : Fin 512 → Fin 128 → ℤ) (o : Fin 512 → Fin 128 → Fin 32)
    (c : Offs 96 384 × Offs 12 384) {e4 : ℝ}
    (h : e4 < E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)) :
    G4 e4 (fun i => z i.1 i.2) (fun i => o i.1 i.2)
      (Sum.elim (fun x => c.2.1 x.1 x.2) (fun x => c.1.1 x.1 x.2)) := by
  have h1 : E4 bl (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 16)) c)
      ≤ lowE (fun i => z i.1 i.2) (fun i => o i.1 i.2)
        + topE (fun i => z i.1 i.2) (fun i => o i.1 i.2)
        + fldE (Sum.elim (fun x => c.2.1 x.1 x.2) (fun x => c.1.1 x.1 x.2)) + 43008 := by
    rw [lowE_eq, topE_eq, fldE_eq, Fintype.sum_sum_type]
    exact E4_le bl z o c
  exact lt_of_lt_of_le h h1

/-- `G4` is the event of `entry_C1`. -/
theorem G4_event {H : Type*} (e4 : ℝ) (z : H → I3 → ℤ) :
    (fun ω : (H × (I3 → Fin 32)) × (Fd4 → Zq) => G4 e4 (z ω.1.1) ω.1.2 ω.2)
      = fun ω => e4 < ∑ i : I3, wL i.2 * lowSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ i : I3, wL i.2 * topSq (z ω.1.1 i) (ω.1.2 i)
          + ∑ f, wF f * f32 (ω.2 f) + 43008 := by
  funext ω
  unfold G4
  rw [lowE_eq, topE_eq, fldE_eq]

/-- The probability of `G4` over `o^(3)` and the field coefficients, given the fold. -/
def g4 (e4 : ℝ) (ζ : I3 → ℤ) : ℝ :=
  (pi fun _ : I3 => uniform (Fin 32)).E fun o => (pi fun _ : Fd4 => uniform Zq).Pr fun φ =>
    G4 e4 ζ o φ

theorem y3_eq (bl3 : BinLay) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) :
    y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2
      = fun p k => z3 bl3 s (w.1, w.2.2.1) (p, k) + (((w.2.2.2 p k).val : ℤ) - 16) := by
  funext p k
  unfold y3 z3
  rfl

/-- **Row T_4in from Steps 4 and 5.** Given the slice-11 law of the seven base-32 digits of a
uniform field element and the outputs of Steps 4 and 5 for `z_3` (`NormLaw`), the row holds with
`E*_4 ≥ 3375362830429151595/137438950304` and the table value `0.089525291961`. -/
theorem row4in_of_normLaw
    (hmean : (uniform Zq).E f32 = 2209760664406 / 4294967197)
    (hvar : (uniform Zq).Var f32 ≤ 651091574514910429520658 / 18446743223306036809)
    (hmax : ∀ v, f32 v ≤ 1540)
    (hz : ∀ (bl3 : BinLay) (s : S2), NormLaw (z3 bl3 s))
    {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    Row4in e4 0.089525291961 := by
  intro bl3 bl4 s
  obtain ⟨H', _, μ', z', X, Qr, htv, hN, hQ0, hX0, hX2, hQ⟩ := hz bl3 s
  have hstep : ∀ w, E4loc bl3 bl4 e4 s w →
      G4 e4 (z3 bl3 s (reorg w).1.1.1) (reorg w).1.1.2 (reorg w).1.2 := by
    intro w hw
    have h3 : e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1) := hw.2.2
    rw [y3_eq] at h3
    exact E4_G4 bl4 (fun p k => z3 bl3 s (w.1, w.2.2.1) (p, k)) w.2.2.2 w.2.1 h3
  have hwF0 : ∀ f, 0 ≤ wF f := by
    rintro (x | x) <;> exact wL_nonneg _
  have hwF2 : ∀ f, wF f ≤ 2 := by
    rintro (x | x) <;> exact wL_le_two _
  have hWF1 : ∑ f, wF f = 108 * 224 := by
    rw [Fintype.sum_sum_type]
    unfold wF
    show ∑ x : Fin 12 × Fin 128, wL x.2 + ∑ x : Fin 96 × Fin 128, wL x.2 = _
    rw [sum_wL_prod, sum_wL_prod]
    norm_num
  have hWF2 : ∑ f, wF f ^ 2 = 108 * 416 := by
    rw [Fintype.sum_sum_type]
    unfold wF
    show ∑ x : Fin 12 × Fin 128, wL x.2 ^ 2 + ∑ x : Fin 96 × Fin 128, wL x.2 ^ 2 = _
    rw [sum_wL_sq_prod, sum_wL_sq_prod]
    norm_num
  obtain ⟨hF1, hF2, hF3⟩ := field_units (uniform Zq) f32 wF hwF0 hwF2 hWF1 hWF2 hmean hvar hmax
  have hW1 : ∑ i : I3, wL i.2 = 114688 := by
    rw [sum_wL_prod]
    norm_num
  have hW2 : ∑ i : I3, wL i.2 ^ 2 = 212992 := by
    rw [sum_wL_sq_prod]
    norm_num
  have hcore := entry_C1 μ' z' (fun i : I3 => wL i.2) (fun i => wL_nonneg i.2)
    (fun i => wL_le_two i.2) hW1 hW2 (uniform Zq) (fun f v => wF f * f32 v) hF1 hF2 hF3 X Qr hN
    hQ0 hX0 hX2 hQ he4
  have hg0 : ∀ ζ, 0 ≤ g4 e4 ζ := fun ζ => E_nonneg _ fun _ => Pr_nonneg _ _
  have hg1 : ∀ ζ, g4 e4 ζ ≤ 1 := fun ζ => E_le_of_le _ fun _ => Pr_le_one _ _
  have hT : uniform (((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4)
      = (((uniform H3).prod fun _ => pi fun _ : I3 => uniform (Fin 32)).prod
          fun _ => pi fun _ : Fd4 => uniform Zq).prod fun _ => uniform Jk4 := by
    rw [pi_eq_piD, pi_eq_piD, piD_uniform, piD_uniform, prod_uniform, prod_uniform,
      prod_uniform]
  have hreal : (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr (E4loc bl3 bl4 e4 s)
      ≤ (uniform H3).E fun h => g4 e4 (z3 bl3 s h) := by
    have hm : (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr (E4loc bl3 bl4 e4 s)
        ≤ (uniform ((Ph 2 × At 2) × (Ph 3 × At 3))).Pr
          (fun w => G4 e4 (z3 bl3 s (reorg w).1.1.1) (reorg w).1.1.2 (reorg w).1.2) :=
      Pr_mono _ hstep
    refine hm.trans (le_of_eq ?_)
    rw [uniform_Pr_equiv reorg
      (fun t : ((H3 × (I3 → Fin 32)) × (Fd4 → Zq)) × Jk4 => G4 e4 (z3 bl3 s t.1.1.1) t.1.1.2 t.1.2),
      hT]
    rw [Pr_prod_fst _ _
      (fun u : (H3 × (I3 → Fin 32)) × (Fd4 → Zq) => G4 e4 (z3 bl3 s u.1.1) u.1.2 u.2)]
    exact Pr_three (uniform H3) _ _ (fun a o φ => G4 e4 (z3 bl3 s a) o φ)
  have hcoup : μ'.E (fun h => g4 e4 (z' h)) ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
    refine (Pr_three μ' _ _ (fun a o φ => G4 e4 (z' a) o φ)).symm.le.trans ?_
    rw [G4_event e4 z']
    exact hcore
  have h2 := htv (g4 e4) hg0 hg1
  unfold uPr
  rw [← uniform_Pr]
  linarith

end C1

end AkitaOffset

end

open scoped Classical

noncomputable section

namespace FieldDigits

open OffsetDigit AkitaOffset AkitaOffset.C1 Chain

/-! ### Prefix sums of products of digit weights -/

section DP

variable {R : Type*} [CommSemiring R]

/-- `∑ k < n, f k`, by structural recursion. -/
def psum (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => psum f n + f n

theorem psum_eq (f : ℕ → R) (n : ℕ) : psum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [psum]
  | succ n ih => rw [psum, ih, sum_range_succ]

/-- The weight of `n` under level weights `w`: the product over the `L` lowest base-`b` digits. -/
def wt (b : ℕ) (w : ℕ → ℕ → R) (L n : ℕ) : R := ∏ i ∈ range L, w i (n / b ^ i % b)

/-- The total weight of a full block of `b ^ L` consecutive integers. -/
def full (b : ℕ) (w : ℕ → ℕ → R) : ℕ → R
  | 0 => 1
  | L + 1 => psum (w L) b * full b w L

/-- The total weight of `[0, N)` for `N ≤ b ^ L`, by recursion on the leading digit of `N`. -/
def pre (b : ℕ) (w : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, N => N
  | L + 1, N =>
    psum (w L) (N / b ^ L) * full b w L + w L (N / b ^ L) * pre b w L (N % b ^ L)

theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (G : ℕ → M) (B t r : ℕ) :
    ∑ n ∈ range (B * t + r), G n
      = ∑ τ ∈ range t, ∑ m ∈ range B, G (B * τ + m) + ∑ m ∈ range r, G (B * t + m) := by
  rw [sum_range_add]
  congr 1
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

variable {b : ℕ} (w : ℕ → ℕ → R)

theorem wt_block (hb : 0 < b) (L τ m : ℕ) (hτ : τ < b) (hm : m < b ^ L) :
    wt b w (L + 1) (b ^ L * τ + m) = wt b w L m * w L τ := by
  unfold wt
  rw [prod_range_succ]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    obtain ⟨c, hc⟩ : ∃ c, b ^ L = b ^ i * (b * c) :=
      ⟨b ^ (L - i - 1), by rw [← pow_succ', ← pow_add]; congr 1; omega⟩
    rw [hc, mul_assoc, Nat.mul_add_div (pow_pos hb i), mul_assoc, Nat.mul_add_mod]
  · rw [Nat.mul_add_div (pow_pos hb L), Nat.div_eq_of_lt hm, add_zero, Nat.mod_eq_of_lt hτ]

theorem full_eq (hb : 0 < b) : ∀ L, ∑ n ∈ range (b ^ L), wt b w L n = full b w L
  | 0 => by simp [wt, full]
  | L + 1 => by
    have h := sum_range_blocks (wt b w (L + 1)) (b ^ L) b 0
    simp only [add_zero, range_zero, sum_empty] at h
    rw [pow_succ, h, sum_congr rfl fun τ hτ => sum_congr rfl fun m hm =>
      wt_block w hb L τ m (mem_range.1 hτ) (mem_range.1 hm)]
    simp only [← sum_mul, ← mul_sum]
    rw [full_eq hb L, full, psum_eq, mul_comm]

theorem pre_zero : ∀ L, pre b w L 0 = 0
  | 0 => by simp [pre]
  | L + 1 => by simp [pre, psum, pre_zero L]

theorem pre_step (hb : 0 < b) (L t r : ℕ) (ht : t ≤ b) (hr : r < b ^ L) (htr : r = 0 ∨ t < b)
    (ih : ∑ n ∈ range r, wt b w L n = pre b w L r) :
    ∑ n ∈ range (b ^ L * t + r), wt b w (L + 1) n
      = psum (w L) t * full b w L + w L t * pre b w L r := by
  rw [sum_range_blocks]
  congr 1
  · rw [sum_congr rfl fun τ hτ => sum_congr rfl fun m hm =>
      wt_block w hb L τ m (lt_of_lt_of_le (mem_range.1 hτ) ht) (mem_range.1 hm)]
    simp only [← sum_mul, ← mul_sum]
    rw [full_eq w hb L, psum_eq, mul_comm]
  · rcases htr with h | h
    · subst h
      simp [pre_zero]
    · rw [sum_congr rfl fun m hm => wt_block w hb L t m h (lt_trans (mem_range.1 hm) hr),
        ← sum_mul, ih, mul_comm]

/-- **The prefix recursion is the prefix sum.** -/
theorem pre_eq (hb : 0 < b) : ∀ L N, N ≤ b ^ L → ∑ n ∈ range N, wt b w L n = pre b w L N
  | 0, N, _ => by simp [wt, pre]
  | L + 1, N, hN => by
    have hB := pow_pos hb L
    rw [pow_succ] at hN
    have htr : N % b ^ L = 0 ∨ N / b ^ L < b := by
      rcases Nat.lt_or_ge (N / b ^ L) b with h | h
      · exact Or.inr h
      · have h1 := Nat.div_add_mod N (b ^ L)
        have h2 : b ^ L * b ≤ b ^ L * (N / b ^ L) := Nat.mul_le_mul_left _ h
        exact Or.inl (Nat.eq_zero_of_le_zero (by linarith))
    have h := pre_step w hb L (N / b ^ L) (N % b ^ L) (Nat.div_le_of_le_mul hN)
      (Nat.mod_lt _ hB) htr (pre_eq hb L _ (Nat.mod_lt _ hB).le)
    rw [Nat.div_add_mod] at h
    rw [pre]
    exact h

end DP

/-- The total weight of an interval `[A, E)` below `b ^ L`. -/
theorem sum_Ico_wt {R : Type*} [CommRing R] {b : ℕ} (hb : 0 < b) (w : ℕ → ℕ → R) (L A E : ℕ)
    (hAE : A ≤ E) (hE : E ≤ b ^ L) :
    ∑ n ∈ Ico A E, wt b w L n = pre b w L E - pre b w L A := by
  rw [sum_Ico_eq_sub _ hAE, pre_eq w hb L E hE, pre_eq w hb L A (hAE.trans hE)]

/-- An integer below `b ^ δ` is determined by its `δ` lowest digits. -/
theorem eq_of_digits_eq {b : ℕ} (hb : 0 < b) :
    ∀ δ n m, n < b ^ δ → m < b ^ δ → (∀ i < δ, n / b ^ i % b = m / b ^ i % b) → n = m
  | 0, n, m, hn, hm, _ => by
    simp only [pow_zero, Nat.lt_one_iff] at hn hm
    rw [hn, hm]
  | δ + 1, n, m, hn, hm, h => by
    have h0 := h 0 (Nat.succ_pos δ)
    simp only [pow_zero, Nat.div_one] at h0
    have hd : n / b = m / b := by
      refine eq_of_digits_eq hb δ _ _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn))
        (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hm)) fun i hi => ?_
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod n b, ← Nat.div_add_mod m b, hd, h0]

/-! ### Balanced digits are shifted base-`b` digits -/

theorem top_eq {b : ℕ} (hb : 0 < b) (x : ℤ) : top b x = (x + half b) / b := by
  unfold top lowDigit
  have h : x - ((x + half b) % b - half b) = (b : ℤ) * ((x + half b) / b) := by
    rw [Int.emod_def]
    ring
  rw [h, Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')]

theorem iter_top {b : ℕ} (hb : 0 < b) (x : ℤ) :
    ∀ i, (top b)^[i] x = (x + half b * ∑ k ∈ range i, (b : ℤ) ^ k) / (b : ℤ) ^ i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', iter_top hb x i, top_eq hb, sum_range_succ, pow_succ,
      ← Int.ediv_ediv_of_nonneg (pow_nonneg (Int.natCast_nonneg b) i)]
    congr 1
    rw [mul_add, ← add_assoc,
      Int.add_mul_ediv_right _ _ (pow_ne_zero i (by exact_mod_cast hb.ne'))]

theorem geom_split (b : ℤ) (i m : ℕ) :
    ∑ k ∈ range (i + 1 + m), b ^ k
      = ∑ k ∈ range i, b ^ k + b ^ i + b ^ i * (b * ∑ k ∈ range m, b ^ k) := by
  rw [sum_range_add, sum_range_succ, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [pow_add, pow_succ]; ring

/-- **Digits.** If `n = x + h (1 + b + ⋯ + b^(δ−1))` lies in `[0, b^δ)`, digit `i` of the balanced
decomposition of `x` is the `i`-th base-`b` digit of `n` minus `h`, the top digit included. -/
theorem digit_nat {b δ : ℕ} (hb : 0 < b) (x : ℤ) (n : ℕ)
    (hn : (n : ℤ) = x + half b * ∑ k ∈ range δ, (b : ℤ) ^ k) (hlt : n < b ^ δ) (i : ℕ)
    (hi : i < δ) : digit b δ x i = ((n / b ^ i % b : ℕ) : ℤ) - half b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbi : (b : ℤ) ^ i ≠ 0 := pow_ne_zero i hb'
  push_cast
  obtain ⟨m, rfl⟩ : ∃ m, δ = i + 1 + m := ⟨δ - (i + 1), by omega⟩
  rw [geom_split] at hn
  have hdiv : (n : ℤ) / (b : ℤ) ^ i
      = (x + half b * ∑ k ∈ range i, (b : ℤ) ^ k) / (b : ℤ) ^ i
        + (half b + (b : ℤ) * (half b * ∑ k ∈ range m, (b : ℤ) ^ k)) := by
    rw [hn, ← Int.add_mul_ediv_right _ _ hbi]
    congr 1
    ring
  unfold digit
  split_ifs with h
  · rw [lowDigit, iter_top hb, hdiv, ← add_assoc, Int.add_mul_emod_self_left]
  · have hm : m = 0 := by omega
    subst hm
    have h0 : 0 ≤ (n : ℤ) / (b : ℤ) ^ i := Int.ediv_nonneg (Int.natCast_nonneg n) (by positivity)
    have h1 : (n : ℤ) / (b : ℤ) ^ i < b := by
      have h2 : (n : ℤ) < (b : ℤ) ^ (i + 1 + 0) := by exact_mod_cast hlt
      rw [add_zero, pow_succ, mul_comm] at h2
      exact Int.ediv_lt_of_lt_mul (by positivity) h2
    rw [show i + 1 + 0 - 1 = i by omega, iter_top hb, Int.emod_eq_of_lt h0 h1, hdiv]
    simp

/-! ### The law of the representative -/

theorem sum_zmod {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ v : Zq, F v.val = ∑ k ∈ range q, F k := by
  refine sum_nbij' (fun v => v.val) (fun k => (k : Zq)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact mem_range.2 (ZMod.val_lt v)
  · intro k _
    exact mem_univ _
  · intro v _
    exact ZMod.natCast_zmod_val v
  · intro k hk
    exact ZMod.val_natCast_of_lt (mem_range.1 hk)
  · intro v _
    rfl

theorem sum_rep {M : Type*} [AddCommMonoid M] (F : ℤ → M) (T s Q : ℕ) (hT : T < Q)
    (hs : Q ≤ s + T + 1) :
    ∑ k ∈ range Q, F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - Q)
      = ∑ n ∈ Ico (s + T + 1 - Q) (s + T + 1), F ((n : ℤ) - s) := by
  obtain ⟨d, rfl⟩ : ∃ d, Q = T + 1 + d := ⟨Q - (T + 1), by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, s = a + d := ⟨s - d, by omega⟩
  have hA : a + d + T + 1 - (T + 1 + d) = a := by omega
  have h1 : ∑ k ∈ range (T + 1),
      F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - ((T + 1 + d : ℕ) : ℤ))
      = ∑ n ∈ Ico (a + d) (a + d + T + 1), F ((n : ℤ) - ((a + d : ℕ) : ℤ)) := by
    rw [sum_Ico_eq_sum_range, show a + d + T + 1 - (a + d) = T + 1 by omega]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [ite_eq_left (by omega)]
    congr 1
    push_cast
    ring
  have h2 : ∑ k ∈ range d, F (if ((T + 1 + k : ℕ) : ℤ) ≤ T then ((T + 1 + k : ℕ) : ℤ)
        else ((T + 1 + k : ℕ) : ℤ) - ((T + 1 + d : ℕ) : ℤ))
      = ∑ n ∈ Ico a (a + d), F ((n : ℤ) - ((a + d : ℕ) : ℤ)) := by
    rw [sum_Ico_eq_sum_range, show a + d - a = d by omega]
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega)]
    congr 1
    push_cast
    ring
  rw [hA, sum_range_add, h1, h2]
  exact (add_comm _ _).trans (sum_Ico_consecutive _ (by omega) (by omega))

theorem sum_fieldRep {M : Type*} [AddCommMonoid M] (b δ T s : ℕ)
    (hmin : min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) = T) (hT : T < q)
    (hs : q ≤ s + T + 1) (F : ℤ → M) :
    ∑ v : Zq, F (fieldRep b δ v) = ∑ n ∈ Ico (s + T + 1 - q) (s + T + 1), F ((n : ℤ) - s) := by
  rw [← sum_rep F T s q hT hs,
    ← sum_zmod fun k => F (if (k : ℤ) ≤ T then (k : ℤ) else (k : ℤ) - q)]
  refine sum_congr rfl fun v _ => ?_
  unfold fieldRep
  rw [hmin]

theorem fieldRep_cast (b δ : ℕ) (v : Zq) : ((fieldRep b δ v : ℤ) : Zq) = v := by
  unfold fieldRep
  split_ifs <;> simp

/-- The facts about a digit layout that the laws use: `T` is the largest representative, `s` the
shift `h (1 + b + ⋯ + b^(δ−1))`, and the shifted representatives fill `[A, E)`, `E ≤ b^δ`. -/
structure Layout (b δ T s A E : ℕ) : Prop where
  hb : 0 < b
  hmin : min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) = T
  hs : (s : ℤ) = half b * ∑ k ∈ range δ, (b : ℤ) ^ k
  hT : T < q
  hA : A + q = E
  hE : E = s + T + 1
  hlt : E ≤ b ^ δ

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

theorem Layout.sum_rep {M : Type*} [AddCommMonoid M] (F : ℤ → M) :
    ∑ v : Zq, F (fieldRep b δ v) = ∑ n ∈ Ico A E, F ((n : ℤ) - s) := by
  have hA : s + T + 1 - q = A := by have := g.hA; have := g.hE; omega
  rw [sum_fieldRep b δ T s g.hmin g.hT (by have := g.hA; have := g.hE; omega) F, hA, ← g.hE]

theorem Layout.digit_of_mem {n : ℕ} (hn : n < E) {i : ℕ} (hi : i < δ) :
    digit b δ ((n : ℤ) - s) i = ((n / b ^ i % b : ℕ) : ℤ) - half b :=
  digit_nat g.hb _ n (by rw [← g.hs]; ring) (lt_of_lt_of_le hn g.hlt) i hi

/-- Every representative is `n − s` for some `n` in `[A, E)`. -/
theorem Layout.rep_mem (v : Zq) : ∃ n, A ≤ n ∧ n < E ∧ fieldRep b δ v = (n : ℤ) - s := by
  have hA := g.hA
  have hE := g.hE
  have hT := g.hT
  have hv := ZMod.val_lt v
  unfold fieldRep
  rw [g.hmin]
  split_ifs with h
  · exact ⟨v.val + s, by omega, by omega, by push_cast; ring⟩
  · refine ⟨v.val + s - q, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **The exact law of the digit vector.** The digit vector of a uniform element of `Z_q` is the
vector of shifted base-`b` digits of an integer uniform on `[A, E)`. -/
theorem Layout.law {M : Type*} [AddCommMonoid M] (G : (Fin δ → ℤ) → M) :
    ∑ v : Zq, G (fun i => digit b δ (fieldRep b δ v) i)
      = ∑ n ∈ Ico A E, G (fun i => ((n / b ^ (i : ℕ) % b : ℕ) : ℤ) - half b) := by
  rw [g.sum_rep fun x => G fun i => digit b δ x i]
  refine sum_congr rfl fun n hn => ?_
  congr 1
  funext i
  exact g.digit_of_mem (mem_Ico.1 hn).2 i.2

/-- **Sums of products of digit functions** are differences of two prefix recursions. -/
theorem Layout.sum_prod {R : Type*} [CommRing R] (u : ℕ → ℤ → R) :
    ∑ v : Zq, ∏ i ∈ range δ, u i (digit b δ (fieldRep b δ v) i)
      = pre b (fun i e => u i ((e : ℤ) - half b)) δ E
        - pre b (fun i e => u i ((e : ℤ) - half b)) δ A := by
  rw [g.sum_rep fun x => ∏ i ∈ range δ, u i (digit b δ x i),
    ← sum_Ico_wt g.hb _ δ A E (by have := g.hA; omega) g.hlt]
  refine sum_congr rfl fun n hn => prod_congr rfl fun i hi => ?_
  rw [g.digit_of_mem (mem_Ico.1 hn).2 (mem_range.1 hi)]

/-- Every digit lies in `[−h, b − h)`. -/
theorem Layout.digit_mem (v : Zq) {i : ℕ} (hi : i < δ) :
    -half b ≤ digit b δ (fieldRep b δ v) i ∧ digit b δ (fieldRep b δ v) i < b - half b := by
  obtain ⟨n, _, hn, e⟩ := g.rep_mem v
  rw [e, g.digit_of_mem hn hi]
  have h1 : n / b ^ i % b < b := Nat.mod_lt _ g.hb
  have h2 : ((n / b ^ i % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ ((n / b ^ i % b : ℕ) : ℤ) := Int.natCast_nonneg _
  constructor <;> linarith

/-- The top digit lies in `[lo − h, hi − h]` when `[A, E) ⊆ [lo b^(δ−1), (hi + 1) b^(δ−1))`. -/
theorem Layout.top_mem (lo hi : ℕ) (hδ : 0 < δ) (hlo : lo * b ^ (δ - 1) ≤ A)
    (hhi : E ≤ (hi + 1) * b ^ (δ - 1)) (hhb : hi < b) (v : Zq) :
    (lo : ℤ) - half b ≤ digit b δ (fieldRep b δ v) (δ - 1)
      ∧ digit b δ (fieldRep b δ v) (δ - 1) ≤ (hi : ℤ) - half b := by
  obtain ⟨n, hA, hn, e⟩ := g.rep_mem v
  have hB := pow_pos g.hb (δ - 1)
  rw [e, g.digit_of_mem hn (by omega)]
  have h1 : lo ≤ n / b ^ (δ - 1) := (Nat.le_div_iff_mul_le hB).2 (hlo.trans hA)
  have h2 : n / b ^ (δ - 1) < hi + 1 := (Nat.div_lt_iff_lt_mul hB).2 (lt_of_lt_of_le hn hhi)
  rw [Nat.mod_eq_of_lt (by omega)]
  have h1' : (lo : ℤ) ≤ ((n / b ^ (δ - 1) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2' : ((n / b ^ (δ - 1) : ℕ) : ℤ) ≤ (hi : ℤ) := by exact_mod_cast Nat.lt_succ_iff.1 h2
  constructor <;> linarith

end Law

/-! ### The marginal digit laws (generated by `fielddigits/gen.py` from `budget.field_stats`) -/

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-16 digit `i` is `e - 8`. -/
def law16 : List (List ℤ) :=
  [[268435449, 268435449, 268435449, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450],
   [268435440, 268435440, 268435440, 268435440, 268435440, 268435440, 268435453, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456]]

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-32 digit `i` is `e - 16`. -/
def law32 : List (List ℤ) :=
  [[134217724, 134217724, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217724],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217727, 134217696, 134217696, 134217696, 134217726, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 519552446, 1073741824, 1073741824, 1073741824, 554189279, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-64 digit `i` is `e - 32`. -/
def law64 : List (List ℤ) :=
  [[67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108847, 67108800, 67108846, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528349102, 1073741824, 1073741824, 1073741824, 545392623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-! ### The three layouts of C1 -/

theorem layout16 : Layout 16 8 2004318071 2290649224 99 4294967296 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout32 : Layout 32 7 2147483598 17734058512 15586574914 19881542111 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout64 : Layout 64 6 2147483598 34905131040 32757647442 37052614639 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

/-! ### Marginal laws and the two moments of the digit energy -/

/-- The weight that reads the square of digit `i`. -/
def U1 (i : ℕ) : ℕ → ℤ → ℤ := fun k x => if k = i then x ^ 2 else 1

/-- The weight that reads the product of the squares of digits `i` and `j`. -/
def U2 (i j : ℕ) : ℕ → ℤ → ℤ := fun k x => U1 i k x * U1 j k x

/-- The weight that reads the event "digit `i` is `d`". -/
def Um (i : ℕ) (d : ℤ) : ℕ → ℤ → ℤ := fun k x => if k = i then (if x = d then 1 else 0) else 1

/-- The sum over `Z_q` of the product of the digit functions `u`, as a closed recursion. -/
def dp (b δ A E : ℕ) (u : ℕ → ℤ → ℤ) : ℤ :=
  pre b (fun i e => u i ((e : ℤ) - half b)) δ E - pre b (fun i e => u i ((e : ℤ) - half b)) δ A

/-- The digit energy of one field element: the sum of its squared digits (`f_b` of
completeness-v2.md, the unit of `budget.digit_moments`). -/
def fZ (b δ : ℕ) (v : Zq) : ℤ := ∑ i ∈ range δ, digit b δ (fieldRep b δ v) i ^ 2

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

/-- The marginal law of digit `i`. -/
theorem Layout.card_digit {i : ℕ} (hi : i < δ) (d : ℤ) :
    (#(univ.filter fun v : Zq => digit b δ (fieldRep b δ v) i = d) : ℤ)
      = dp b δ A E (Um i d) := by
  rw [dp, ← g.sum_prod (Um i d), card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [Um, prod_ite_eq', hi]

theorem Layout.sum_f : ∑ v : Zq, fZ b δ v = psum (fun i => dp b δ A E (U1 i)) δ := by
  rw [psum_eq]
  unfold fZ
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [dp, ← g.sum_prod (U1 i)]
  refine sum_congr rfl fun v _ => ?_
  simp [U1, prod_ite_eq', mem_range.1 hi]

theorem Layout.sum_f_sq :
    ∑ v : Zq, fZ b δ v ^ 2 = psum (fun i => psum (fun j => dp b δ A E (U2 i j)) δ) δ := by
  simp only [psum_eq]
  unfold fZ
  rw [sum_congr rfl fun v _ => (pow_two _).trans (sum_mul_sum _ _ _ _), sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [dp, ← g.sum_prod (U2 i j)]
  refine sum_congr rfl fun v _ => ?_
  simp only [U2]
  rw [prod_mul_distrib]
  simp only [U1, prod_ite_eq', hi, hj, ↓reduceIte]

/-- The range of the digit energy: `k` balanced digits and a top digit in `[lo − h, hi − h]`. -/
theorem Layout.fZ_le (h lo hi k : ℕ) (c : ℤ) (hδ : δ = k + 1) (hh : half b = h) (hb2 : b = 2 * h)
    (hlo : lo * b ^ (δ - 1) ≤ A) (hhi : E ≤ (hi + 1) * b ^ (δ - 1)) (hhb : hi < b)
    (hc : ∀ x : ℤ, (lo : ℤ) - h ≤ x → x ≤ (hi : ℤ) - h → x ^ 2 ≤ c) (v : Zq) :
    fZ b δ v ≤ k * (h : ℤ) ^ 2 + c := by
  have htop := g.top_mem lo hi (by omega) hlo hhi hhb v
  have hlow : ∀ i ∈ range k, digit b δ (fieldRep b δ v) i ^ 2 ≤ (h : ℤ) ^ 2 := by
    intro i hi
    have hd := g.digit_mem v (i := i) (by have := mem_range.1 hi; omega)
    have hb2' : (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hb2
    rw [hh, hb2'] at hd
    exact sq_le_sq' hd.1 (by linarith [hd.2])
  subst hδ
  unfold fZ
  rw [sum_range_succ]
  refine add_le_add ((sum_le_sum hlow).trans (by simp)) ?_
  rw [Nat.add_sub_cancel, hh] at htop
  exact hc _ htop.1 htop.2

end Law

theorem S1_16 : psum (fun i => dp 16 8 99 4294967296 (U1 i)) 8 = 738734331487 := by
  decide +kernel

theorem S2_16 :
    psum (fun i => psum (fun j => dp 16 8 99 4294967296 (U2 i j)) 8) 8 = 140058864403591 := by
  decide +kernel

theorem S1_32 : psum (fun i => dp 32 7 15586574914 19881542111 (U1 i)) 7 = 2209760664406 := by
  decide +kernel

theorem S2_32 :
    psum (fun i => psum (fun j => dp 32 7 15586574914 19881542111 (U2 i j)) 7) 7
      = 1288515957080302 := by
  decide +kernel

theorem S1_64 : psum (fun i => dp 64 6 32757647442 37052614639 (U1 i)) 6 = 7340099066751 := by
  decide +kernel

theorem S2_64 :
    psum (fun i => psum (fun j => dp 64 6 32757647442 37052614639 (U2 i j)) 6) 6
      = 14550724254099567 := by
  decide +kernel

/-- **Exact first and second integer moments** of the digit energy (`budget.digit_moments`). -/
theorem sum_fZ_16 : ∑ v : Zq, fZ 16 8 v = 738734331487 := layout16.sum_f.trans S1_16
theorem sum_fZ_sq_16 : ∑ v : Zq, fZ 16 8 v ^ 2 = 140058864403591 := layout16.sum_f_sq.trans S2_16
theorem sum_fZ_32 : ∑ v : Zq, fZ 32 7 v = 2209760664406 := layout32.sum_f.trans S1_32
theorem sum_fZ_sq_32 : ∑ v : Zq, fZ 32 7 v ^ 2 = 1288515957080302 :=
  layout32.sum_f_sq.trans S2_32
theorem sum_fZ_64 : ∑ v : Zq, fZ 64 6 v = 7340099066751 := layout64.sum_f.trans S1_64
theorem sum_fZ_sq_64 : ∑ v : Zq, fZ 64 6 v ^ 2 = 14550724254099567 :=
  layout64.sum_f_sq.trans S2_64

/-- **The marginal digit laws** (`budget.digit_marginals`): digit `i` equals `e − h` for exactly
`law[i][e]` elements of `Z_q`. -/
theorem marginal16 (i : Fin 8) (e : Fin 16) :
    (#(univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i = ((e : ℕ) : ℤ) - 8) : ℤ)
      = (law16.getD i []).getD e 0 := by
  rw [layout16.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal32 (i : Fin 7) (e : Fin 32) :
    (#(univ.filter fun v : Zq => digit 32 7 (fieldRep 32 7 v) i = ((e : ℕ) : ℤ) - 16) : ℤ)
      = (law32.getD i []).getD e 0 := by
  rw [layout32.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal64 (i : Fin 6) (e : Fin 64) :
    (#(univ.filter fun v : Zq => digit 64 6 (fieldRep 64 6 v) i = ((e : ℕ) : ℤ) - 32) : ℤ)
      = (law64.getD i []).getD e 0 := by
  rw [layout64.card_digit i.2]
  revert i e
  decide +kernel

/-- **Ranges.** Every base-16 digit lies in `[−8, 7]`, the top digit included. -/
theorem digit16_mem (v : Zq) (i : Fin 8) :
    -8 ≤ digit 16 8 (fieldRep 16 8 v) i ∧ digit 16 8 (fieldRep 16 8 v) i ≤ 7 := by
  have h := layout16.digit_mem v i.2
  have e : half 16 = 8 := by norm_num [half]
  rw [e] at h
  exact ⟨h.1, by have := h.2; push_cast at this; linarith⟩

/-- The top base-32 digit lies in `[−2, 2]`. -/
theorem top32_mem (v : Zq) :
    -2 ≤ digit 32 7 (fieldRep 32 7 v) 6 ∧ digit 32 7 (fieldRep 32 7 v) 6 ≤ 2 := by
  have h := layout32.top_mem 14 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

/-- The top base-64 digit lies in `[−2, 2]`. -/
theorem top64_mem (v : Zq) :
    -2 ≤ digit 64 6 (fieldRep 64 6 v) 5 ∧ digit 64 6 (fieldRep 64 6 v) 5 ≤ 2 := by
  have h := layout64.top_mem 30 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

theorem fZ_le_32 (v : Zq) : fZ 32 7 v ≤ 1540 := by
  have h := layout32.fZ_le 16 14 18 6 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

theorem fZ_le_64 (v : Zq) : fZ 64 6 v ≤ 5124 := by
  have h := layout64.fZ_le 32 30 34 5 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

/-! ### Means and variances under the uniform law -/

/-- The digit energy as a real random variable on `Z_q`. -/
def fE (b δ : ℕ) (v : Zq) : ℝ := ∑ i ∈ range δ, (digit b δ (fieldRep b δ v) i : ℝ) ^ 2

theorem fE_eq (b δ : ℕ) (v : Zq) : fE b δ v = (fZ b δ v : ℝ) := by simp [fE, fZ]

section FinProbLemmas

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

theorem E_const_mul (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => c * X ω) = c * P.E X := by
  simp only [FinProb.E, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem Var_const_mul (c : ℝ) (X : Ω → ℝ) : P.Var (fun ω => c * X ω) = c ^ 2 * P.Var X := by
  unfold FinProb.Var
  rw [E_const_mul, ← E_const_mul P (c ^ 2)]
  congr 1
  funext ω
  ring

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  have h : ∀ ω, P.w ω * (X ω - P.E X) ^ 2
      = P.w ω * X ω ^ 2 - 2 * P.E X * (P.w ω * X ω) + P.E X ^ 2 * P.w ω := fun ω => by ring
  have hm : ∑ ω, P.w ω * X ω = P.E X := rfl
  unfold FinProb.Var
  rw [FinProb.E, sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, P.sum_one, hm]
  simp only [FinProb.E]
  ring

end FinProbLemmas

theorem unif_E (X : Zq → ℝ) : (FinProb.uniform Zq).E X = (∑ v, X v) / q := by
  show ∑ v, 1 / (Fintype.card Zq : ℝ) * X v = _
  rw [← mul_sum, ZMod.card]
  ring

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

theorem Layout.mean (S1 : ℤ) (h1 : psum (fun i => dp b δ A E (U1 i)) δ = S1) :
    (FinProb.uniform Zq).E (fE b δ) = S1 / q := by
  rw [unif_E, ← h1, ← g.sum_f]
  simp [fE_eq]

theorem Layout.second (S2 : ℤ)
    (h2 : psum (fun i => psum (fun j => dp b δ A E (U2 i j)) δ) δ = S2) :
    (FinProb.uniform Zq).E (fun v => fE b δ v ^ 2) = S2 / q := by
  rw [unif_E, ← h2, ← g.sum_f_sq]
  simp [fE_eq]

end Law

/-- `E f_16`, `E f_32`, `E f_64` of `budget.field_stats`, as exact rationals. -/
def mf16 : ℝ := 738734331487 / 4294967197
def mf32 : ℝ := 2209760664406 / 4294967197
def mf64 : ℝ := 7340099066751 / 4294967197

/-- `Var f_16`, `Var f_32`, `Var f_64` of `budget.field_stats`, as exact rationals. -/
def vf16 : ℝ := 140058864403591 / 4294967197 - mf16 ^ 2
def vf32 : ℝ := 1288515957080302 / 4294967197 - mf32 ^ 2
def vf64 : ℝ := 14550724254099567 / 4294967197 - mf64 ^ 2

/-- **Exact means.** -/
theorem mean16 : (FinProb.uniform Zq).E (fE 16 8) = mf16 := by
  rw [layout16.mean _ S1_16, mf16]; norm_num [q]

theorem mean32 : (FinProb.uniform Zq).E (fE 32 7) = mf32 := by
  rw [layout32.mean _ S1_32, mf32]; norm_num [q]

theorem mean64 : (FinProb.uniform Zq).E (fE 64 6) = mf64 := by
  rw [layout64.mean _ S1_64, mf64]; norm_num [q]

/-- **Exact variances.** -/
theorem var16 : (FinProb.uniform Zq).Var (fE 16 8) = vf16 := by
  rw [Var_eq, layout16.second _ S2_16, mean16, vf16]; norm_num [q]

theorem var32 : (FinProb.uniform Zq).Var (fE 32 7) = vf32 := by
  rw [Var_eq, layout32.second _ S2_32, mean32, vf32]; norm_num [q]

theorem var64 : (FinProb.uniform Zq).Var (fE 64 6) = vf64 := by
  rw [Var_eq, layout64.second _ S2_64, mean64, vf64]; norm_num [q]

/-- **Ranges** (`fmax` of `bernstein/inputs.py`). -/
theorem fE_le_32 (v : Zq) : fE 32 7 v ≤ 1540 := by
  rw [fE_eq]; exact_mod_cast fZ_le_32 v

theorem fE_le_64 (v : Zq) : fE 64 6 v ≤ 5124 := by
  rw [fE_eq]; exact_mod_cast fZ_le_64 v

/-! ### The field block of the three Bernstein tails

A field unit is `c · f(v)` for one coefficient `v` uniform on `Z_q` and its logical weight
`c ∈ {1, 2}`. These lemmas are the field parts of `hmean` and `hV` and the whole of `hM₂` in
`Chain.FinProb.tail_LF_row`, `tail_5_row` and `tail_T_row` of `Bernstein.lean`, with
`Q₂ j = FinProb.uniform Zq` and `X₂ j v = c j * fE b δ v`. -/

section Units

variable {J : Type*} [Fintype J] (c : J → ℝ)

theorem units_mean (X : Zq → ℝ) :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * X v) = (∑ j, c j) * (FinProb.uniform Zq).E X := by
  simp only [E_const_mul, sum_mul]

theorem units_var (X : Zq → ℝ) :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * X v)
      = (∑ j, c j ^ 2) * (FinProb.uniform Zq).Var X := by
  simp only [Var_const_mul, sum_mul]

theorem field32_mean :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * fE 32 7 v) = (∑ j, c j) * mf32 := by
  rw [units_mean, mean32]

theorem field64_mean :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * fE 64 6 v) = (∑ j, c j) * mf64 := by
  rw [units_mean, mean64]

theorem field32_var :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * fE 32 7 v) = (∑ j, c j ^ 2) * vf32 := by
  rw [units_var, var32]

theorem field64_var :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * fE 64 6 v) = (∑ j, c j ^ 2) * vf64 := by
  rw [units_var, var64]

end Units

theorem unit_centered_le (X : Zq → ℝ) {c F : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (hX : ∀ v, X v ≤ F)
    (hF : (FinProb.uniform Zq).E X ≤ F) (v : Zq) :
    c * X v - (FinProb.uniform Zq).E (fun v => c * X v)
      ≤ 2 * (F - (FinProb.uniform Zq).E X) := by
  rw [E_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hX v) h0,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hF)]

/-- `hM₂` of `tail_LF_row`: `M_LF = 2 (1540 − E f_32) ≤ 2,051`. -/
theorem field32_hM {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (v : Zq) :
    c * fE 32 7 v - (FinProb.uniform Zq).E (fun v => c * fE 32 7 v) ≤ 2051 := by
  have h := unit_centered_le (fE 32 7) h0 h2 fE_le_32 (by rw [mean32, mf32]; norm_num) v
  rw [mean32, mf32] at h
  exact h.trans (by norm_num)

/-- `hM₂` of `tail_5_row` and `tail_T_row`: `M_5 = M_T = 2 (5124 − E f_64) ≤ 6,830`. -/
theorem field64_hM {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (v : Zq) :
    c * fE 64 6 v - (FinProb.uniform Zq).E (fun v => c * fE 64 6 v) ≤ 6830 := by
  have h := unit_centered_le (fE 64 6) h0 h2 fE_le_64 (by rw [mean64, mf64]; norm_num) v
  rw [mean64, mf64] at h
  exact h.trans (by norm_num)

/-! ### Uniform balanced digits (completeness-v2.md Step 4 and `budget.uniform_digit`) -/

theorem sum_fin_range {n : ℕ} (f : ℕ → ℝ) :
    (FinProb.uniform (Fin (n + 1))).E (fun d => f d) = (∑ k ∈ range (n + 1), f k) / (n + 1) := by
  show ∑ d : Fin (n + 1), 1 / (Fintype.card (Fin (n + 1)) : ℝ) * f d = _
  rw [← mul_sum, Fin.sum_univ_eq_sum_range, Fintype.card_fin]
  push_cast
  ring

/-- A centered uniform base-16 digit has variance `σ² = 85/4`. -/
theorem uniform16_var :
    (FinProb.uniform (Fin 16)).E (fun d => (((d : ℕ) : ℝ) - 8 + 1 / 2) ^ 2) = 85 / 4 := by
  rw [sum_fin_range (fun k => ((k : ℝ) - 8 + 1 / 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- Its fourth moment is `12937/16`, at most `3σ⁴`. -/
theorem uniform16_fourth :
    (FinProb.uniform (Fin 16)).E (fun d => (((d : ℕ) : ℝ) - 8 + 1 / 2) ^ 4) = 12937 / 16
      ∧ (12937 / 16 : ℝ) ≤ 3 * (85 / 4) ^ 2 := by
  rw [sum_fin_range (fun k => ((k : ℝ) - 8 + 1 / 2) ^ 4)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- `budget.uniform_digit(32)`: `E l² = 171/2` and `Var l² = 23529/4`. -/
theorem uniform32_sq :
    (FinProb.uniform (Fin 32)).E (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 171 / 2
      ∧ (FinProb.uniform (Fin 32)).Var (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 23529 / 4 := by
  have h1 : (FinProb.uniform (Fin 32)).E (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 171 / 2 := by
    rw [sum_fin_range (fun k => ((k : ℝ) - 16) ^ 2)]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [Var_eq, h1, sum_fin_range (fun k => (((k : ℝ) - 16) ^ 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- `budget.uniform_digit(64)`: `E l² = 683/2` and `Var l² = 373737/4`. -/
theorem uniform64_sq :
    (FinProb.uniform (Fin 64)).E (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 683 / 2
      ∧ (FinProb.uniform (Fin 64)).Var (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 373737 / 4 := by
  have h1 : (FinProb.uniform (Fin 64)).E (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 683 / 2 := by
    rw [sum_fin_range (fun k => ((k : ℝ) - 32) ^ 2)]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [Var_eq, h1, sum_fin_range (fun k => (((k : ℝ) - 32) ^ 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-! ### The numeric inputs of the three tails, in exact arithmetic -/

/-- `μ_F = 108 · 224 · E f_32` of Lemma 5.4 Step 2. -/
theorem muF_le : 108 * 224 * mf32 ≤ 12446784.235 := by
  rw [mf32]; norm_num

/-- `hV` of `tail_LF_row`: `V_LF = 512 · 416 · Var l² + 108 · 416 · Var f_32 ≤ 2,838,639,496`. -/
theorem VLF_le : 512 * 416 * (23529 / 4 : ℝ) + 108 * 416 * vf32 ≤ 2838639496 := by
  rw [vf32, mf32]; norm_num

theorem sqrt_le_of {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s ^ 2) : √x ≤ s :=
  Real.sqrt_le_iff.2 ⟨hs, h⟩

/-- `μ_5` of Section 7.4, at most `44,476,455.5`. -/
theorem mu5_le :
    256 * 224 * (683 / 2 : ℝ) + 256 * 224 / 4 + 64 * 224 * mf64 + 2 * 776026197 / 4096
      ≤ 44476455.5 := by
  rw [mf64]; norm_num

/-- `hV` of `tail_5_row`: `V_5 ≤ 22,595,696,813`, with real square roots. -/
theorem V5_le :
    (√(256 * 416) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64) ^ 2 + 64 * 416 * vf64
      ≤ 22595696813 := by
  have h1 : √(256 * 416 : ℝ) ≤ 326337248869939 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h2 : √(373737 / 4 : ℝ) ≤ 305670165374379 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h3 : √(776026197 : ℝ) ≤ 6964311689786723 / 250000000000 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have hsd : √(256 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64
      ≤ 326337248869939 / 10 ^ 12 * (305670165374379 / 10 ^ 12 + 1 / 2)
        + 2 * (6964311689786723 / 250000000000) / 64 := by gcongr
  have h0 : (0 : ℝ) ≤ √(256 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64 := by
    positivity
  refine (add_le_add (pow_le_pow_left₀ h0 hsd 2) le_rfl).trans ?_
  rw [vf64, mf64]; norm_num

/-- `hmean` of `tail_T_row`: `m* ≤ 34,698,785`. -/
theorem mT_le :
    128 * 224 * (683 / 2 : ℝ) + 128 * 224 / 4 + 63 * 224 * mf64 + 2 * 1603011704 / 4096
      ≤ 34698785 := by
  rw [mf64]; norm_num

/-- `hV` of `tail_T_row`: `V_T ≤ 17,413,516,453`, with real square roots. The margin over the
value with the square roots rounded up at `10^-12` is `0.0037`. -/
theorem VT_le :
    (√(128 * 416) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64) ^ 2 + 63 * 416 * vf64
      ≤ 17413516453 := by
  have h1 : √(128 * 416 : ℝ) ≤ 450693909433 / 1953125000 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h2 : √(373737 / 4 : ℝ) ≤ 305670165374379 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h3 : √(1603011704 : ℝ) ≤ 40037628601104737 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have hsd : √(128 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64
      ≤ 450693909433 / 1953125000 * (305670165374379 / 10 ^ 12 + 1 / 2)
        + 2 * (40037628601104737 / 10 ^ 12) / 64 := by gcongr
  have h0 : (0 : ℝ) ≤ √(128 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64 := by
    positivity
  refine (add_le_add (pow_le_pow_left₀ h0 hsd 2) le_rfl).trans ?_
  rw [vf64, mf64]; norm_num

/-! ### The coupling of completeness-v2.md Lemma 5.4 Step 4 -/

theorem coupling_scalar {x y P M : ℝ} (hP : 0 < P) (hPM : P ≤ M) (hx0 : 0 ≤ x) (hxP : x ≤ P)
    (hxy : x ≤ y) (hy : y ≤ x + (M - P)) : |x / P - y / M| ≤ 1 - P / M := by
  have hM : 0 < M := lt_of_lt_of_le hP hPM
  have hxM : x / M = x / P * (P / M) := by field_simp
  have h1 : x / M ≤ y / M := div_le_div_of_nonneg_right hxy hM.le
  have h2 : y / M ≤ x / M + (1 - P / M) := by
    have h := div_le_div_of_nonneg_right hy hM.le
    rwa [add_div, sub_div, div_self hM.ne'] at h
  have hp0 : 0 ≤ x / P := div_nonneg hx0 hP.le
  have hp1 : x / P ≤ 1 := (div_le_one hP).2 hxP
  have hr1 : P / M ≤ 1 := (div_le_one hM).2 hPM
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 hr1),
      mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hr1)]

/-- **Coupling.** If `φ` embeds `α` in `β`, an event on `ι`-indexed families changes probability
by at most `|ι| (1 − |α|/|β|)` when the uniform law on `α`, pushed along `φ`, is replaced by the
uniform law on `β`. -/
theorem coupling_general {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [Nonempty α]
    (φ : α → β) (hφ : Function.Injective φ) (A : (ι → β) → Prop) :
    |uPr (ι → α) (fun x => A fun k => φ (x k)) - uPr (ι → β) A|
      ≤ Fintype.card ι * (1 - (Fintype.card α : ℝ) / Fintype.card β) := by
  have hΦ : Function.Injective fun (x : ι → α) k => φ (x k) :=
    fun x y h => funext fun k => hφ (congrFun h k)
  have hST : #(univ.filter fun x : ι → α => A fun k => φ (x k)) ≤ #(univ.filter A) := by
    rw [← card_image_of_injective _ hΦ]
    refine card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  have hsub : univ.filter A ⊆ (univ.filter fun x : ι → α => A fun k => φ (x k)).image
      (fun x k => φ (x k)) ∪ (univ.image fun (x : ι → α) k => φ (x k))ᶜ := by
    intro y hy
    by_cases h : y ∈ univ.image fun (x : ι → α) k => φ (x k)
    · obtain ⟨x, _, rfl⟩ := mem_image.1 h
      exact mem_union_left _
        (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, rfl⟩)
    · exact mem_union_right _ (mem_compl.2 h)
  have hPM : Fintype.card (ι → α) ≤ Fintype.card (ι → β) := Fintype.card_le_of_injective _ hΦ
  have hTS : #(univ.filter A) ≤ #(univ.filter fun x : ι → α => A fun k => φ (x k))
      + (Fintype.card (ι → β) - Fintype.card (ι → α)) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_image_of_injective _ hΦ, card_compl, card_image_of_injective _ hΦ, card_univ]
  have hP : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  have hTS' : (#(univ.filter A) : ℝ) ≤ #(univ.filter fun x : ι → α => A fun k => φ (x k))
      + ((Fintype.card (ι → β) : ℝ) - Fintype.card (ι → α)) := by
    rw [← Nat.cast_sub hPM]
    exact_mod_cast hTS
  have key := coupling_scalar hP (by exact_mod_cast hPM) (Nat.cast_nonneg _)
    (by exact_mod_cast card_le_univ _) (by exact_mod_cast hST) hTS'
  refine (le_of_eq_of_le ?_ key).trans ?_
  · unfold uPr uniformPr
    congr!
  · have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have hab : (Fintype.card α : ℝ) ≤ Fintype.card β := by
      exact_mod_cast Fintype.card_le_of_injective φ hφ
    have hr0 : 0 ≤ (Fintype.card α : ℝ) / Fintype.card β := div_nonneg ha.le (ha.le.trans hab)
    have hb := one_add_mul_le_pow (a := (Fintype.card α : ℝ) / Fintype.card β - 1)
      (by linarith) (Fintype.card ι)
    rw [Fintype.card_fun, Fintype.card_fun]
    push_cast
    rw [← div_pow]
    rw [add_sub_cancel] at hb
    linarith

/-- The shifted representative `x + 8 (1 + 16 + ⋯ + 16^7)` of the base-16 layout. -/
def nat16 (v : Zq) : ℕ := (fieldRep 16 8 v + ((2290649224 : ℕ) : ℤ)).toNat

/-- The base-16 digit vector of a field element as a point of the cube `[−8, 7]^8`. -/
def enc16 (v : Zq) : Fin 8 → Fin 16 :=
  fun i => ⟨nat16 v / 16 ^ (i : ℕ) % 16, Nat.mod_lt _ (by norm_num)⟩

theorem nat16_spec (v : Zq) :
    nat16 v < 4294967296 ∧ fieldRep 16 8 v = (nat16 v : ℤ) - ((2290649224 : ℕ) : ℤ) := by
  obtain ⟨n, _, hn, e⟩ := layout16.rep_mem v
  have h : nat16 v = n := by
    unfold nat16
    rw [e, sub_add_cancel, Int.toNat_natCast]
  rw [h]
  exact ⟨hn, e⟩

theorem digit_enc16 (v : Zq) (i : Fin 8) :
    ((enc16 v i : ℕ) : ℤ) - 8 = digit 16 8 (fieldRep 16 8 v) i := by
  obtain ⟨hlt, e⟩ := nat16_spec v
  rw [e, layout16.digit_of_mem hlt i.2]
  norm_num [enc16, half]

/-- The digit map is injective: `Z_q` embeds in the cube, which has `2^32` points. -/
theorem enc16_injective : Function.Injective enc16 := by
  intro v v' h
  have hn : nat16 v = nat16 v' :=
    eq_of_digits_eq (b := 16) (by norm_num) 8 _ _ (nat16_spec v).1 (nat16_spec v').1
      fun i hi => by
        have := congrArg (fun f : Fin 8 → Fin 16 => (f ⟨i, hi⟩ : ℕ)) h
        simpa [enc16] using this
  rw [← fieldRep_cast 16 8 v, ← fieldRep_cast 16 8 v', (nat16_spec v).2, (nat16_spec v').2, hn]

/-- **Step 4.** Replacing the base-16 digit vectors of `|ι|` uniform field coefficients by
independent uniform vectors of `[−8, 7]^8` changes the probability of every event by at most
`|ι| · 99 / 2^32`. -/
theorem coupling16 {ι : Type} [Fintype ι] (A : (ι → Fin 8 → ℤ) → Prop) :
    |uPr (ι → Zq) (fun v => A fun k i => digit 16 8 (fieldRep 16 8 (v k)) i)
        - uPr (ι → Fin 8 → Fin 16) (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)|
      ≤ Fintype.card ι * (99 / 2 ^ 32) := by
  have h := coupling_general (ι := ι) enc16 enc16_injective
    (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)
  simp only [digit_enc16] at h
  refine h.trans (le_of_eq ?_)
  rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num [q]

/-- The coupling cost of the `330 · 128 = 42,240` field coefficients of `S_3`:
`TV = 42,240 · 99 / 2^32 ≤ 9.736419 · 10^-4`. -/
theorem coupling_S3 {ι : Type} [Fintype ι] (hι : Fintype.card ι = 42240)
    (A : (ι → Fin 8 → ℤ) → Prop) :
    |uPr (ι → Zq) (fun v => A fun k i => digit 16 8 (fieldRep 16 8 (v k)) i)
        - uPr (ι → Fin 8 → Fin 16) (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)|
      ≤ 9736419 / 10 ^ 10 := by
  refine (coupling16 A).trans ?_
  rw [hι]
  norm_num

end FieldDigits

namespace AkitaOffset

namespace C1

open OffsetDigit

/-! ### The packing matrix -/

/-- The packing coefficient of logical digit `a` in committed coordinate `p`: the matrix `P`. -/
def pc (a p : Fin 128) : ℤ := packCoef (a.val / 4) (a.val % 4) p.val

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ a : Fin 128, pc a p * l a := by
  unfold pack pc
  rw [← (finProdFinEquiv (m := 32) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  have ht := t.isLt
  have hj := j.isLt
  have h1 : (j.val + 4 * t.val) / 4 = t.val := by omega
  have h2 : (j.val + 4 * t.val) % 4 = j.val := by omega
  have h3 : (finProdFinEquiv (t, j) : Fin (32 * 4)) = (⟨4 * t.val + j.val, by omega⟩ : Fin 128) :=
    Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [h3]
  simp only [h1, h2, show 4 * t.val + j.val = j.val + 4 * t.val by omega]

/-- The first committed coordinate that reads logical digit `a`. -/
def pos1 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + 16 * (a.val % 4) else a.val / 4 + 48 + 16 * (a.val % 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `a`; equal to the first when
`a % 4 = 0`. -/
def pos2 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + (128 - 16 * (a.val % 4)) % 128
      else a.val / 4 + 48 - 16 * (a.val % 4)) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp : ∀ a p : Fin 128, p = pos1 a ∨ p = pos2 a ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_supp : ∀ a b : Fin 128,
    pc a (pos1 a) * pc b (pos1 a) + (if pos2 a = pos1 a then 0 else pc a (pos2 a) * pc b (pos2 a))
      = if a = b then wLog a.val else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)`: the columns of the packing matrix are orthogonal with squared norms
`wLog`. -/
theorem pc_gram (a b : Fin 128) :
    ∑ p : Fin 128, pc a p * pc b p = if a = b then wLog a.val else 0 := by
  rw [← pc_gram_supp a b]
  by_cases h : pos2 a = pos1 a
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (pos1 a) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp
    · exact absurd (h1.trans h) hp
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (pos1 a) (pos2 a) (Ne.symm h) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp.1
    · exact absurd h1 hp.2
    · rw [h1, zero_mul]

/-- The first logical digit that committed coordinate `p` reads. -/
def dig1 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val / 16 = 0 then 4 * (p.val % 16)
    else if p.val / 16 < 4 then 4 * (p.val % 16) + p.val / 16
    else if p.val / 16 = 4 then 64 + 4 * (p.val % 16)
    else 64 + 4 * (p.val % 16) + p.val / 16 - 4) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- The second logical digit that committed coordinate `p` reads; equal to the first when
`p / 16` is 0 or 4. -/
def dig2 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val / 16 = 0 then 4 * (p.val % 16)
    else if p.val / 16 < 4 then 64 + 4 * (p.val % 16) + 4 - p.val / 16
    else if p.val / 16 = 4 then 64 + 4 * (p.val % 16)
    else 4 * (p.val % 16) + 8 - p.val / 16) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp_phys : ∀ p a : Fin 128, a = dig1 p ∨ a = dig2 p ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_phys_supp : ∀ p p' : Fin 128,
    pc (dig1 p) p * pc (dig1 p) p'
        + (if dig2 p = dig1 p then 0 else pc (dig2 p) p * pc (dig2 p) p')
      = if p = p' then wPhys p.val else 0 := by
  decide +kernel

/-- `PPᵀ = diag(ω)`: the rows of the packing matrix are orthogonal with squared norms `wPhys`. -/
theorem pc_gram_phys (p p' : Fin 128) :
    ∑ a : Fin 128, pc a p * pc a p' = if p = p' then wPhys p.val else 0 := by
  rw [← pc_gram_phys_supp p p']
  by_cases h : dig2 p = dig1 p
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (dig1 p) fun a ha => ?_
    rcases pc_supp_phys p a with h1 | h1 | h1
    · exact absurd h1 ha
    · exact absurd (h1.trans h) ha
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (dig1 p) (dig2 p) (Ne.symm h) fun a ha => ?_
    rcases pc_supp_phys p a with h1 | h1 | h1
    · exact absurd h1 ha.1
    · exact absurd h1 ha.2
    · rw [h1, zero_mul]

/-- The energy of one cell in logical digits: `‖pack l‖² = Σ w_a l_a²`. -/
theorem pack_sq_sum (l : Fin 128 → ℤ) :
    ∑ p, pack l p ^ 2 = ∑ a : Fin 128, wLog a.val * l a ^ 2 := by
  simp only [pack_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, pc a p * l a * (pc b p * l b)
      = (if a = b then wLog a.val else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- The transposed statement: `‖Pᵀ z‖² = Σ ω_p z_p²` for every committed vector `z`. -/
theorem packT_sq_sum (z : Fin 128 → ℤ) :
    ∑ a : Fin 128, (∑ p : Fin 128, pc a p * z p) ^ 2 = ∑ p : Fin 128, wPhys p.val * z p ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ p', ∑ a, pc a p * z p * (pc a p' * z p')
      = (if p = p' then wPhys p.val else 0) * (z p * z p') := by
    intro p'
    rw [← pc_gram_phys p p', Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

end C1

end AkitaOffset

end

namespace TopRows

/-- A cylinder of the colex order: the support holds the positions `fx` and a uniformly random
`kk`-subset of `[0, a)`. -/
structure Cyl where
  /-- The fixed positions, all at least `a`. -/
  fx : List ℕ
  /-- The free positions are `[0, a)`. -/
  a : ℕ
  /-- The number of free positions in the support. -/
  kk : ℕ

/-- The cylinders of the first `2^98` supports of weight 31 in colex order (`budget.CYL`). -/
def cyls : List Cyl := [
  ⟨[], 126, 31⟩,
  ⟨[126], 122, 30⟩,
  ⟨[126, 122], 121, 29⟩,
  ⟨[126, 122, 121], 114, 28⟩,
  ⟨[126, 122, 121, 114], 104, 27⟩,
  ⟨[126, 122, 121, 114, 104], 100, 26⟩,
  ⟨[126, 122, 121, 114, 104, 100], 92, 25⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92], 91, 24⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91], 85, 23⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85], 81, 22⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81], 80, 21⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80], 77, 20⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77], 74, 19⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74], 72, 18⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72], 71, 17⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71], 64, 16⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64], 54, 15⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54], 53, 14⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53], 51, 13⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51], 49, 12⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49], 45, 11⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45], 44, 10⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44], 41, 9⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41], 36, 8⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36], 34, 7⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34], 25, 6⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25], 20, 5⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20], 17, 4⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17], 8, 3⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17, 8], 4, 2⟩]

theorem cyls_valid : ∀ c ∈ cyls, c.kk ≤ c.a ∧ 0 < c.a ∧ c.a ≤ 128 ∧ c.fx.length + c.kk = 31 ∧
    c.fx.Nodup ∧ ∀ f ∈ c.fx, c.a ≤ f ∧ f < 128 := by decide

/-- The fixed positions of a cylinder. -/
def Cyl.fixed (c : Cyl) : Finset (Fin 128) := univ.filter fun i => i.val ∈ c.fx

/-- The free positions of a cylinder. -/
def Cyl.free (c : Cyl) : Finset (Fin 128) := univ.filter fun i => i.val < c.a

/-- The expectation over the support of an L0 to L3 mask: the uniform law on the union of the
cylinders, which has `2^98` elements (`suppE_one`). -/
noncomputable def suppE (F : Finset (Fin 128) → ℝ) : ℝ :=
  (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum / 2 ^ 98

/-- The mask polynomial with support `A` and signs `e`. -/
def maskOf (A : Finset (Fin 128)) (e : Fin 128 → Bool) (i : Fin 128) : ℤ :=
  if i ∈ A then (if e i then 1 else -1) else 0

/-- The expectation over one L0 to L3 mask: a support from the cylinder law and independent
fair signs. -/
noncomputable def maskE (F : (Fin 128 → ℤ) → ℝ) : ℝ :=
  suppE fun A => (∑ e : Fin 128 → Bool, F (maskOf A e)) / 2 ^ 128

end TopRows

namespace ColexLaw

open TopRows AkitaOffset.C1

section Order

theorem fin_lower_iff {k : ℕ} (P : Finset (Fin k)) (hP : ∀ i ∈ P, ∀ j, j ≤ i → j ∈ P)
    (i : Fin k) : i ∈ P ↔ i.val < #P := by
  constructor
  · intro hi
    have h1 : Iic i ⊆ P := fun j hj => hP i hi j (mem_Iic.mp hj)
    have h2 := card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
  · intro hi
    by_contra hni
    have h1 : P ⊆ Iio i := fun j hj => mem_Iio.mpr (lt_of_not_ge fun hij => hni (hP j hj i hij))
    have h2 := card_le_card h1
    rw [Fin.card_Iio] at h2
    omega

variable {α : Type*} [LinearOrder α]

theorem filter_lt_eq_map (s : Finset α) {k : ℕ} (h : #s = k) (t : α) :
    s.filter (· < t) =
      (univ.filter fun j : Fin k => s.orderEmbOfFin h j < t).map (s.orderEmbOfFin h).toEmbedding := by
  conv_lhs => rw [← map_orderEmbOfFin_univ s h]
  rw [filter_map]
  rfl

/-- The elements of `s` below `t` are the first `#{x ∈ s | x < t}` elements of `s`. -/
theorem orderEmb_lt_iff (s : Finset α) {k : ℕ} (h : #s = k) (t : α) (i : Fin k) :
    s.orderEmbOfFin h i < t ↔ i.val < #(s.filter (· < t)) := by
  rw [filter_lt_eq_map s h t, card_map, ← fin_lower_iff _ _ i]
  · simp
  · intro a ha j hja
    rw [mem_filter] at ha ⊢
    exact ⟨mem_univ _, lt_of_le_of_lt ((s.orderEmbOfFin h).monotone hja) ha.2⟩

theorem sum_prefix {M : Type*} [AddCommMonoid M] (s : Finset α) {k : ℕ} (h : #s = k) (t : α)
    (G : α → M) (H : ℕ → M) (hH : ∀ i : Fin k, H i.val = G (s.orderEmbOfFin h i)) :
    ∑ r ∈ range #(s.filter (· < t)), H r = ∑ x ∈ s.filter (· < t), G x := by
  have hN : #(s.filter (· < t)) ≤ k := (card_filter_le _ _).trans h.le
  have key : ∑ x ∈ s.filter (· < t), G x =
      ∑ j : Fin k, if j.val < #(s.filter (· < t)) then H j.val else 0 := by
    conv_lhs => rw [filter_lt_eq_map s h t, sum_map, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [hH j]
    exact if_congr (orderEmb_lt_iff s h t j) rfl rfl
  rw [key, Fin.sum_univ_eq_sum_range (fun r => if r < #(s.filter (· < t)) then H r else 0) k,
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_range, mem_filter]
  omega

/-- The rank of the `j`-th smallest element. -/
theorem card_filter_lt_orderEmb (s : Finset α) {k : ℕ} (h : #s = k) (j : Fin k) :
    #(s.filter (· < s.orderEmbOfFin h j)) = j.val := by
  have h1 := orderEmb_lt_iff s h (s.orderEmbOfFin h j)
  have h3 := h1 j
  simp only [lt_self_iff_false, false_iff, not_lt] at h3
  by_contra hne
  have h4 : #(s.filter (· < s.orderEmbOfFin h j)) < j.val := lt_of_le_of_ne h3 hne
  have h5 := h1 ⟨#(s.filter (· < s.orderEmbOfFin h j)), h4.trans j.2⟩
  simp only [OrderEmbedding.lt_iff_lt, lt_self_iff_false, iff_false, not_lt] at h5
  exact absurd (Fin.le_def.mp h5) (not_le.mpr h4)

end Order

section Cylinders

variable {n : ℕ}

theorem card_split (S : Finset (Fin n)) (w : Fin n) (hw : w ∉ S) :
    S.filter (w < ·) ∪ S.filter (· < w) = S ∧ Disjoint (S.filter (w < ·)) (S.filter (· < w)) := by
  refine ⟨?_, disjoint_filter.mpr fun x _ h1 h2 => lt_asymm h1 h2⟩
  ext x
  simp only [mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases lt_trichotomy w x with h | h | h
    · exact Or.inl ⟨hx, h⟩
    · exact absurd (h ▸ hx) hw
    · exact Or.inr ⟨hx, h⟩

/-- **The cylinder decomposition of a colex initial segment.** The `m`-subsets below an `m`-set
`T` in the colexicographic order are a disjoint union of cylinders, one for each `w ∈ T`: the
sets that agree with `T` above `w`, omit `w`, and hold the right number of positions below `w`. -/
theorem sum_colex_lt {M : Type*} [AddCommMonoid M] (T : Finset (Fin n)) (m : ℕ) (hT : #T = m)
    (F : Finset (Fin n) → M) :
    ∑ S ∈ (powersetCard m univ).filter (fun S => toColex S < toColex T), F S =
      ∑ w ∈ T, ∑ A ∈ powersetCard (m - #(T.filter (w < ·))) (univ.filter (· < w)),
        F (T.filter (w < ·) ∪ A) := by
  set C : Fin n → Finset (Finset (Fin n)) := fun w =>
    (powersetCard m univ).filter fun S => w ∉ S ∧ S.filter (w < ·) = T.filter (w < ·) with hC
  have hmemC : ∀ w S, S ∈ C w ↔ #S = m ∧ w ∉ S ∧ S.filter (w < ·) = T.filter (w < ·) := by
    intro w S
    simp [hC, mem_powersetCard]
  have hinner : ∀ w ∈ T, ∑ A ∈ powersetCard (m - #(T.filter (w < ·))) (univ.filter (· < w)),
      F (T.filter (w < ·) ∪ A) = ∑ S ∈ C w, F S := by
    intro w _
    have hTf : #(T.filter (w < ·)) ≤ m := hT ▸ card_filter_le _ _
    symm
    refine sum_nbij' (fun S => S.filter (· < w)) (fun A => T.filter (w < ·) ∪ A) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨h1, h2, h3⟩ := (hmemC w S).mp hS
      obtain ⟨h4, h5⟩ := card_split S w h2
      rw [mem_powersetCard]
      refine ⟨fun x hx => by simpa using (mem_filter.mp hx).2, ?_⟩
      have h6 := card_union_of_disjoint h5
      rw [h4, h1, h3] at h6
      omega
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
      have hA' : ∀ x ∈ A, x < w := fun x hx => by simpa using h1 hx
      have hdis : Disjoint (T.filter (w < ·)) A :=
        disjoint_left.mpr fun x hx hxA => lt_asymm (mem_filter.mp hx).2 (hA' x hxA)
      refine (hmemC w _).mpr ⟨?_, ?_, ?_⟩
      · rw [card_union_of_disjoint hdis, h2]
        omega
      · rw [mem_union]
        rintro (h | h)
        · exact lt_irrefl _ (mem_filter.mp h).2
        · exact lt_irrefl _ (hA' w h)
      · ext x
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h
          · exact absurd hx (lt_asymm (hA' x h))
        · exact fun h => ⟨Or.inl h, h.2⟩
    · intro S hS
      obtain ⟨-, h2, h3⟩ := (hmemC w S).mp hS
      rw [← h3]
      exact (card_split S w h2).1
    · intro A hA
      obtain ⟨h1, -⟩ := mem_powersetCard.mp hA
      have hA' : ∀ x ∈ A, x < w := fun x hx => by simpa using h1 hx
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (lt_asymm h.2)
        · exact h
      · exact fun h => ⟨Or.inr h, hA' x h⟩
    · intro S hS
      obtain ⟨-, h2, h3⟩ := (hmemC w S).mp hS
      rw [← h3, (card_split S w h2).1]
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint C := by
    have aux : ∀ w w' S, w' ∈ T → w < w' → S ∈ C w → S ∈ C w' → False := by
      intro w w' S hw' hlt h1 h2
      obtain ⟨-, -, h3⟩ := (hmemC w S).mp h1
      obtain ⟨-, h4, -⟩ := (hmemC w' S).mp h2
      have h5 : w' ∈ S.filter (w < ·) := h3 ▸ mem_filter.mpr ⟨hw', hlt⟩
      exact h4 (mem_filter.mp h5).1
    intro w hw w' hw' hne
    rw [Function.onFun, disjoint_left]
    intro S h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux w w' S hw' h h1 h2
    · exact aux w' w S hw h h2 h1
  rw [sum_congr rfl hinner, ← sum_biUnion hdisj]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_powersetCard, mem_biUnion, hmemC, Colex.lt_iff_exists_filter_lt,
    mem_sdiff, subset_univ, true_and]
  constructor
  · rintro ⟨h1, w, ⟨hw, hwS⟩, h2⟩
    exact ⟨w, hw, h1, hwS, h2⟩
  · rintro ⟨w, hw, h1, hwS, h2⟩
    exact ⟨h1, w, ⟨hw, hwS⟩, h2⟩

theorem card_colexSets (n m : ℕ) : #(colexSets n m) = n.choose m := by
  simp [colexSets]

theorem colexSet_eq {m : ℕ} (i : Fin #(colexSets n m)) :
    colexSet n m i.val = ofColex ((colexSets n m).orderEmbOfFin rfl i) := by
  simp only [colexSet, i.2, ↓reduceDIte]

theorem colexSets_filter (T : Finset (Fin n)) (m : ℕ) :
    (colexSets n m).filter (· < toColex T) =
      ((powersetCard m univ).filter fun S => toColex S < toColex T).map toColex.toEmbedding := by
  unfold colexSets
  rw [filter_map]
  rfl

/-- **The first ranks are the sets below the threshold.** If `N` sets of size `m` are below `T`
in colex order, then the subsets of ranks `0, …, N − 1` are exactly those sets. -/
theorem sum_colexSet_prefix {M : Type*} [AddCommMonoid M] (T : Finset (Fin n)) (m : ℕ)
    (F : Finset (Fin n) → M) :
    ∑ r ∈ range #((powersetCard m univ).filter fun S => toColex S < toColex T),
        F (colexSet n m r) =
      ∑ S ∈ (powersetCard m univ).filter (fun S => toColex S < toColex T), F S := by
  have h := sum_prefix (colexSets n m) rfl (toColex T) (fun x => F (ofColex x))
    (fun r => F (colexSet n m r)) (fun i => by rw [colexSet_eq])
  rw [colexSets_filter, card_map, sum_map] at h
  exact h

theorem prefix_le_card (T : Finset (Fin n)) (m : ℕ) :
    #((powersetCard m univ).filter fun S => toColex S < toColex T) ≤ #(colexSets n m) := by
  rw [← card_map toColex.toEmbedding, ← colexSets_filter]
  exact card_filter_le _ _

theorem card_colexSet {m r : ℕ} (hr : r < #(colexSets n m)) : #(colexSet n m r) = m := by
  have h := colexSet_eq (n := n) (m := m) ⟨r, hr⟩
  have h2 := (colexSets n m).orderEmbOfFin_mem rfl ⟨r, hr⟩
  obtain ⟨S, hS, hS2⟩ := mem_map.mp
    (show _ ∈ map toColex.toEmbedding (powersetCard m univ) from h2)
  rw [h]
  rw [← hS2]
  exact (mem_powersetCard.mp hS).2

theorem colexSet_injOn (n m : ℕ) :
    Set.InjOn (colexSet n m) {r | r < #(colexSets n m)} := by
  intro r hr r' hr' h
  rw [colexSet_eq ⟨r, hr⟩, colexSet_eq ⟨r', hr'⟩] at h
  have := (colexSets n m).orderEmbOfFin rfl |>.injective (ofColex.injective h)
  exact congrArg Fin.val this

end Cylinders

section First

/-- The threshold set: the support of colex rank `2^98`, largest position first. Its first 30
entries are the free ranges `a` of the cylinders `cyls`. -/
def thr : List (Fin 128) := [126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64,
  54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17, 8, 4, 0]

theorem thr_eq : thr = cyls.map (fun c => Fin.ofNat 128 c.a) ++ [0] := by decide

theorem thr_nodup : thr.Nodup := by decide

theorem card_thr : #thr.toFinset = 31 := by
  rw [List.toFinset_card_of_nodup thr_nodup]
  rfl

theorem cyls_a_lt : ∀ c ∈ cyls, c.a < 128 := by decide

theorem cyls_fixed : ∀ c ∈ cyls, ∀ i : Fin 128, (i ∈ thr ∧ c.a < i.val) ↔ i.val ∈ c.fx := by
  decide +kernel

theorem cyls_card_fixed : ∀ c ∈ cyls, #c.fixed + c.kk = 31 := by decide +kernel

theorem thr_above_zero : #(thr.toFinset.filter ((0 : Fin 128) < ·)) = 30 := by decide +kernel

/-- The cylinders of the threshold set `thr` are the cylinders `cyls`. -/
theorem thr_sum {M : Type*} [AddCommMonoid M] (F : Finset (Fin 128) → M) :
    ∑ w ∈ thr.toFinset, ∑ A ∈ powersetCard (31 - #(thr.toFinset.filter (w < ·)))
        (univ.filter (· < w)), F (thr.toFinset.filter (w < ·) ∪ A) =
      (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum := by
  rw [List.sum_toFinset _ thr_nodup, thr_eq, List.map_append, List.sum_append, List.map_map,
    ← thr_eq]
  have hzero : (univ.filter (· < (0 : Fin 128))) = ∅ := by
    ext x
    simp
  have hlast : ([(0 : Fin 128)].map fun w => ∑ A ∈ powersetCard
      (31 - #(thr.toFinset.filter (w < ·))) (univ.filter (· < w)),
      F (thr.toFinset.filter (w < ·) ∪ A)).sum = 0 := by
    rw [List.map_singleton, List.sum_singleton, thr_above_zero, hzero]
    rfl
  rw [hlast, add_zero]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hval : (Fin.ofNat 128 c.a).val = c.a := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (cyls_a_lt c hc)
  have hfix : thr.toFinset.filter (Fin.ofNat 128 c.a < ·) = c.fixed := by
    ext i
    rw [mem_filter, List.mem_toFinset, Fin.lt_def, hval, cyls_fixed c hc i]
    simp [Cyl.fixed]
  have hfree : univ.filter (· < Fin.ofNat 128 c.a) = c.free := by
    ext i
    unfold Cyl.free
    rw [mem_filter, mem_filter, Fin.lt_def, hval]
  have hk : 31 - #c.fixed = c.kk := by
    have := cyls_card_fixed c hc
    omega
  simp only [Function.comp_apply]
  rw [hfix, hfree, hk]

theorem card_free : ∀ c ∈ cyls, #c.free = c.a := by
  intro c hc
  have h : c.free = Iio (⟨c.a, cyls_a_lt c hc⟩ : Fin 128) := by
    ext i
    simp [Cyl.free, Fin.lt_def]
  exact (congrArg card h).trans (Fin.card_Iio _)

/-- The cylinder sizes: `Σ C(a, kk) = 2^98`. -/
theorem cyls_total : (cyls.map fun c => c.a.choose c.kk).sum = 2 ^ 98 := by
  have h : (cyls.map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum = 2 ^ 98 := by
    decide +kernel
  rw [← h]
  exact congrArg List.sum
    (List.map_congr_left fun c _ => Nat.choose_eq_descFactorial_div_factorial _ _)

/-- Exactly `2^98` supports of weight 31 are below the threshold set. -/
theorem card_below_thr :
    #((powersetCard 31 (univ : Finset (Fin 128))).filter
      fun S => toColex S < toColex thr.toFinset) = 2 ^ 98 := by
  rw [card_eq_sum_ones, sum_colex_lt thr.toFinset 31 card_thr, thr_sum fun _ => 1, ← cyls_total]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  rw [← card_eq_sum_ones, card_powersetCard, card_free c hc]

/-- **`range.md` H2, the support law.** The supports of the first `2^98` colexicographic ranks of
the 31-subsets of 128 positions, each counted once, are the supports of the 30 cylinders `cyls`:
the fixed positions of a cylinder and a `kk`-subset of its free positions. -/
theorem colex_first_ranks {M : Type*} [AddCommMonoid M] (F : Finset (Fin 128) → M) :
    ∑ r ∈ range (2 ^ 98), F (colexSet 128 31 r) =
      (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum := by
  rw [← thr_sum, ← sum_colex_lt thr.toFinset 31 card_thr, ← sum_colexSet_prefix, card_below_thr]

/-- The uniform law on the first `2^98` ranks is the support law `TopRows.suppE`. -/
theorem colex_first_ranks_suppE (F : Finset (Fin 128) → ℝ) :
    (∑ r ∈ range (2 ^ 98), F (colexSet 128 31 r)) / 2 ^ 98 = suppE F := by
  rw [colex_first_ranks]
  rfl

/-- Every 98-bit rank is the rank of a support. -/
theorem rank_lt (r : ℕ) (hr : r < 2 ^ 98) : r < #(colexSets 128 31) :=
  hr.trans_le (card_below_thr ▸ prefix_le_card thr.toFinset 31)

/-- The supports of distinct ranks below `2^98` are distinct. -/
theorem colexSet_injOn_first : Set.InjOn (colexSet 128 31) {r | r < 2 ^ 98} :=
  (colexSet_injOn 128 31).mono fun r hr => rank_lt r hr

/-- The cylinders are pairwise disjoint and each lists a support once: a set is
`c.fixed ∪ A` for at most one cylinder `c` and one `A`. -/
theorem cyl_multiplicity_le_one (S : Finset (Fin 128)) :
    (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, if c.fixed ∪ A = S then 1 else 0).sum
      ≤ 1 := by
  rw [← colex_first_ranks fun B => if B = S then 1 else 0, ← card_filter, card_le_one]
  intro a ha b hb
  rw [mem_filter, mem_range] at ha hb
  exact colexSet_injOn_first ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- A set is the support of a rank below `2^98` exactly when it lies in a cylinder. -/
theorem mem_first_ranks_iff (S : Finset (Fin 128)) :
    (∃ r < 2 ^ 98, colexSet 128 31 r = S) ↔
      ∃ c ∈ cyls, ∃ A ∈ c.free.powersetCard c.kk, c.fixed ∪ A = S := by
  have h := colex_first_ranks fun B => if B = S then 1 else 0
  constructor
  · rintro ⟨r, hr, hS⟩
    by_contra hne
    have h0 : (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if c.fixed ∪ A = S then 1 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact sum_eq_zero fun A hA => by
        have hAS : ¬ c.fixed ∪ A = S := fun hAS => hne ⟨c, hc, A, hA, hAS⟩
        simp [hAS]
    rw [h0, ← card_filter, card_eq_zero] at h
    exact notMem_empty r (h ▸ mem_filter.mpr ⟨mem_range.mpr hr, hS⟩)
  · rintro ⟨c, hc, A, hA, hS⟩
    by_contra hne
    have h0 : ∑ r ∈ range (2 ^ 98), (if colexSet 128 31 r = S then 1 else 0) = 0 :=
      sum_eq_zero fun r hr => by
        have hrS : ¬ colexSet 128 31 r = S := fun hrS => hne ⟨r, mem_range.mp hr, hrS⟩
        simp [hrS]
    rw [h0] at h
    have h1 := List.sum_eq_zero_iff.mp h.symm _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have h2 := (sum_eq_zero_iff.mp h1) A hA
    simp [hS] at h2

end First

section Signs

/-- Bit 1 is the sign `-1` (`signedMask`), which `maskOf` writes as `false`. -/
def bitSign : Fin 2 ≃ Bool where
  toFun x := decide (x = 0)
  invFun b := if b then 0 else 1
  left_inv := by decide
  right_inv := by decide

theorem testBit_digits {k : ℕ} (d : Fin k → Fin 2) (j : Fin k) :
    (finFunctionFinEquiv d).val.testBit j.val = decide (d j = 1) := by
  have h1 : (finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j = d j := by
    rw [Equiv.symm_apply_apply]
  have h2 : ((finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j).val =
      (finFunctionFinEquiv d).val / 2 ^ j.val % 2 := rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h2, h1]
  exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; rfl)

/-- A mask with support `A` whose signs are indexed by the positions of `A`. -/
def maskOn (A : Finset (Fin 128)) (σ : A → Bool) (i : Fin 128) : ℤ :=
  if h : i ∈ A then (if σ ⟨i, h⟩ then 1 else -1) else 0

theorem signedMask_digits (A : Finset (Fin 128)) (d : Fin #A → Fin 2) :
    signedMask A (finFunctionFinEquiv d).val =
      maskOn A (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign d) := by
  funext i
  unfold signedMask maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    obtain ⟨j, hj⟩ := (A.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    have hij : i = A.orderEmbOfFin rfl j := by
      rw [← coe_orderIsoOfFin_apply, hj]
    have hsymm : (A.orderIsoOfFin rfl).toEquiv.symm ⟨i, hi⟩ = j := by
      rw [← hj]
      exact (A.orderIsoOfFin rfl).symm_apply_apply j
    have hrank : #(A.filter (· < i)) = j.val := by
      rw [hij]
      exact card_filter_lt_orderEmb A rfl j
    rw [hrank, testBit_digits, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
      hsymm]
    rcases Fin.exists_fin_two.mp ⟨d j, rfl⟩ with h | h <;> rw [h] <;> rfl
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

theorem maskOf_eq_maskOn (A : Finset (Fin 128)) (e : Fin 128 → Bool) :
    maskOf A e = maskOn A fun a => e a.val := by
  funext i
  unfold maskOf maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

/-- **`range.md` H1, fair signs.** For a support `A`, the masks `signedMask A s` over all sign
words `s < 2^#A` are the masks `maskOf A e` over all sign patterns `e`, each obtained from
`2^(128 − #A)` patterns. So uniform sign bits give independent fair signs on the support. -/
theorem signs_fair (A : Finset (Fin 128)) (F : (Fin 128 → ℤ) → ℝ) :
    ∑ e : Fin 128 → Bool, F (maskOf A e) =
      2 ^ (128 - #A) * ∑ s ∈ range (2 ^ #A), F (signedMask A s) := by
  have h1 : ∑ s ∈ range (2 ^ #A), F (signedMask A s) = ∑ σ : A → Bool, F (maskOn A σ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => F (signedMask A s)) (2 ^ #A),
      ← Equiv.sum_comp finFunctionFinEquiv,
      ← Equiv.sum_comp (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign)]
    exact sum_congr rfl fun d _ => by rw [signedMask_digits]
  have h2 : ∑ e : Fin 128 → Bool, F (maskOf A e) =
      ∑ p : (A → Bool) × ({x // x ∉ A} → Bool), F (maskOn A p.1) := by
    rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Bool)]
    exact sum_congr rfl fun e _ => by rw [maskOf_eq_maskOn]; rfl
  have h3 : Fintype.card ({x // x ∉ A} → Bool) = 2 ^ (128 - #A) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [h2, Fintype.sum_prod_type, h1, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [sum_const, card_univ, h3, nsmul_eq_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem sum_div_mod {M : Type*} [AddCommMonoid M] (a b : ℕ) (hb : 0 < b) (G : ℕ → ℕ → M) :
    ∑ c ∈ range (a * b), G (c / b) (c % b) = ∑ r ∈ range a, ∑ s ∈ range b, G r s := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 * b + p.2) (fun c => (c / b, c % b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    rw [mem_range]
    calc r * b + s < r * b + b := by omega
      _ = (r + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h.1
  · intro c hc
    rw [mem_range] at hc
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hb⟩
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]
  · intro c _
    exact Nat.div_add_mod' c b
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]

/-- Every 129-bit candidate decodes: its rank is the rank of a support. -/
theorem mask31_inRange (c : Fin (2 ^ 129)) : inRange31 c.val :=
  rank_lt _ (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.2 (by norm_num)))

/-- **`range.md` H1 and H2 for the model.** The mask `mask31` of a uniform 129-bit candidate
(the L1, L2 and L3 challenge answer of `Model.lean`) has the law `TopRows.maskE`: a support
uniform on the union of the cylinders `cyls` and independent fair signs. -/
theorem mask31_law (F : (Fin 128 → ℤ) → ℝ) :
    (∑ c : Fin (2 ^ 129), F (mask31 c.val)) / 2 ^ 129 = maskE F := by
  have hrow : ∀ r ∈ range (2 ^ 98), ∑ s ∈ range (2 ^ 31), F (signedMask (colexSet 128 31 r) s) =
      2 ^ 31 * ((∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e)) / 2 ^ 128) := by
    intro r hr
    have hcard : #(colexSet 128 31 r) = 31 := card_colexSet (rank_lt r (mem_range.mp hr))
    rw [signs_fair, hcard]
    norm_num
    ring
  rw [Fin.sum_univ_eq_sum_range (fun c => F (mask31 c)) (2 ^ 129)]
  unfold mask31
  rw [show (2 : ℕ) ^ 129 = 2 ^ 98 * 2 ^ 31 by norm_num,
    sum_div_mod (2 ^ 98) (2 ^ 31) (by positivity)
      (fun r s => F (signedMask (colexSet 128 31 r) s)),
    sum_congr rfl hrow, ← mul_sum,
    colex_first_ranks fun B => (∑ e : Fin 128 → Bool, F (maskOf B e)) / 2 ^ 128,
    show (2 : ℝ) ^ 129 = 2 ^ 31 * 2 ^ 98 by norm_num, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Independent rows: for a product of functions of the masks of independent uniform candidates,
the expectation is the product of the `maskE` expectations. -/
theorem mask31_rows_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → (Fin 128 → ℤ) → ℝ) :
    (∑ a : ι → Fin (2 ^ 129), ∏ r, f r (mask31 (a r).val)) / (2 ^ 129) ^ Fintype.card ι =
      ∏ r, maskE (f r) := by
  simp_rw [← mask31_law]
  rw [prod_div_distrib, prod_const, card_univ, prod_univ_sum, Fintype.piFinset_univ]

end Signs

section Counts

/-- The binomial coefficient in a form the kernel evaluates quickly. -/
def chooseD (a k : ℕ) : ℕ := a.descFactorial k / k.factorial

theorem chooseD_eq (a k : ℕ) : chooseD a k = a.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial a k).symm

/-- The number of ranks below `2^98` whose support holds position `k` (`budget.PI` times `2^98`):
all of a cylinder that fixes `k`, and `C(a − 1, kk − 1)` of a cylinder with `k` free. -/
def inclCount (k : ℕ) : ℕ :=
  (cyls.map fun c => (if k ∈ c.fx then chooseD c.a c.kk else 0) +
    (if k < c.a then chooseD (c.a - 1) (c.kk - 1) else 0)).sum

theorem card_powersetCard_mem {α : Type*} [DecidableEq α] (s : Finset α) (k : α) (hk : k ∈ s)
    (m : ℕ) : #((powersetCard (m + 1) s).filter fun A => k ∈ A) = (#s - 1).choose m := by
  have hni : k ∉ s.erase k := notMem_erase k s
  conv_lhs => rw [← insert_erase hk, powersetCard_succ_insert hni, filter_union]
  have h1 : (powersetCard (m + 1) (s.erase k)).filter (fun A => k ∈ A) = ∅ :=
    filter_eq_empty_iff.mpr fun A hA hkA => hni ((mem_powersetCard.mp hA).1 hkA)
  have h2 : ((powersetCard m (s.erase k)).image (insert k)).filter (fun A => k ∈ A) =
      (powersetCard m (s.erase k)).image (insert k) :=
    filter_true_of_mem fun A hA => by
      obtain ⟨B, -, rfl⟩ := mem_image.mp hA
      exact mem_insert_self k B
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem hk]
  intro A hA B hB hAB
  have hA' : k ∉ A := fun h => hni ((mem_powersetCard.mp hA).1 h)
  have hB' : k ∉ B := fun h => hni ((mem_powersetCard.mp hB).1 h)
  have hAB' : insert k A = insert k B := hAB
  rw [← erase_insert hA', ← erase_insert hB', hAB']

theorem cyls_kk_pos : ∀ c ∈ cyls, 1 ≤ c.kk := by decide

/-- **The inclusion counts.** Position `k` lies in the support of exactly `inclCount k` of the
first `2^98` ranks, so `π_k = inclCount k / 2^98`. -/
theorem incl_count (k : Fin 128) :
    ∑ r ∈ range (2 ^ 98), (if k ∈ colexSet 128 31 r then 1 else 0) = inclCount k.val := by
  rw [colex_first_ranks fun S => if k ∈ S then 1 else 0]
  unfold inclCount
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, -, -, -, -, h4⟩ := cyls_valid c hc
  have hfree := card_free c hc
  by_cases hfx : k.val ∈ c.fx
  · have hk : k ∈ c.fixed := by simp [Cyl.fixed, hfx]
    have hlt : ¬ k.val < c.a := not_lt.mpr (h4 _ hfx).1
    simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, true_or, sum_const, smul_eq_mul,
      mul_one, card_powersetCard, hfree, chooseD_eq]
  · have hk : k ∉ c.fixed := by simp [Cyl.fixed, hfx]
    by_cases hlt : k.val < c.a
    · have hkf : k ∈ c.free := by simp [Cyl.free, hlt]
      obtain ⟨m, hm⟩ : ∃ m, c.kk = m + 1 := ⟨c.kk - 1, by have := cyls_kk_pos c hc; omega⟩
      simp only [hfx, hlt, ↓reduceIte, zero_add, mem_union, hk, false_or, chooseD_eq]
      rw [← card_filter, hm, card_powersetCard_mem _ k hkf, hfree, Nat.add_sub_cancel]
    · have hkf : ∀ A ∈ c.free.powersetCard c.kk, k ∉ A := fun A hA hkA => by
        have := (mem_powersetCard.mp hA).1 hkA
        simp [Cyl.free] at this
        exact hlt this
      simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, false_or]
      exact sum_eq_zero fun A hA => by simp [hkf A hA]

/-- The inclusion probability of position `k` under the support law `TopRows.suppE`. -/
theorem suppE_mem (k : Fin 128) :
    suppE (fun S => if k ∈ S then 1 else 0) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← colex_first_ranks_suppE, ← incl_count k]
  push_cast
  rfl

/-- The values of `inclCount` at positions 0 to 127, written by `colex/numbers.py`. -/
def inclTab : List ℕ := [
  77919807135636095291163848814, 77919807135636095291163848814, 77919807135636095291163848814,
  77919807135636095291163848814, 77919807135636095291163848811, 77919807135636095291163848811,
  77919807135636095291163848811, 77919807135636095291163848811, 77919807135636095291163848796,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848790,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848790,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848292,
  77919807135636095291163848230, 77919807135636095291163848230, 77919807135636095291163846796,
  77919807135636095291163844354, 77919807135636095291163844354, 77919807135636095291163844354,
  77919807135636095291163844354, 77919807135636095291163819796, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291163801850, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291163801850, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291162889328, 77919807135636095291162694282,
  77919807135636095291161544424, 77919807135636095291155969762, 77919807135636095291155969762,
  77919807135636095291155969762, 77919807135636095291155969762, 77919807135636095291114900079,
  77919807135636095291079065077, 77919807135636095291079065077, 77919807135636095290901321649,
  77919807135636095290901321649, 77919807135636095288033886304, 77919807135636095288033886304,
  77919807135636095288033886304, 77919807135636095278456717191, 77919807135636095265438685936,
  77919807135636095249320800927, 77919807135636095144039034836, 77919807135636095090567411027,
  77919807135636095090567411027, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135635981613160796252, 77919807135635969973311301141,
  77919807135635969973311301141, 77919807135635969973311301141, 77919807135635969973311301141,
  77919807135635969973311301141, 77919807135635969973311301141, 77919807135633990050217541612,
  77919807135633990050217541612, 77919807135623131860989571061, 77919807135620430457203350668,
  77919807135568140178209796677, 77919807135568140178209796677, 77919807135452147638471259132,
  77919807135185679226545952277, 77919807135185679226545952277, 77919807134273135195717929332,
  77919807134273135195717929332, 77919807122433288856423466337, 77919807122433288856423466337,
  77919807122433288856423466337, 77919807077766834157709759412, 77919807028737298530209306817,
  77919807028737298530209306817, 77919807028737298530209306817, 77919807028737298530209306817,
  77919807028737298530209306817, 77919805848266288637507758412, 77919805848266288637507758412,
  77919799478180689219198977192, 77919799478180689219198977192, 77919799478180689219198977192,
  77919799478180689219198977192, 77919799478180689219198977192, 77919799478180689219198977192,
  77919799478180689219198977192, 77919645946034844698329076652, 77919617588728398966358215564,
  77919617588728398966358215564, 77919617588728398966358215564, 77918654194728679731199373640,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77840591801262951076360313912, 77833349131482328160154845600, 77833349131482328160154845600,
  77833349131482328160154845600, 77833349131482328160154845600, 77833349131482328160154845600,
  77833349131482328160154845600, 76420984463658869916782064728, 76420984463658869916782064728,
  68709433170709712286699239600, 68709433170709712286699239600, 68709433170709712286699239600,
  37642050718043681079849859744, 0]
theorem inclTab_eq : (List.range 128).map inclCount = inclTab := by decide +kernel

theorem inclCount_tab (x : ℕ) (hx : x < 128) : inclCount x = inclTab.getD x 0 := by
  rw [← inclTab_eq]
  simp [hx]

theorem inclCount_shift (i j : Fin 128) :
    inclCount ((j.val + 128 - i.val) % 128) = inclTab.getD ((j.val + 128 - i.val) % 128) 0 :=
  inclCount_tab _ (Nat.mod_lt _ (by norm_num))

/-- `Σ_k π_k = 31`. -/
theorem sum_incl : ∑ k : Fin 128, inclCount k.val = 31 * 2 ^ 98 := by
  have h : ∑ k : Fin 128, inclTab.getD k.val 0 = 31 * 2 ^ 98 := by decide +kernel
  rw [← h]
  exact sum_congr rfl fun k _ => inclCount_tab k.val k.2

/-- `π_k` in the form of `budget.PI`: the cylinder weights `C(a, kk) / 2^98` times 1 on a fixed
position and `kk / a` on a free one. -/
theorem incl_eq_budget (k : ℕ) :
    (inclCount k : ℚ) / 2 ^ 98 =
      (cyls.map fun c => (c.a.choose c.kk : ℚ) / 2 ^ 98 *
        ((if k ∈ c.fx then 1 else 0) + (if k < c.a then (c.kk : ℚ) / c.a else 0))).sum := by
  have hdiv : ∀ (l : List Cyl) (f : Cyl → ℚ) (d : ℚ),
      (l.map f).sum / d = (l.map fun x => f x / d).sum := by
    intro l f d
    induction l with
    | nil => simp
    | cons x l ih => simp [add_div, ih]
  unfold inclCount
  rw [Nat.cast_list_sum, List.map_map, hdiv]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, h2, -⟩ := cyls_valid c hc
  have h1 := cyls_kk_pos c hc
  have hch : ((c.a - 1).choose (c.kk - 1) : ℚ) = (c.a.choose c.kk : ℚ) * c.kk / c.a := by
    have h := Nat.add_one_mul_choose_eq (c.a - 1) (c.kk - 1)
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel h1] at h
    have ha : (c.a : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [eq_div_iff ha]
    exact_mod_cast (by rw [mul_comm]; exact h)
  simp only [Function.comp_apply, chooseD_eq]
  push_cast
  rw [hch]
  split_ifs <;> ring

/-- `W* = max_i Σ_j w_j π_{j−i} ≤ 54.407603` (`budget.WSTAR`), with the logical weights `wLog`. -/
theorem wstar_le (i : Fin 128) :
    (∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ)) * 10 ^ 6 ≤
      54407603 * 2 ^ 98 := by
  have h : ∀ i : Fin 128,
      (∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ)) * 10 ^ 6 ≤
        54407603 * 2 ^ 98 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h i

/-- The maximum is attained at shift 1: `W* = 17242457540321941940625981548854 / 2^98`. -/
theorem wstar_attained :
    ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - (1 : Fin 128).val) % 128) : ℤ) =
      17242457540321941940625981548854 ∧
    ∀ i : Fin 128, ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ) ≤
      17242457540321941940625981548854 := by
  have h : ∑ j : Fin 128,
        wLog j.val * (inclTab.getD ((j.val + 128 - (1 : Fin 128).val) % 128) 0 : ℤ) =
        17242457540321941940625981548854 ∧
      ∀ i : Fin 128,
        ∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ) ≤
          17242457540321941940625981548854 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h

theorem scaled_sum_le (w : Fin 128 → ℤ) (g : Fin 128 → ℕ)
    (h : (∑ j : Fin 128, w j * (g j : ℤ)) * 10 ^ 6 ≤ 54407603 * 2 ^ 98) :
    ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) ≤ 54.407603 := by
  have hR : ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) * 10 ^ 6 ≤ 54407603 * 2 ^ 98 := by
    exact_mod_cast h
  have e : ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) =
      ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) / 2 ^ 98 := by
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [e, div_le_iff₀ (by positivity)]
  norm_num at hR ⊢
  linarith

/-- `W* ≤ 54.407603` over the reals, with `π_k = inclCount k / 2^98`. -/
theorem wstar_real (i : Fin 128) :
    ∑ j : Fin 128, (wLog j.val : ℝ) * ((inclCount ((j.val + 128 - i.val) % 128) : ℝ) / 2 ^ 98) ≤
      54.407603 :=
  scaled_sum_le (fun j => wLog j.val) (fun j => inclCount ((j.val + 128 - i.val) % 128))
    (wstar_le i)

/-- The 56 largest `π_k`: with the 56th largest count as threshold, `56 τ + Σ_k (count_k − τ)⁺`
is their sum, and `30 · 256` times it is at most `105,744.44 · 2^98`. -/
theorem top56_nat :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by
  have h : 30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by decide +kernel
  have e : ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) =
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036) :=
    sum_congr rfl fun k _ => by rw [inclCount_tab k.val k.2]
  rw [e]
  exact h

/-- **The second moment of a top coefficient** (`completeness.md` Lemma 7.3, step 2). For squared
cell entries `x_k ∈ [0, 256]` of total at most `56 · 256`, thirty rows give
`30 · Σ_k π_k x_k ≤ 105,744.44`. -/
theorem top_energy_le (x : Fin 128 → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 256)
    (hs : ∑ k, x k ≤ 56 * 256) :
    30 * ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k ≤ 105744.44 := by
  have hk : ∀ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * x k +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256 := by
    intro k
    have h2 : (inclCount k.val : ℝ) ≤ (77919807135636092105045571036 : ℝ) +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) := by
      exact_mod_cast (le_add_tsub : inclCount k.val ≤ 77919807135636092105045571036 +
        (inclCount k.val - 77919807135636092105045571036))
    calc (inclCount k.val : ℝ) * x k
        ≤ ((77919807135636092105045571036 : ℝ) +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ)) * x k :=
          mul_le_mul_of_nonneg_right h2 (h0 k)
      _ = (77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * x k := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h1 k)
            (Nat.cast_nonneg (α := ℝ) (inclCount k.val - 77919807135636092105045571036))
          linarith
  have hsum : ∑ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * (56 * 256) + 256 *
        ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
    calc ∑ k : Fin 128, (inclCount k.val : ℝ) * x k
        ≤ ∑ k : Fin 128, ((77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256) :=
          sum_le_sum fun k _ => hk k
      _ = (77919807135636092105045571036 : ℝ) * ∑ k, x k + 256 *
            ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs
            (by positivity : (0 : ℝ) ≤ 77919807135636092105045571036)
          linarith
  have hR : (30 * 256 * (56 * 77919807135636092105045571036 +
      ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ)) * 100 : ℝ) ≤
      10574444 * 2 ^ 98 := by exact_mod_cast top56_nat
  have e : ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k =
      (∑ k : Fin 128, (inclCount k.val : ℝ) * x k) / 2 ^ 98 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  revert hsum hR
  generalize ∑ k : Fin 128, (inclCount k.val : ℝ) * x k = S
  generalize ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) = E
  intro hsum hR
  norm_num at hR ⊢
  linarith

/-- The second moment of a mask coefficient is its inclusion probability. -/
theorem maskE_sq (k : Fin 128) :
    maskE (fun c => ((c k : ℤ) : ℝ) ^ 2) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← suppE_mem]
  unfold maskE
  refine congrArg suppE (funext fun A => ?_)
  by_cases hk : k ∈ A
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 1 := by
      intro e
      cases he : e k <;> simp [maskOf, hk, he]
    rw [sum_congr rfl fun e _ => h e]
    simp only [hk, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity)
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 0 := by
      intro e
      simp [maskOf, hk]
    rw [sum_congr rfl fun e _ => h e]
    simp [hk]

/-- Fair signs: distinct mask coefficients are uncorrelated. -/
theorem maskE_cross (k l : Fin 128) (hkl : k ≠ l) :
    maskE (fun c => ((c k : ℤ) : ℝ) * ((c l : ℤ) : ℝ)) = 0 := by
  have hflip : Function.Involutive fun e : Fin 128 → Bool => Function.update e k (!e k) := by
    intro e
    funext i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hzero : ∀ A : Finset (Fin 128),
      ∑ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ) = 0 := by
    intro A
    have h1 := hflip.bijective.sum_comp fun e : Fin 128 → Bool =>
      ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)
    have h2 : ∀ e : Fin 128 → Bool,
        ((maskOf A (Function.update e k (!e k)) k : ℤ) : ℝ) *
            ((maskOf A (Function.update e k (!e k)) l : ℤ) : ℝ) =
          -(((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)) := by
      intro e
      have hl : maskOf A (Function.update e k (!e k)) l = maskOf A e l := by
        simp [maskOf, Function.update_of_ne hkl.symm]
      have hk : maskOf A (Function.update e k (!e k)) k = -maskOf A e k := by
        by_cases hA : k ∈ A
        · cases he : e k <;> simp [maskOf, hA, he]
        · simp [maskOf, hA]
      rw [hl, hk]
      push_cast
      ring
    rw [sum_congr rfl fun e _ => h2 e, sum_neg_distrib] at h1
    linarith
  unfold maskE suppE
  simp [hzero]

end Counts

end ColexLaw


/-! ## The L3 fold as a matrix, and the mask-by-mask facts of Step 5

`negMul c (pack l) k = Σ_j Lm c k j · l_j`. For a mask `c` with 31 entries `±1`:
`tr(LᵀWL) = 31 · 392` (Step 5a), `‖LᵀW^{1/2}‖²_op ≤ 4 · 31²` (Step 5c) and the two pointwise
bounds behind `E‖K_r‖_F²` (Step 5b). -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1

/-- `k − p` in `ℤ/128`. -/
def sub (k p : Fin 128) : Fin 128 := ⟨(k.val + 128 - p.val) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- `p + 64` in `ℤ/128`. -/
def add64 (p : Fin 128) : Fin 128 := ⟨(p.val + 64) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- The sign of `X^p · X^(k−p)` in `ℤ[X]/(X^128 + 1)`. -/
def sg (k p : Fin 128) : ℤ := if p.val ≤ k.val then 1 else -1

theorem sg_sq (k p : Fin 128) : sg k p * sg k p = 1 := by
  unfold sg
  split_ifs <;> norm_num

theorem sub_sub (k p : Fin 128) : sub k (sub k p) = p := by
  have hk := k.isLt
  have hp := p.isLt
  apply Fin.ext
  simp only [sub]
  omega

theorem sub_left_inj (k : Fin 128) {p p' : Fin 128} (h : sub k p = sub k p') : p = p' := by
  rw [← sub_sub k p, h, sub_sub]

theorem sub_right_inj (p : Fin 128) : Function.Injective fun k => sub k p := by
  intro k k' h
  have hk := k.isLt
  have hk' := k'.isLt
  have hp := p.isLt
  have h2 := congrArg Fin.val h
  simp only [sub] at h2
  apply Fin.ext
  omega

theorem sub_ne {k k' : Fin 128} (h : k ≠ k') (p : Fin 128) : sub k p ≠ sub k' p :=
  fun e => h (sub_right_inj p e)

theorem sum_sub_left {M : Type*} [AddCommMonoid M] (k : Fin 128) (F : Fin 128 → M) :
    ∑ p, F (sub k p) = ∑ i, F i :=
  (Function.Involutive.bijective (sub_sub k)).sum_comp F

theorem sum_sub_right {M : Type*} [AddCommMonoid M] (p : Fin 128) (F : Fin 128 → M) :
    ∑ k, F (sub k p) = ∑ i, F i :=
  (Finite.injective_iff_bijective.1 (sub_right_inj p)).sum_comp F

theorem add64_add64 (p : Fin 128) : add64 (add64 p) = p := by
  have hp := p.isLt
  apply Fin.ext
  simp only [add64]
  omega

theorem add64_ne (p : Fin 128) : p ≠ add64 p := by
  intro h
  have hp := p.isLt
  have h2 := congrArg Fin.val h
  simp only [add64] at h2
  omega

theorem sum_add64 {M : Type*} [AddCommMonoid M] (F : Fin 128 → M) :
    ∑ p, F (add64 p) = ∑ i, F i :=
  (Function.Involutive.bijective add64_add64).sum_comp F

theorem sub_add64 (k p : Fin 128) : sub (add64 k) p = add64 (sub k p) := by
  have hk := k.isLt
  have hp := p.isLt
  apply Fin.ext
  simp only [sub, add64]
  omega

/-- The coefficient of `s_p` in `(c · s)_k`. -/
def nm (c : Fin 128 → ℤ) (k p : Fin 128) : ℤ := sg k p * c (sub k p)

theorem negMul_eq (c s : Fin 128 → ℤ) (k : Fin 128) : negMul c s k = ∑ p, nm c k p * s p := by
  unfold negMul
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hk := k.isLt
  have hp := p.isLt
  rw [Fintype.sum_eq_single (sub k p)]
  · have h1 : ((sub k p).val + p.val) % 128 = k.val := by
      simp only [sub]
      omega
    rw [ite_eq_left h1]
    unfold nm sg
    by_cases h : p.val ≤ k.val
    · have h2 : (sub k p).val + p.val < 128 := by
        simp only [sub]
        omega
      rw [ite_eq_left h2, ite_eq_left h, one_mul]
    · have h2 : ¬ (sub k p).val + p.val < 128 := by
        simp only [sub]
        omega
      rw [ite_eq_right h2, ite_eq_right h]
      ring
  · intro i hi
    have hi' := i.isLt
    have h1 : ¬ (i.val + p.val) % 128 = k.val := by
      intro h
      apply hi
      apply Fin.ext
      simp only [sub]
      omega
    rw [ite_eq_right h1]

/-- The matrix of `l ↦ c · pack l`. -/
def Lm (c : Fin 128 → ℤ) (k j : Fin 128) : ℤ := ∑ p, nm c k p * pc j p

theorem negMul_pack (c l : Fin 128 → ℤ) (k : Fin 128) :
    negMul c (pack l) k = ∑ j, Lm c k j * l j := by
  rw [negMul_eq]
  simp only [pack_eq, Lm, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring

/-- `(N Ω Nᵀ)[k, k']`. -/
def Am (c : Fin 128 → ℤ) (k k' : Fin 128) : ℤ := ∑ p, wPhys p.val * (nm c k p * nm c k' p)

/-- `L Lᵀ = N P Pᵀ Nᵀ = N Ω Nᵀ`. -/
theorem Lm_gram (c : Fin 128 → ℤ) (k k' : Fin 128) : ∑ j, Lm c k j * Lm c k' j = Am c k k' := by
  simp only [Lm, Am, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  have h : ∀ p', ∑ j, nm c k p * pc j p * (nm c k' p' * pc j p')
      = (if p = p' then wPhys p.val else 0) * (nm c k p * nm c k' p') := by
    intro p'
    rw [← pc_gram_phys p p', sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [h, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem nm_sq (c : Fin 128 → ℤ) (k p : Fin 128) : nm c k p * nm c k p = c (sub k p) ^ 2 := by
  unfold nm
  calc sg k p * c (sub k p) * (sg k p * c (sub k p))
      = sg k p * sg k p * c (sub k p) ^ 2 := by ring
    _ = c (sub k p) ^ 2 := by rw [sg_sq, one_mul]

theorem Am_diag (c : Fin 128 → ℤ) (k : Fin 128) :
    Am c k k = ∑ i, wPhys (sub k i).val * c i ^ 2 := by
  unfold Am
  rw [← sum_sub_left k fun i => wPhys (sub k i).val * c i ^ 2]
  refine sum_congr rfl fun p _ => ?_
  rw [sub_sub, nm_sq]

/-- Step 5a: `tr(W N Ω Nᵀ) = 392 · ‖c‖²`. -/
theorem trace_eq (c : Fin 128 → ℤ) :
    ∑ k : Fin 128, wLog k.val * Am c k k = 392 * ∑ i, c i ^ 2 := by
  simp only [Am_diag, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← overlap_392 i, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  show wLog k.val * (wPhys ((k.val + 128 - i.val) % 128) * c i ^ 2) = _
  ring

/-- A mask of the 31-of-128 family: 31 entries `±1`. -/
def IsMask (c : Fin 128 → ℤ) : Prop := (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ ∑ i, c i ^ 2 = 31

theorem mask31_isMask (a : Fin (2 ^ 129)) : IsMask (mask31 a.val) := by
  have hcard : #(colexSet 128 31 (a.val / 2 ^ 31)) = 31 :=
    ColexLaw.card_colexSet (ColexLaw.mask31_inRange a)
  constructor
  · intro i
    unfold mask31 signedMask
    split_ifs <;> simp
  · have h : ∀ i, mask31 a.val i ^ 2 = if i ∈ colexSet 128 31 (a.val / 2 ^ 31) then 1 else 0 := by
      intro i
      unfold mask31 signedMask
      split_ifs <;> norm_num
    simp only [h, sum_ite_mem, univ_inter, sum_const, hcard]
    norm_num

section Mask

variable {c : Fin 128 → ℤ} (hc : IsMask c)

include hc

theorem IsMask.sq_le (i : Fin 128) : c i ^ 2 ≤ 1 := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.sq_sq (i : Fin 128) : (c i ^ 2) ^ 2 = c i ^ 2 := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.cube (i : Fin 128) : c i * c i ^ 2 = c i := by
  rcases hc.1 i with h | h | h <;> rw [h] <;> norm_num

theorem IsMask.sum_sq_real : ∑ i, (c i : ℝ) ^ 2 = 31 := by
  exact_mod_cast hc.2

omit hc in
theorem Am_diag_nonneg (k : Fin 128) : 0 ≤ Am c k k := by
  rw [Am_diag]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  unfold wPhys
  split_ifs <;> norm_num

theorem Am_diag_le (k : Fin 128) : Am c k k ≤ 62 := by
  rw [Am_diag]
  calc ∑ i, wPhys (sub k i).val * c i ^ 2 ≤ ∑ i, 2 * c i ^ 2 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold wPhys
        split_ifs <;> norm_num
    _ = 62 := by rw [← mul_sum, hc.2]; norm_num

/-- The pairs `i`, `i + 64` both in the support: at most 30 positions, because 31 is odd. -/
theorem IsMask.pairs_le : ∑ i, c i ^ 2 * c (add64 i) ^ 2 ≤ 30 := by
  have hsplit : ∀ F : Fin 128 → ℤ,
      ∑ i, F i = ∑ i : Fin 64, (F (Fin.castAdd 64 i) + F (Fin.natAdd 64 i)) := by
    intro F
    rw [sum_add_distrib]
    exact Fin.sum_univ_add (a := 64) (b := 64) F
  have h1 : ∀ i : Fin 64, add64 (Fin.castAdd 64 i) = Fin.natAdd 64 i := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    simp only [add64, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h2 : ∀ i : Fin 64, add64 (Fin.natAdd 64 i) = Fin.castAdd 64 i := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    simp only [add64, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have hT : ∑ i, c i ^ 2 * c (add64 i) ^ 2
      = 2 * ∑ i : Fin 64, c (Fin.castAdd 64 i) ^ 2 * c (Fin.natAdd 64 i) ^ 2 := by
    rw [hsplit, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, h2]
    ring
  have hS : 2 * ∑ i : Fin 64, c (Fin.castAdd 64 i) ^ 2 * c (Fin.natAdd 64 i) ^ 2 ≤ 31 := by
    rw [← hc.2, hsplit, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a1 := hc.sq_le (Fin.castAdd 64 i)
    have a2 := hc.sq_le (Fin.natAdd 64 i)
    have b1 := sq_nonneg (c (Fin.castAdd 64 i))
    have b2 := sq_nonneg (c (Fin.natAdd 64 i))
    nlinarith [mul_nonneg b1 (sub_nonneg.2 a2), mul_nonneg b2 (sub_nonneg.2 a1)]
  rw [hT]
  omega

end Mask

/-! ### Real forms -/

/-- The physical weight as a real number. -/
def wP (p : Fin 128) : ℝ := ((wPhys p.val : ℤ) : ℝ)

theorem wP_nonneg (p : Fin 128) : 0 ≤ wP p := by
  unfold wP wPhys
  split_ifs <;> norm_num

theorem wP_le_two (p : Fin 128) : wP p ≤ 2 := by
  unfold wP wPhys
  split_ifs <;> norm_num

theorem sum_wP_sq : ∑ p : Fin 128, wP p ^ 2 = 416 := by
  have h : ∑ p : Fin 128, wPhys p.val ^ 2 = 416 := by decide +kernel
  unfold wP
  exact_mod_cast h

/-- `(N Ω Nᵀ)[k, k']` over the reals. -/
def AmR (c : Fin 128 → ℤ) (k k' : Fin 128) : ℝ := ∑ p, wP p * ((nm c k p : ℝ) * (nm c k' p : ℝ))

theorem AmR_eq (c : Fin 128 → ℤ) (k k' : Fin 128) : AmR c k k' = ((Am c k k' : ℤ) : ℝ) := by
  unfold AmR Am wP
  push_cast
  rfl

theorem Lm_gram_real (c : Fin 128 → ℤ) (k k' : Fin 128) :
    ∑ j, (Lm c k j : ℝ) * (Lm c k' j : ℝ) = AmR c k k' := by
  rw [AmR_eq, ← Lm_gram]
  push_cast
  rfl

theorem sum4_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ j, ∑ j', ∑ k, ∑ k', f j j' k k' = ∑ k, ∑ k', ∑ j, ∑ j', f j j' k k' := by
  calc ∑ j, ∑ j', ∑ k, ∑ k', f j j' k k'
      = ∑ j, ∑ k, ∑ j', ∑ k', f j j' k k' := sum_congr rfl fun j _ => sum_comm
    _ = ∑ k, ∑ j, ∑ j', ∑ k', f j j' k k' := sum_comm
    _ = ∑ k, ∑ j, ∑ k', ∑ j', f j j' k k' :=
        sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_comm
    _ = ∑ k, ∑ k', ∑ j, ∑ j', f j j' k k' := sum_congr rfl fun k _ => sum_comm

/-- `‖L_cᵀ W L_c'‖_F² = ⟨K_c, K_c'⟩`, with `K = W^{1/2} N Ω Nᵀ W^{1/2}`. -/
def Fro (c c' : Fin 128 → ℤ) : ℝ := ∑ k, ∑ k', wL k * wL k' * (AmR c k k' * AmR c' k k')

theorem fro_eq (c c' : Fin 128 → ℤ) :
    ∑ j, ∑ j', (∑ k, wL k * ((Lm c k j : ℝ) * (Lm c' k j' : ℝ))) ^ 2 = Fro c c' := by
  unfold Fro
  calc ∑ j, ∑ j', (∑ k, wL k * ((Lm c k j : ℝ) * (Lm c' k j' : ℝ))) ^ 2
      = ∑ j, ∑ j', ∑ k, ∑ k', wL k * wL k'
          * (((Lm c k j : ℝ) * (Lm c k' j : ℝ)) * ((Lm c' k j' : ℝ) * (Lm c' k' j' : ℝ))) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
    _ = ∑ k, ∑ k', ∑ j, ∑ j', wL k * wL k'
          * (((Lm c k j : ℝ) * (Lm c k' j : ℝ)) * ((Lm c' k j' : ℝ) * (Lm c' k' j' : ℝ))) :=
        sum4_comm _
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        rw [← Lm_gram_real, ← Lm_gram_real, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]

/-- Step 5a over the reals: `tr(Lᵀ W L) = 31 · 392` for every mask. -/
theorem trace_real {c : Fin 128 → ℤ} (hc : IsMask c) :
    ∑ j, ∑ k, wL k * ((Lm c k j : ℝ) * (Lm c k j : ℝ)) = 12152 := by
  rw [sum_comm]
  have h : ∀ k, ∑ j, wL k * ((Lm c k j : ℝ) * (Lm c k j : ℝ)) = wL k * AmR c k k := by
    intro k
    rw [← Lm_gram_real, mul_sum]
  simp only [h, AmR_eq]
  have h2 := trace_eq c
  rw [hc.2] at h2
  unfold wL
  exact_mod_cast h2

theorem pc_gram_phys_real (p p' : Fin 128) :
    ∑ a : Fin 128, (pc a p : ℝ) * (pc a p' : ℝ) = if p = p' then wP p else 0 := by
  have h := pc_gram_phys p p'
  unfold wP
  split_ifs with hp
  · rw [ite_eq_left hp] at h
    exact_mod_cast h
  · rw [ite_eq_right hp] at h
    exact_mod_cast h

theorem pc_gram_real (a b : Fin 128) :
    ∑ p : Fin 128, (pc a p : ℝ) * (pc b p : ℝ) = if a = b then wL a else 0 := by
  have h := pc_gram a b
  unfold wL
  split_ifs with hp
  · rw [ite_eq_left hp] at h
    exact_mod_cast h
  · rw [ite_eq_right hp] at h
    exact_mod_cast h

/-- `‖Pᵀ z‖² = Σ ω_p z_p²` over the reals. -/
theorem packT_sq_real (z : Fin 128 → ℝ) :
    ∑ a : Fin 128, (∑ p : Fin 128, (pc a p : ℝ) * z p) ^ 2 = ∑ p : Fin 128, wP p * z p ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ p', ∑ a, (pc a p : ℝ) * z p * ((pc a p' : ℝ) * z p')
      = (if p = p' then wP p else 0) * (z p * z p') := by
    intro p'
    rw [← pc_gram_phys_real p p', Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- `‖P l‖² = Σ w_a l_a²` over the reals. -/
theorem pack_sq_real (l : Fin 128 → ℝ) :
    ∑ p : Fin 128, (∑ a : Fin 128, (pc a p : ℝ) * l a) ^ 2 = ∑ a : Fin 128, wL a * l a ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, (pc a p : ℝ) * l a * ((pc b p : ℝ) * l b)
      = (if a = b then wL a else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram_real a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- Step 5c: `‖Lᵀ u‖² ≤ 2 · 31² ‖u‖²`, from `‖Pᵀ‖² ≤ 2` and `‖Nᵀ‖ ≤ ‖c‖_1 = 31`. -/
theorem Lm_op {c : Fin 128 → ℤ} (hc : IsMask c) (u : Fin 128 → ℝ) :
    ∑ j, (∑ k, (Lm c k j : ℝ) * u k) ^ 2 ≤ 1922 * ∑ k, u k ^ 2 := by
  set t : Fin 128 → ℝ := fun p => ∑ k, (nm c k p : ℝ) * u k with ht
  have h1 : ∀ j, ∑ k, (Lm c k j : ℝ) * u k = ∑ p, (pc j p : ℝ) * t p := by
    intro j
    simp only [ht, Lm, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
  have hreal : ∀ i, (c i : ℝ) * (c i : ℝ) ^ 2 = (c i : ℝ) := fun i => by
    exact_mod_cast hc.cube i
  have hreal2 : ∀ i, ((c i : ℝ) ^ 2) ^ 2 = (c i : ℝ) ^ 2 := fun i => by
    exact_mod_cast hc.sq_sq i
  have h2 : ∀ p, t p ^ 2 ≤ 31 * ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2 := by
    intro p
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => (nm c k p : ℝ))
      (fun k => (c (sub k p) : ℝ) ^ 2 * u k)
    have e1 : ∑ k, (nm c k p : ℝ) * ((c (sub k p) : ℝ) ^ 2 * u k) = t p := by
      refine sum_congr rfl fun k _ => ?_
      unfold nm
      push_cast
      calc (sg k p : ℝ) * (c (sub k p) : ℝ) * ((c (sub k p) : ℝ) ^ 2 * u k)
          = (sg k p : ℝ) * ((c (sub k p) : ℝ) * (c (sub k p) : ℝ) ^ 2) * u k := by ring
        _ = _ := by rw [hreal]
    have e2 : ∑ k, (nm c k p : ℝ) ^ 2 = 31 := by
      have h : ∀ k, (nm c k p : ℝ) ^ 2 = (c (sub k p) : ℝ) ^ 2 := by
        intro k
        rw [sq]
        exact_mod_cast nm_sq c k p
      simp only [h]
      rw [sum_sub_right p fun i => (c i : ℝ) ^ 2]
      exact hc.sum_sq_real
    have e3 : ∑ k, ((c (sub k p) : ℝ) ^ 2 * u k) ^ 2 = ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, hreal2]
    rw [e1, e2, e3] at hcs
    exact hcs
  calc ∑ j, (∑ k, (Lm c k j : ℝ) * u k) ^ 2
      = ∑ p, wP p * t p ^ 2 := by
        simp only [h1]
        exact packT_sq_real t
    _ ≤ ∑ p, 2 * (31 * ∑ k, (c (sub k p) : ℝ) ^ 2 * u k ^ 2) :=
        sum_le_sum fun p _ => mul_le_mul (wP_le_two p) (h2 p) (sq_nonneg _) (by norm_num)
    _ = 62 * ∑ k, (∑ p, (c (sub k p) : ℝ) ^ 2) * u k ^ 2 := by
        simp only [← mul_sum, sum_mul]
        rw [sum_comm]
        ring
    _ = 1922 * ∑ k, u k ^ 2 := by
        have h : ∀ k, ∑ p, (c (sub k p) : ℝ) ^ 2 = 31 := fun k => by
          rw [sum_sub_left k fun i => (c i : ℝ) ^ 2]
          exact hc.sum_sq_real
        simp only [h, ← mul_sum]
        ring

/-- The diagonal of `N Ω Nᵀ`: `A_kk² ≤ 62 A_kk`. -/
theorem AmR_diag_sq_le {c : Fin 128 → ℤ} (hc : IsMask c) (k : Fin 128) :
    AmR c k k ^ 2 ≤ 62 * AmR c k k := by
  rw [AmR_eq]
  have h1 : (0 : ℝ) ≤ ((Am c k k : ℤ) : ℝ) := by exact_mod_cast Am_diag_nonneg k
  have h2 : ((Am c k k : ℤ) : ℝ) ≤ 62 := by exact_mod_cast Am_diag_le hc k
  nlinarith

/-- The squared support indicator `c_{k−p}²`. -/
def gI (c : Fin 128 → ℤ) (k p : Fin 128) : ℝ := (c (sub k p) : ℝ) ^ 2

theorem sum_ne {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℝ) :
    ∑ k, ∑ k', (if k ≠ k' then F k k' else 0) = ∑ k, ∑ k', F k k' - ∑ k, F k k := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h : ∀ k', (if k ≠ k' then F k k' else 0) = F k k' - if k = k' then F k k' else 0 := by
    intro k'
    by_cases hk : k = k' <;> simp [hk]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem sum2_const_mul {α β : Type*} [Fintype α] [Fintype β] (a : ℝ) (F : α → β → ℝ) :
    ∑ k, ∑ k', a * F k k' = a * ∑ k, ∑ k', F k k' := by
  simp only [mul_sum]

/-- Step 5b, off-diagonal part, for every mask: the identity pairing gives
`|S|(|S| − 1) = 930` and the pairing through shift 64 at most 30. -/
theorem offdiag_le {c : Fin 128 → ℤ} (hc : IsMask c) :
    ∑ k, ∑ k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)) else 0)
      ≤ 4 * 416 * 960 := by
  have hg0 : ∀ k p, 0 ≤ gI c k p := fun k p => sq_nonneg _
  have hgsum : ∀ p, ∑ k, gI c k p = 31 := fun p => by
    unfold gI
    rw [sum_sub_right p fun i => (c i : ℝ) ^ 2]
    exact hc.sum_sq_real
  have hgsq : ∀ k p, gI c k p * gI c k p = gI c k p := fun k p => by
    unfold gI
    have := hc.sq_sq (sub k p)
    rw [← sq]
    exact_mod_cast this
  have hS0 : ∀ k k', 0 ≤ ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) := fun k k' =>
    sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hg0 k p) (hg0 k' p))
  have hterm : ∀ k k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)) else 0)
      ≤ (if k ≠ k' then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
        + (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0) := by
    intro k k'
    have hw : wL k * wL k' ≤ 4 := by
      have a1 := wL_nonneg k
      have a2 := wL_le_two k
      have b1 := wL_nonneg k'
      have b2 := wL_le_two k'
      nlinarith
    have hw0 : 0 ≤ wL k * wL k' := mul_nonneg (wL_nonneg k) (wL_nonneg k')
    have hS := hS0 k k'
    by_cases hk : k ≠ k'
    · by_cases h64 : k' = add64 k
      · rw [ite_eq_left hk, ite_eq_left h64, ite_eq_left hk, ite_eq_left h64]
        nlinarith
      · rw [ite_eq_left hk, ite_eq_right h64, ite_eq_left hk, ite_eq_right h64]
        nlinarith
    · rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs
      · linarith
      · linarith
  refine (sum_le_sum fun k _ => sum_le_sum fun k' _ => hterm k k').trans ?_
  simp only [sum_add_distrib]
  have h1 : ∑ k, ∑ k', (if k ≠ k' then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
      = 4 * 416 * 930 := by
    rw [sum_ne fun k k' => 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)]
    have e1 : ∑ k, ∑ k', 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) = 4 * (416 * 961) := by
      rw [sum2_const_mul]
      refine congrArg (fun t : ℝ => 4 * t) ?_
      calc ∑ k, ∑ k', ∑ p, wP p ^ 2 * (gI c k p * gI c k' p)
          = ∑ k, ∑ p, ∑ k', wP p ^ 2 * (gI c k p * gI c k' p) :=
            sum_congr rfl fun k _ => sum_comm
        _ = ∑ p, ∑ k, ∑ k', wP p ^ 2 * (gI c k p * gI c k' p) := sum_comm
        _ = ∑ p, wP p ^ 2 * ((∑ k, gI c k p) * ∑ k', gI c k' p) := by
            refine sum_congr rfl fun p _ => ?_
            rw [sum_mul_sum, mul_sum]
            exact sum_congr rfl fun k _ => by rw [mul_sum]
        _ = ∑ p, wP p ^ 2 * (31 * 31) := by simp only [hgsum]
        _ = 416 * 961 := by
            rw [← sum_mul, sum_wP_sq]
            norm_num
    have e2 : ∑ k, 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k p) = 4 * (416 * 31) := by
      rw [← mul_sum]
      refine congrArg (fun t : ℝ => 4 * t) ?_
      calc ∑ k, ∑ p, wP p ^ 2 * (gI c k p * gI c k p)
          = ∑ p, ∑ k, wP p ^ 2 * gI c k p := by
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by rw [hgsq]
        _ = ∑ p, wP p ^ 2 * 31 := sum_congr rfl fun p _ => by rw [← mul_sum, hgsum]
        _ = 416 * 31 := by rw [← sum_mul, sum_wP_sq]
    rw [e1, e2]
    norm_num
  have h2 : ∑ k, ∑ k', (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
      ≤ 4 * 416 * 30 := by
    have e0 : ∑ k, ∑ k', (if k' = add64 k then 4 * ∑ p, wP p ^ 2 * (gI c k p * gI c k' p) else 0)
        = 4 * ∑ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p) := by
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← mul_sum, sum_comm]
    rw [e0]
    have hp : ∀ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p) ≤ wP p ^ 2 * 30 := by
      intro p
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have e : ∑ k, gI c k p * gI c (add64 k) p
          = ∑ i, (c i : ℝ) ^ 2 * (c (add64 i) : ℝ) ^ 2 := by
        unfold gI
        simp only [sub_add64]
        exact sum_sub_right p fun i => (c i : ℝ) ^ 2 * (c (add64 i) : ℝ) ^ 2
      rw [e]
      exact_mod_cast hc.pairs_le
    calc 4 * ∑ p, ∑ k, wP p ^ 2 * (gI c k p * gI c (add64 k) p)
        ≤ 4 * ∑ p, wP p ^ 2 * 30 := by
          have := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin 128))) => hp p
          linarith
      _ = 4 * 416 * 30 := by
          rw [← sum_mul, sum_wP_sq]
          ring
  linarith

end L3

end AkitaOffset

end


/-! ## The mask law: moments of a uniform 129-bit candidate (Steps 5b and 5d) -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 TopRows ColexLaw

/-- The law of one L3 (or L2) challenge answer. -/
def Mk : FinProb (Fin (2 ^ 129)) := uniform _

/-- The mask of a candidate. -/
def mk (a : Fin (2 ^ 129)) : Fin 128 → ℤ := mask31 a.val

theorem mk_isMask (a : Fin (2 ^ 129)) : IsMask (mk a) := mask31_isMask a

/-- The inclusion probability `π_i`. -/
def piK (i : Fin 128) : ℝ := (inclCount i.val : ℝ) / 2 ^ 98

theorem piK_nonneg (i : Fin 128) : 0 ≤ piK i := by
  unfold piK
  positivity

theorem Mk_E (F : (Fin 128 → ℤ) → ℝ) : Mk.E (fun a => F (mk a)) = maskE F := by
  unfold Mk mk
  rw [uniform_E, Fintype.card_fin, ← mask31_law, Nat.cast_pow, Nat.cast_ofNat]

/-- Fair signs: a function that changes sign when one coefficient is negated has mean zero. -/
theorem maskE_odd (a : Fin 128) (F : (Fin 128 → ℤ) → ℝ)
    (h : ∀ c c' : Fin 128 → ℤ, c' a = -c a → (∀ i, i ≠ a → c' i = c i) → F c' = -F c) :
    maskE F = 0 := by
  have hflip : Function.Involutive fun e : Fin 128 → Bool => Function.update e a (!e a) := by
    intro e
    funext i
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hzero : ∀ A : Finset (Fin 128), ∑ e : Fin 128 → Bool, F (maskOf A e) = 0 := by
    intro A
    have h1 := hflip.bijective.sum_comp fun e : Fin 128 → Bool => F (maskOf A e)
    have h2 : ∀ e : Fin 128 → Bool,
        F (maskOf A (Function.update e a (!e a))) = -F (maskOf A e) := by
      intro e
      apply h
      · by_cases hA : a ∈ A
        · cases he : e a <;> simp [maskOf, hA, he]
        · simp [maskOf, hA]
      · intro i hi
        simp [maskOf, Function.update_of_ne hi]
    rw [sum_congr rfl fun e _ => h2 e, sum_neg_distrib] at h1
    linarith
  unfold maskE suppE
  simp [hzero]

theorem Mk_one (i : Fin 128) : Mk.E (fun a => (mk a i : ℝ)) = 0 := by
  rw [Mk_E fun c => (c i : ℝ)]
  refine maskE_odd i _ fun c c' h1 _ => ?_
  rw [h1]
  push_cast
  rfl

theorem Mk_two (i j : Fin 128) :
    Mk.E (fun a => (mk a i : ℝ) * (mk a j : ℝ)) = if i = j then piK i else 0 := by
  rw [Mk_E fun c => (c i : ℝ) * (c j : ℝ)]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    have e : (fun c : Fin 128 → ℤ => (c i : ℝ) * (c i : ℝ)) = fun c => ((c i : ℤ) : ℝ) ^ 2 := by
      funext c
      ring
    rw [e]
    exact maskE_sq i
  · rw [ite_eq_right h]
    exact maskE_cross i j h

theorem Mk_four (a b a' b' : Fin 128) (h1 : a ≠ b) (h2 : a ≠ a') (h3 : a ≠ b') :
    Mk.E (fun m => (mk m a : ℝ) * (mk m b : ℝ) * (mk m a' : ℝ) * (mk m b' : ℝ)) = 0 := by
  rw [Mk_E fun c => (c a : ℝ) * (c b : ℝ) * (c a' : ℝ) * (c b' : ℝ)]
  refine maskE_odd a _ fun c c' ha ho => ?_
  rw [ha, ho b (Ne.symm h1), ho a' (Ne.symm h2), ho b' (Ne.symm h3)]
  push_cast
  ring

theorem nmR_eq (a : Fin (2 ^ 129)) (k p : Fin 128) :
    ((nm (mk a) k p : ℤ) : ℝ) = (sg k p : ℝ) * (mk a (sub k p) : ℝ) := by
  unfold nm
  push_cast
  rfl

theorem sgR_sq (k p : Fin 128) : (sg k p : ℝ) * (sg k p : ℝ) = 1 := by
  exact_mod_cast sg_sq k p

theorem E_nm (k p : Fin 128) : Mk.E (fun a => ((nm (mk a) k p : ℤ) : ℝ)) = 0 := by
  simp only [nmR_eq]
  rw [E_const_mul, Mk_one, mul_zero]

theorem E_nm_nm (k k' p p' : Fin 128) :
    Mk.E (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k' p' : ℝ))
      = (sg k p : ℝ) * (sg k' p' : ℝ) * (if sub k p = sub k' p' then piK (sub k p) else 0) := by
  have h : (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k' p' : ℝ))
      = fun a => ((sg k p : ℝ) * (sg k' p' : ℝ))
        * ((mk a (sub k p) : ℝ) * (mk a (sub k' p') : ℝ)) := by
    funext a
    rw [nmR_eq, nmR_eq]
    ring
  rw [h, E_const_mul, Mk_two]

/-- `(E N Ω Nᵀ)[k, k]`, so that `d_k = w_k · dk k`. -/
def dk (k : Fin 128) : ℝ := ∑ p, wP p * piK (sub k p)

/-- Fair signs: `E N Ω Nᵀ` is diagonal. -/
theorem E_Am (k k' : Fin 128) : Mk.E (fun a => AmR (mk a) k k') = if k = k' then dk k else 0 := by
  unfold AmR
  rw [E_sum]
  have h : ∀ p, Mk.E (fun a => wP p * ((nm (mk a) k p : ℝ) * (nm (mk a) k' p : ℝ)))
      = if k = k' then wP p * piK (sub k p) else 0 := by
    intro p
    rw [E_const_mul, E_nm_nm]
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl, sgR_sq, one_mul]
    · rw [ite_eq_right (sub_ne hk p), ite_eq_right hk]
      ring
  simp only [h]
  by_cases hk : k = k'
  · simp only [hk, ↓reduceIte]
    rfl
  · simp only [hk, ↓reduceIte, sum_const_zero]

/-- Independent rows: `E⟨K_r, K_r'⟩ = Σ_k d_k²`. -/
theorem E_Fro_cross {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (r r' : ρ) (h : r ≠ r') :
    (pi fun _ : ρ => Mk).E (fun m => Fro (mk (m r)) (mk (m r'))) = ∑ k, wL k ^ 2 * dk k ^ 2 := by
  unfold Fro
  have h1 : ∀ k k', (pi fun _ : ρ => Mk).E
      (fun m => wL k * wL k' * (AmR (mk (m r)) k k' * AmR (mk (m r')) k k'))
        = if k = k' then wL k ^ 2 * dk k ^ 2 else 0 := by
    intro k k'
    rw [E_const_mul, E_pi_two (fun _ : ρ => Mk) h (fun a => AmR (mk a) k k')
      (fun a => AmR (mk a) k k'), E_Am]
    by_cases hk : k = k'
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk]
      ring
  rw [E_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [E_sum]
  simp only [h1, sum_ite_eq, mem_univ, ↓reduceIte]

/-! ### Numbers from the inclusion table -/

/-- `2^98 · dk k`. -/
def dkZ (k : Fin 128) : ℤ := ∑ p : Fin 128, wPhys p.val * (inclCount (sub k p).val : ℤ)

theorem dk_eq (k : Fin 128) : dk k = (dkZ k : ℝ) / 2 ^ 98 := by
  unfold dk dkZ piK wP
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun p _ => by ring

theorem sd2_tab :
    (∑ k : Fin 128, wLog k.val ^ 2 * (∑ p : Fin 128,
      wPhys p.val * (inclTab.getD ((k.val + 128 - p.val) % 128) 0 : ℤ)) ^ 2) * 10 ^ 6
        ≤ 1224329299224 * 2 ^ 196 := by
  decide +kernel

theorem sd2_int :
    (∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2) * 10 ^ 6 ≤ 1224329299224 * 2 ^ 196 := by
  have e : ∀ k : Fin 128, dkZ k = ∑ p : Fin 128,
      wPhys p.val * (inclTab.getD ((k.val + 128 - p.val) % 128) 0 : ℤ) := by
    intro k
    unfold dkZ
    refine sum_congr rfl fun p _ => ?_
    rw [show (sub k p).val = (k.val + 128 - p.val) % 128 from rfl, inclCount_shift p k]
  simp only [e]
  exact sd2_tab

/-- `Σ_k d_k² ≤ 1,224,329.299224`. -/
theorem sd2_le : ∑ k, wL k ^ 2 * dk k ^ 2 ≤ 1224329.299224 := by
  have hS : ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) * 10 ^ 6
      ≤ 1224329299224 * 2 ^ 196 := by
    exact_mod_cast sd2_int
  have e : ∑ k, wL k ^ 2 * dk k ^ 2
      = ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) / 2 ^ 196 := by
    simp only [dk_eq]
    unfold wL
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, div_le_iff₀ (by positivity)]
  revert hS
  generalize ((∑ k : Fin 128, wLog k.val ^ 2 * dkZ k ^ 2 : ℤ) : ℝ) = S
  intro hS
  norm_num at hS ⊢
  linarith

theorem overlap_728 :
    ∀ i : Fin 128, ∑ k : Fin 128, wLog k.val ^ 2 * wPhys ((k.val + 128 - i.val) % 128) = 728 := by
  decide +kernel

theorem sum_piK : ∑ i, piK i = 31 := by
  unfold piK
  rw [← sum_div]
  have h : ((∑ k : Fin 128, inclCount k.val : ℕ) : ℝ) = 31 * 2 ^ 98 := by
    exact_mod_cast sum_incl
  rw [Nat.cast_sum] at h
  rw [h]
  field_simp

/-- `Σ_k w_k² Σ_x ω_x π_{k−x} = 728 · 31 = 22,568`. -/
theorem diag_sum : ∑ k, wL k ^ 2 * dk k = 22568 := by
  have h1 : ∀ k, dk k = ∑ i, wP (sub k i) * piK i := by
    intro k
    unfold dk
    rw [← sum_sub_left k fun i => wP (sub k i) * piK i]
    exact sum_congr rfl fun p _ => by rw [sub_sub]
  have h2 : ∀ i : Fin 128, ∑ k, wL k ^ 2 * wP (sub k i) = 728 := by
    intro i
    have h := overlap_728 i
    unfold wL wP
    exact_mod_cast h
  simp only [h1, mul_sum]
  rw [sum_comm]
  calc ∑ i, ∑ k, wL k ^ 2 * (wP (sub k i) * piK i)
      = ∑ i, 728 * piK i := by
        refine sum_congr rfl fun i _ => ?_
        rw [← h2 i, sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = 22568 := by
        rw [← mul_sum, sum_piK]
        norm_num

/-- `W*`, attained at shift 1. -/
def Wstar : ℝ := 17242457540321941940625981548854 / 2 ^ 98

theorem Wstar_le : Wstar ≤ 54.407602653973 := by
  unfold Wstar
  rw [div_le_iff₀ (by positivity)]
  norm_num

theorem Wstar_nonneg : 0 ≤ Wstar := by
  unfold Wstar
  positivity

theorem wstar_p (p : Fin 128) : ∑ k, wL k * piK (sub k p) ≤ Wstar := by
  have h : ∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ)
      ≤ 17242457540321941940625981548854 := wstar_attained.2 p
  have hR : ((∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ) : ℤ) : ℝ)
      ≤ 17242457540321941940625981548854 := by
    exact_mod_cast h
  have e : ∑ k, wL k * piK (sub k p)
      = ((∑ j : Fin 128, wLog j.val * (inclCount (sub j p).val : ℤ) : ℤ) : ℝ) / 2 ^ 98 := by
    unfold wL piK
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  unfold Wstar
  exact div_le_div_of_nonneg_right hR (by positivity)

theorem top56_tab :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036)) * 10 ^ 7 ≤
      1057444398224 * 2 ^ 98 := by
  decide +kernel

theorem top56_nat' :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036)) * 10 ^ 7 ≤
      1057444398224 * 2 ^ 98 := by
  have e : ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) =
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036) :=
    sum_congr rfl fun k _ => by rw [inclCount_tab k.val k.2]
  rw [e]
  exact top56_tab

/-- `completeness.md` Lemma 7.3, step 2, with the sharp constant: for `x_k ∈ [0, 256]` of total
at most `56 · 256`, `30 · Σ_k π_k x_k ≤ 105,744.4398224`. -/
theorem top_energy' (x : Fin 128 → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 256)
    (hs : ∑ k, x k ≤ 56 * 256) : 30 * ∑ k : Fin 128, piK k * x k ≤ 105744.4398224 := by
  unfold piK
  have hk : ∀ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * x k +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256 := by
    intro k
    have h2 : (inclCount k.val : ℝ) ≤ (77919807135636092105045571036 : ℝ) +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) := by
      exact_mod_cast (le_add_tsub : inclCount k.val ≤ 77919807135636092105045571036 +
        (inclCount k.val - 77919807135636092105045571036))
    calc (inclCount k.val : ℝ) * x k
        ≤ ((77919807135636092105045571036 : ℝ) +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ)) * x k :=
          mul_le_mul_of_nonneg_right h2 (h0 k)
      _ = (77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * x k := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h1 k)
            (Nat.cast_nonneg (α := ℝ) (inclCount k.val - 77919807135636092105045571036))
          linarith
  have hsum : ∑ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * (56 * 256) + 256 *
        ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
    calc ∑ k : Fin 128, (inclCount k.val : ℝ) * x k
        ≤ ∑ k : Fin 128, ((77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256) :=
          sum_le_sum fun k _ => hk k
      _ = (77919807135636092105045571036 : ℝ) * ∑ k, x k + 256 *
            ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs
            (by positivity : (0 : ℝ) ≤ 77919807135636092105045571036)
          linarith
  have hR : (30 * 256 * (56 * 77919807135636092105045571036 +
      ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ)) * 10 ^ 7 : ℝ) ≤
      1057444398224 * 2 ^ 98 := by exact_mod_cast top56_nat'
  have e : ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k =
      (∑ k : Fin 128, (inclCount k.val : ℝ) * x k) / 2 ^ 98 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  revert hsum hR
  generalize ∑ k : Fin 128, (inclCount k.val : ℝ) * x k = S
  generalize ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) = E
  intro hsum hR
  norm_num at hR ⊢
  linarith

/-! ### Step 5b: `E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960` -/

/-- The off-diagonal entries of `N Ω Nᵀ`: products of distinct sign pairs are uncorrelated, except
that shift 64 pairs `p` with `p + 64` when `k' = k + 64`. -/
theorem E_Am_sq_off (k k' : Fin 128) (hkk : k ≠ k') :
    Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      ≤ Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) := by
  set f : Fin 128 → Fin (2 ^ 129) → ℝ :=
    fun p a => wP p * ((nm (mk a) k p : ℝ) * (nm (mk a) k' p : ℝ)) with hf
  have hsq : ∀ p a, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p) = f p a ^ 2 := by
    intro p a
    have h1 : (nm (mk a) k p : ℝ) * (nm (mk a) k p : ℝ) = gI (mk a) k p := by
      unfold gI
      exact_mod_cast nm_sq (mk a) k p
    have h2 : (nm (mk a) k' p : ℝ) * (nm (mk a) k' p : ℝ) = gI (mk a) k' p := by
      unfold gI
      exact_mod_cast nm_sq (mk a) k' p
    simp only [hf]
    rw [← h1, ← h2]
    ring
  have hA : ∀ a, AmR (mk a) k k' * AmR (mk a) k k' = (∑ p, f p a) ^ 2 := fun a => by
    rw [sq]
    rfl
  have hzero : ∀ p p', p' ≠ p → ¬ (p' = add64 p ∧ k' = add64 k) →
      Mk.E (fun a => f p a * f p' a) = 0 := by
    intro p p' hp hnot
    have hfun : (fun a => f p a * f p' a)
        = fun a => (wP p * wP p' * ((sg k p : ℝ) * (sg k' p : ℝ) * (sg k p' : ℝ) * (sg k' p' : ℝ)))
          * ((mk a (sub k p) : ℝ) * (mk a (sub k' p) : ℝ) * (mk a (sub k p') : ℝ)
            * (mk a (sub k' p') : ℝ)) := by
      funext a
      simp only [hf, nmR_eq]
      ring
    rw [hfun, E_const_mul]
    have hab : sub k p ≠ sub k' p := sub_ne hkk p
    have haa : sub k p ≠ sub k p' := fun e => hp (sub_left_inj k e).symm
    have hbb : sub k' p ≠ sub k' p' := fun e => hp (sub_left_inj k' e).symm
    by_cases h1 : sub k p = sub k' p'
    · have h2 : sub k' p ≠ sub k p' := by
        intro h2
        apply hnot
        have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h2
        simp only [sub] at e1 e2
        have hk := k.isLt
        have hk' := k'.isLt
        have hp1 := p.isLt
        have hp2 := p'.isLt
        have hkv : k.val ≠ k'.val := fun e => hkk (Fin.ext e)
        constructor
        · apply Fin.ext
          simp only [add64]
          omega
        · apply Fin.ext
          simp only [add64]
          omega
      have h4 := Mk_four (sub k' p) (sub k p) (sub k p') (sub k' p') hab.symm h2 hbb
      have hfun2 : (fun m => (mk m (sub k p) : ℝ) * (mk m (sub k' p) : ℝ) * (mk m (sub k p') : ℝ)
            * (mk m (sub k' p') : ℝ))
          = fun m => (mk m (sub k' p) : ℝ) * (mk m (sub k p) : ℝ) * (mk m (sub k p') : ℝ)
            * (mk m (sub k' p') : ℝ) := by
        funext m
        ring
      rw [hfun2, h4, mul_zero]
    · rw [Mk_four _ _ _ _ hab haa h1, mul_zero]
  set A : Fin 128 → ℝ := fun p => Mk.E (fun a => f p a ^ 2) with hAdef
  have hrow : ∀ p, ∑ p', Mk.E (fun a => f p a * f p' a)
      ≤ A p + (if k' = add64 k then 1 / 2 * (A p + A (add64 p)) else 0) := by
    intro p
    rw [Fintype.sum_eq_add p (add64 p) (add64_ne p)
      (fun x hx => hzero p x hx.1 (fun h => hx.2 h.1))]
    have e : (fun a => f p a * f p a) = fun a => f p a ^ 2 := by
      funext a
      ring
    rw [e]
    refine add_le_add le_rfl ?_
    by_cases h64 : k' = add64 k
    · rw [ite_eq_left h64]
      have hE : 1 / 2 * (A p + A (add64 p))
          = Mk.E (fun a => 1 / 2 * (f p a ^ 2 + f (add64 p) a ^ 2)) := by
        rw [E_const_mul, E_add]
      rw [hE]
      exact Mk.E_mono fun a => by nlinarith [sq_nonneg (f p a - f (add64 p) a)]
    · rw [ite_eq_right h64]
      exact (hzero p (add64 p) (add64_ne p).symm (fun h => h64 h.2)).le
  have hB : Mk.E (fun a => (if k' = add64 k then 2 else 1)
        * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p))
      = (if k' = add64 k then 2 else 1) * ∑ p, A p := by
    simp only [hsq]
    rw [E_const_mul, E_sum]
  rw [hB]
  calc Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      = ∑ p, ∑ p', Mk.E (fun a => f p a * f p' a) := by
        simp only [hA]
        exact E_sq_sum Mk f
    _ ≤ ∑ p, (A p + (if k' = add64 k then 1 / 2 * (A p + A (add64 p)) else 0)) :=
        sum_le_sum fun p _ => hrow p
    _ = (if k' = add64 k then 2 else 1) * ∑ p, A p := by
        by_cases h64 : k' = add64 k
        · rw [ite_eq_left h64]
          simp only [ite_eq_left h64]
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add64 A]
          ring
        · rw [ite_eq_right h64]
          simp only [ite_eq_right h64, add_zero, one_mul]

/-- Step 5b: `E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960 = 2,996,656`. -/
theorem E_Fro_self : Mk.E (fun a => Fro (mk a) (mk a)) ≤ 2996656 := by
  unfold Fro
  have h1 : Mk.E (fun a => ∑ k, ∑ k', wL k * wL k' * (AmR (mk a) k k' * AmR (mk a) k k'))
      = ∑ k, ∑ k', wL k * wL k' * Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k') := by
    rw [E_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_sum]
    exact sum_congr rfl fun k' _ => E_const_mul _ _ _
  have hEB : Mk.E (fun a => ∑ k, ∑ k', (if k ≠ k' then wL k * wL k'
        * ((if k' = add64 k then 2 else 1) * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p))
        else 0))
      = ∑ k, ∑ k', (if k ≠ k' then wL k * wL k' * Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) else 0) := by
    rw [E_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [E_sum]
    refine sum_congr rfl fun k' _ => ?_
    by_cases h : k = k'
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
      exact E_const _ 0
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact E_const_mul _ _ _
  have key : ∀ k k', wL k * wL k' * Mk.E (fun a => AmR (mk a) k k' * AmR (mk a) k k')
      ≤ (if k = k' then wL k ^ 2 * (62 * dk k) else 0)
        + (if k ≠ k' then wL k * wL k' * Mk.E (fun a => (if k' = add64 k then 2 else 1)
          * ∑ p, wP p ^ 2 * (gI (mk a) k p * gI (mk a) k' p)) else 0) := by
    intro k k'
    by_cases h : k = k'
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (not_not.2 rfl), add_zero]
      have h2 := Mk.E_mono fun a => AmR_diag_sq_le (mk_isMask a) k
      rw [E_const_mul, E_Am, ite_eq_left rfl] at h2
      have e : (fun a => AmR (mk a) k k * AmR (mk a) k k) = fun a => AmR (mk a) k k ^ 2 := by
        funext a
        ring
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (wL k))
      linarith
    · rw [ite_eq_right h, ite_eq_left h, zero_add]
      exact mul_le_mul_of_nonneg_left (E_Am_sq_off k k' h)
        (mul_nonneg (wL_nonneg k) (wL_nonneg k'))
  rw [h1]
  refine (sum_le_sum fun k _ => sum_le_sum fun k' _ => key k k').trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← hEB]
  have hd : ∑ k, wL k ^ 2 * (62 * dk k) = 62 * 22568 := by
    rw [← diag_sum, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have ho := Mk.E_le_of_le fun a => offdiag_le (mk_isMask a)
  rw [hd]
  linarith

/-! ### Step 5d: the second moment of a fold of fixed cells -/

/-- For independent masks with the colex law and fixed packed cells `t_r`,
`E (Σ_r (c_r · t_r)_k)² = Σ_r Σ_p π_{k−p} t_{r,p}²`. -/
theorem maskfold_sq {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (k : Fin 128)
    (t : ρ → Fin 128 → ℝ) :
    (pi fun _ : ρ => Mk).E (fun m => (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p) ^ 2)
      = ∑ r, ∑ p, piK (sub k p) * t r p ^ 2 := by
  have h0 : ∀ m : ρ → Fin (2 ^ 129), (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p)
      = ∑ x : ρ × Fin 128, (nm (mk (m x.1)) k x.2 : ℝ) * t x.1 x.2 := fun m =>
    (Fintype.sum_prod_type' fun r p => (nm (mk (m r)) k p : ℝ) * t r p).symm
  simp only [h0]
  rw [E_sq_sum]
  have h1 : ∀ x x' : ρ × Fin 128, (pi fun _ : ρ => Mk).E
      (fun m => (nm (mk (m x.1)) k x.2 : ℝ) * t x.1 x.2
        * ((nm (mk (m x'.1)) k x'.2 : ℝ) * t x'.1 x'.2))
      = if x = x' then piK (sub k x.2) * t x.1 x.2 ^ 2 else 0 := by
    rintro ⟨r, p⟩ ⟨r', p'⟩
    have hfun : (fun m : ρ → Fin (2 ^ 129) => (nm (mk (m r)) k p : ℝ) * t r p
          * ((nm (mk (m r')) k p' : ℝ) * t r' p'))
        = fun m => (t r p * t r' p')
          * ((nm (mk (m r)) k p : ℝ) * (nm (mk (m r')) k p' : ℝ)) := by
      funext m
      ring
    show (pi fun _ : ρ => Mk).E (fun m => (nm (mk (m r)) k p : ℝ) * t r p
      * ((nm (mk (m r')) k p' : ℝ) * t r' p')) = _
    rw [hfun, E_const_mul]
    by_cases hr : r = r'
    · subst hr
      rw [E_pi_eval (fun _ : ρ => Mk) r
        (fun a => (nm (mk a) k p : ℝ) * (nm (mk a) k p' : ℝ)), E_nm_nm]
      by_cases hp : p = p'
      · subst hp
        rw [ite_eq_left rfl, ite_eq_left rfl, sgR_sq]
        ring
      · rw [ite_eq_right fun e => hp (sub_left_inj k e),
          ite_eq_right fun e => hp (Prod.mk.inj e).2]
        ring
    · rw [E_pi_two (fun _ : ρ => Mk) hr (fun a => (nm (mk a) k p : ℝ))
        (fun a => (nm (mk a) k p' : ℝ)), E_nm, zero_mul, mul_zero,
        ite_eq_right fun e => hr (Prod.mk.inj e).1]
  simp only [h1, sum_ite_eq, mem_univ, ↓reduceIte]
  exact Fintype.sum_prod_type' fun r p => piK (sub k p) * t r p ^ 2

/-- Step 5d: `E_c ‖Σ_r c_r · t_r‖²_w ≤ W* Σ_r ‖t_r‖²`. -/
theorem maskfold_energy {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (t : ρ → Fin 128 → ℝ) :
    (pi fun _ : ρ => Mk).E
        (fun m => ∑ k, wL k * (∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * t r p) ^ 2)
      ≤ Wstar * ∑ r, ∑ p, t r p ^ 2 := by
  rw [E_sum]
  simp only [E_const_mul, maskfold_sq]
  calc ∑ k, wL k * ∑ r, ∑ p, piK (sub k p) * t r p ^ 2
      = ∑ r, ∑ p, (∑ k, wL k * piK (sub k p)) * t r p ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
    _ ≤ ∑ r, ∑ p, Wstar * t r p ^ 2 := sum_le_sum fun r _ => sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_right (wstar_p p) (sq_nonneg _)
    _ = Wstar * ∑ r, ∑ p, t r p ^ 2 := by simp only [mul_sum]

/-! ### `E z_2² ≤ 105,744.4398224` for a fold of base-16 digit cells -/

theorem sq_le_64 {x : ℤ} (h1 : -8 ≤ x) (h2 : x ≤ 7) : x ^ 2 ≤ 64 := by nlinarith

theorem pc_tern : ∀ a p : Fin 128, pc a p = 0 ∨ pc a p = 1 ∨ pc a p = -1 := by decide +kernel

/-- A committed coordinate of a cell with digits in `[−8, 7]` has square at most 256. -/
theorem pack_sq_le (l : Fin 128 → ℤ) (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) (p : Fin 128) :
    pack l p ^ 2 ≤ 256 := by
  have hterm : ∀ a, -8 ≤ pc a p * l a ∧ pc a p * l a ≤ 8 := by
    intro a
    have h1 := hl a
    rcases pc_tern a p with h | h | h <;> rw [h] <;> constructor <;> linarith
  rw [pack_eq]
  by_cases h : dig2 p = dig1 p
  · rw [Fintype.sum_eq_single (dig1 p)]
    · have := hterm (dig1 p)
      nlinarith
    · intro a ha
      rcases pc_supp_phys p a with h1 | h1 | h1
      · exact absurd h1 ha
      · exact absurd (h1.trans h) ha
      · rw [h1, zero_mul]
  · rw [Fintype.sum_eq_add (dig1 p) (dig2 p) (Ne.symm h)]
    · have a1 := hterm (dig1 p)
      have a2 := hterm (dig2 p)
      nlinarith
    · intro a ha
      rcases pc_supp_phys p a with h1 | h1 | h1
      · exact absurd h1 ha.1
      · exact absurd h1 ha.2
      · rw [h1, zero_mul]

/-- `completeness.md` Lemma 7.3 for any number of rows: the second moment of a coordinate of a
fold of cells with digits in `[−8, 7]` under independent colex masks. -/
theorem fold_sq_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (k : Fin 128) (l : ρ → Fin 128 → ℤ)
    (hl : ∀ r j, -8 ≤ l r j ∧ l r j ≤ 7) :
    (pi fun _ : ρ => Mk).E (fun m => ((∑ r, negMul (mk (m r)) (pack (l r)) k : ℤ) : ℝ) ^ 2)
      ≤ (Fintype.card ρ : ℝ) * (105744.4398224 / 30) := by
  have h0 : ∀ m : ρ → Fin (2 ^ 129), ((∑ r, negMul (mk (m r)) (pack (l r)) k : ℤ) : ℝ)
      = ∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * (pack (l r) p : ℝ) := by
    intro m
    simp only [negMul_eq]
    push_cast
    rfl
  simp only [h0]
  rw [maskfold_sq]
  have hrow : ∀ r, ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2 ≤ 105744.4398224 / 30 := by
    intro r
    have e : ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2
        = ∑ i, piK i * (pack (l r) (sub k i) : ℝ) ^ 2 := by
      rw [← sum_sub_left k fun i => piK i * (pack (l r) (sub k i) : ℝ) ^ 2]
      exact sum_congr rfl fun p _ => by rw [sub_sub]
    have hx1 : ∀ i, (pack (l r) (sub k i) : ℝ) ^ 2 ≤ 256 := fun i => by
      exact_mod_cast pack_sq_le (l r) (hl r) (sub k i)
    have hxs : ∑ i, (pack (l r) (sub k i) : ℝ) ^ 2 ≤ 56 * 256 := by
      rw [sum_sub_left k fun p => (pack (l r) p : ℝ) ^ 2]
      have h1 : ∑ p : Fin 128, pack (l r) p ^ 2 ≤ 56 * 256 := by
        rw [pack_sq]
        calc ∑ j : Fin 128, wLog j.val * l r j ^ 2 ≤ ∑ j : Fin 128, wLog j.val * 64 := by
              refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (wLog_nonneg j.val)
              exact sq_le_64 (hl r j).1 (hl r j).2
          _ = 56 * 256 := by
              rw [← sum_mul, sum_wLog]
              norm_num
      exact_mod_cast h1
    have h := top_energy' (fun i => (pack (l r) (sub k i) : ℝ) ^ 2) (fun i => sq_nonneg _) hx1 hxs
    rw [e]
    linarith
  calc ∑ r, ∑ p, piK (sub k p) * (pack (l r) p : ℝ) ^ 2
      ≤ ∑ _r : ρ, (105744.4398224 / 30 : ℝ) := sum_le_sum fun r _ => hrow r
    _ = (Fintype.card ρ : ℝ) * (105744.4398224 / 30) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end L3

end AkitaOffset

end


/-! ## Step 5 for a fold of cells `ξ + M` under independent colex masks

`Cx` indexes the cells that hold centered uniform digits `ξ`; cell `t` sits in row `row t` and
column `col t`. The other content of cell `(r, e)` is `Mn r e` (the means `−1/2`, the top digits,
the binary digits), which may read the digits of the columns that `Rd e` allows. -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-- The centered value of a uniform base-16 digit code: `ξ = (d − 8) + 1/2`. -/
def xi (d : Fin 16) : ℝ := (d.val : ℝ) - 15 / 2

theorem xi_mean : (uniform (Fin 16)).E xi = 0 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

theorem xi_sq : (uniform (Fin 16)).E (fun d => xi d ^ 2) = 85 / 4 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

theorem xi_four : (uniform (Fin 16)).E (fun d => xi d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2 := by
  rw [uniform_E]
  simp only [xi, Fintype.card_fin, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

section Fiber

variable {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq E]

theorem fiber_mul (c : ι → E) (u v : ι → ℝ) :
    ∑ e, (∑ i, if c i = e then u i else 0) * (∑ i', if c i' = e then v i' else 0)
      = ∑ i, ∑ i', if c i = c i' then u i * v i' else 0 := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => ?_
  rw [Fintype.sum_eq_single (c i)]
  · rw [ite_eq_left rfl]
    by_cases h : c i = c i'
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  · intro e he
    rw [ite_eq_right (Ne.symm he), zero_mul]

theorem fiber_eval (c : ι → E) (u : ι → ℝ) (g : E → ℝ) :
    ∑ e, (∑ i, if c i = e then u i else 0) * g e = ∑ i, u i * g (c i) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (c i)]
  · rw [ite_eq_left rfl]
  · intro e he
    rw [ite_eq_right (Ne.symm he), zero_mul]

theorem sum_fiber (c : ι → E) (q : E → ℝ) :
    ∑ t, q (c t) = ∑ e, (#(univ.filter fun t => c t = e) : ℝ) * q e := by
  have h : ∀ t, q (c t) = ∑ e, if c t = e then q e else 0 := fun t => by
    rw [sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

end Fiber

section Core

variable {Γ2 Cx Ec : Type} {R : ℕ} [Fintype Γ2] [Fintype Cx] [DecidableEq Cx] [Fintype Ec]
  [DecidableEq Ec]

/-- `G = ⊕_e B_eᵀ W B_e` of Step 5: the Gram matrix of the digit cells, column by column. -/
def Gm (row : Cx → Fin R) (col : Cx → Ec) (γ : (Fin R → Fin (2 ^ 129)) × Γ2)
    (i i' : Cx × Fin 128) : ℝ :=
  if col i.1 = col i'.1 then
    ∑ k, wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * (Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ))
  else 0

/-- `b_e = Σ_r c_r · pack(M_{r,e})`. -/
def bm (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) (e : Ec) (k : Fin 128) : ℝ :=
  ∑ r, ∑ j, (Lm (mk (γ.1 r)) k j : ℝ) * Mn γ.2 x r e j

/-- The coefficient of `ξ_i` in the cross term: `(B_eᵀ W b_e)_i`. -/
def am (row : Cx → Fin R) (col : Cx → Ec)
    (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) (i : Cx × Fin 128) : ℝ :=
  ∑ k, wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * bm Mn γ x (col i.1) k)

/-- `Q = Σ_e ‖b_e‖²_w`. -/
def Qm (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) : ℝ :=
  ∑ e, ∑ k, wL k * bm Mn γ x e k ^ 2

/-- `B_e ξ_e`. -/
def Tm (row : Cx → Fin R) (col : Cx → Ec) (γ : (Fin R → Fin (2 ^ 129)) × Γ2)
    (x : Cx × Fin 128 → Fin 16) (e : Ec) (k : Fin 128) : ℝ :=
  ∑ i : Cx × Fin 128, if col i.1 = e then (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i) else 0

variable (row : Cx → Fin R) (col : Cx → Ec)
  (Mn : Γ2 → (Cx × Fin 128 → Fin 16) → Fin R → Ec → Fin 128 → ℝ)

omit [Fintype Γ2] [DecidableEq Cx] in
theorem quad_part (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * Tm row col γ x e k ^ 2
      = ∑ i, ∑ i', Gm row col γ i i' * (xi (x i) * xi (x i')) := by
  calc ∑ e, ∑ k, wL k * Tm row col γ x e k ^ 2
      = ∑ k, wL k * ∑ e, Tm row col γ x e k * Tm row col γ x e k := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by rw [sq]
    _ = ∑ k, wL k * ∑ i : Cx × Fin 128, ∑ i' : Cx × Fin 128,
          if col i.1 = col i'.1 then (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)
            * ((Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ) * xi (x i')) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [← fiber_mul (fun i : Cx × Fin 128 => col i.1)
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i))
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i))]
        rfl
    _ = ∑ i : Cx × Fin 128, ∑ i' : Cx × Fin 128, ∑ k,
          if col i.1 = col i'.1 then wL k * ((Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)
            * ((Lm (mk (γ.1 (row i'.1))) k i'.2 : ℝ) * xi (x i'))) else 0 := by
        simp only [mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
        unfold Gm
        by_cases h : col i.1 = col i'.1
        · simp only [h, ↓reduceIte]
          rw [sum_mul]
          exact sum_congr rfl fun k _ => by ring
        · simp only [h, ↓reduceIte, sum_const_zero, zero_mul]

omit [Fintype Γ2] [DecidableEq Cx] in
theorem cross_part (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * (Tm row col γ x e k * bm Mn γ x e k)
      = ∑ i, xi (x i) * am row col Mn γ x i := by
  calc ∑ e, ∑ k, wL k * (Tm row col γ x e k * bm Mn γ x e k)
      = ∑ k, wL k * ∑ e, Tm row col γ x e k * bm Mn γ x e k := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ = ∑ k, wL k * ∑ i : Cx × Fin 128,
          (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i) * bm Mn γ x (col i.1) k := by
        refine sum_congr rfl fun k _ => ?_
        rw [← fiber_eval (fun i : Cx × Fin 128 => col i.1)
          (fun i => (Lm (mk (γ.1 (row i.1))) k i.2 : ℝ) * xi (x i)) (fun e => bm Mn γ x e k)]
        rfl
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        unfold am
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

omit [Fintype Γ2] [DecidableEq Cx] in
/-- `‖z‖²_w = ξᵀ G ξ + 2 Σ_i ξ_i a_i + Q`. -/
theorem norm_decomp (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ e, ∑ k, wL k * (Tm row col γ x e k + bm Mn γ x e k) ^ 2
      = ∑ i, ∑ i', Gm row col γ i i' * (xi (x i) * xi (x i'))
        + 2 * ∑ i, xi (x i) * am row col Mn γ x i + Qm Mn γ x := by
  rw [← quad_part, ← cross_part row col Mn, mul_sum]
  unfold Qm
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype Γ2] [DecidableEq Cx] [Fintype Ec] [Fintype Cx] in
theorem Gm_symm (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (i i' : Cx × Fin 128) :
    Gm row col γ i i' = Gm row col γ i' i := by
  unfold Gm
  by_cases h : col i.1 = col i'.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
    exact sum_congr rfl fun k _ => by ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit [Fintype Γ2] [DecidableEq Cx] [Fintype Ec] in
/-- Step 5a: `tr G = 31 · 392 · #cells` for every mask. -/
theorem Gm_trace (γ : (Fin R → Fin (2 ^ 129)) × Γ2) :
    ∑ i, Gm row col γ i i = (Fintype.card Cx : ℝ) * 12152 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ t : Cx, ∑ j, Gm row col γ (t, j) (t, j) = 12152 := by
    intro t
    unfold Gm
    simp only [↓reduceIte]
    exact trace_real (mk_isMask _)
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype Ec] in
/-- Step 5b: `E‖G‖_F² ≤ Σ_e (m_e E‖K_r‖_F² + m_e (m_e − 1) Σ_k d_k²)`. -/
theorem Gm_fro (Λ2 : FinProb Γ2) (hcard : (Fintype.card Cx : ℝ) = 4688)
    (hcount : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) ≤ 42992)
    (hinj : ∀ t t', t ≠ t' → col t = col t' → row t ≠ row t') :
    ((pi fun _ : Fin R => Mk).prod fun _ => Λ2).E
        (fun γ => ∑ i, ∑ i', Gm row col γ i i' ^ 2) ≤ 60945032805.4761 := by
  have h1 : ∀ γ : (Fin R → Fin (2 ^ 129)) × Γ2, ∑ i, ∑ i', Gm row col γ i i' ^ 2
      = ∑ t, ∑ t', if col t = col t' then Fro (mk (γ.1 (row t))) (mk (γ.1 (row t'))) else 0 := by
    intro γ
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    have h2 : ∀ j, ∑ i' : Cx × Fin 128, Gm row col γ (t, j) i' ^ 2
        = ∑ t', ∑ j', Gm row col γ (t, j) (t', j') ^ 2 := fun j => Fintype.sum_prod_type _
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun t' _ => ?_
    unfold Gm
    by_cases h : col t = col t'
    · simp only [h, ↓reduceIte]
      exact fro_eq _ _
    · simp only [h, ↓reduceIte]
      simp
  simp only [h1]
  rw [E_prod]
  have h3 : ((pi fun _ : Fin R => Mk).E fun m => Λ2.E fun _ : Γ2 =>
        ∑ t, ∑ t', if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0)
      = ∑ t, ∑ t', (pi fun _ : Fin R => Mk).E fun m =>
          if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0 := by
    simp only [E_const]
    rw [E_sum]
    exact sum_congr rfl fun t _ => E_sum _ _
  rw [h3]
  have h4 : ∀ t t', ((pi fun _ : Fin R => Mk).E fun m =>
        if col t = col t' then Fro (mk (m (row t))) (mk (m (row t'))) else 0)
      ≤ (if col t = col t' then (1224329.299224 : ℝ) else 0)
        + (if t = t' then 2996656 - 1224329.299224 else 0) := by
    intro t t'
    by_cases ht : t = t'
    · subst ht
      simp only [↓reduceIte]
      rw [E_pi_eval (fun _ : Fin R => Mk) (row t) fun a => Fro (mk a) (mk a)]
      have := E_Fro_self
      linarith
    · by_cases h : col t = col t'
      · simp only [h, ht, ↓reduceIte, add_zero]
        rw [E_Fro_cross (row t) (row t') (hinj t t' ht h)]
        exact sd2_le
      · simp only [h, ht, ↓reduceIte, add_zero]
        exact (E_const _ 0).le
  refine (sum_le_sum fun t _ => sum_le_sum fun t' _ => h4 t t').trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul]
  have h5 : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1224329.299224 : ℝ) else 0)
      = 1224329.299224 * ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t' _ => by split_ifs <;> simp
  rw [h5, hcard]
  have h6 := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 1224329.299224)
  have h7 := kappa0_of_inputs (le_refl (1224329.299224 : ℝ))
  norm_num at h6 h7 ⊢
  linarith

omit [Fintype Γ2] [DecidableEq Cx] in
/-- Step 5c: `Σ_e ‖B_eᵀ W b_e‖² ≤ 4 · 31² · max m_e · Q`. -/
theorem am_sq_le (hm : ∀ e, (#(univ.filter fun t => col t = e) : ℝ) ≤ 10)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16) :
    ∑ i, am row col Mn γ x i ^ 2 ≤ 38440 * Qm Mn γ x := by
  have h1 : ∀ t : Cx, ∑ j, am row col Mn γ x (t, j) ^ 2
      ≤ 3844 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := by
    intro t
    have e : ∀ j, am row col Mn γ x (t, j)
        = ∑ k, (Lm (mk (γ.1 (row t))) k j : ℝ) * (wL k * bm Mn γ x (col t) k) := by
      intro j
      unfold am
      exact sum_congr rfl fun k _ => by ring
    simp only [e]
    refine (Lm_op (mk_isMask _) fun k => wL k * bm Mn γ x (col t) k).trans ?_
    have h2 : ∑ k, (wL k * bm Mn γ x (col t) k) ^ 2 ≤ 2 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have a1 := wL_nonneg k
      have a2 := wL_le_two k
      have a3 := sq_nonneg (bm Mn γ x (col t) k)
      rw [mul_pow]
      nlinarith [mul_nonneg (mul_nonneg a1 (sub_nonneg.2 a2)) a3]
    linarith
  have hq0 : ∀ e, 0 ≤ ∑ k, wL k * bm Mn γ x e k ^ 2 := fun e =>
    sum_nonneg fun k _ => mul_nonneg (wL_nonneg k) (sq_nonneg _)
  rw [Fintype.sum_prod_type]
  calc ∑ t, ∑ j, am row col Mn γ x (t, j) ^ 2
      ≤ ∑ t, 3844 * ∑ k, wL k * bm Mn γ x (col t) k ^ 2 := sum_le_sum fun t _ => h1 t
    _ = 3844 * ∑ e, (#(univ.filter fun t => col t = e) : ℝ) * ∑ k, wL k * bm Mn γ x e k ^ 2 := by
        rw [← mul_sum, sum_fiber col fun e => ∑ k, wL k * bm Mn γ x e k ^ 2]
    _ ≤ 3844 * ∑ e, 10 * ∑ k, wL k * bm Mn γ x e k ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hm e) (hq0 e)) (by norm_num)
    _ = 38440 * Qm Mn γ x := by
        unfold Qm
        rw [← mul_sum]
        ring

omit [Fintype Γ2] [Fintype Cx] [Fintype Ec] [DecidableEq Ec] in
theorem am_dep (Rd : Ec → Ec → Prop)
    (hM : ∀ g e (l : Cx × Fin 128), ¬ Rd e (col l.1) → ∀ x d r j,
      Mn g (Function.update x l d) r e j = Mn g x r e j)
    (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (j l : Cx × Fin 128) (h : ¬ Rd (col j.1) (col l.1))
    (x : Cx × Fin 128 → Fin 16) (d : Fin 16) :
    am row col Mn γ (Function.update x l d) j = am row col Mn γ x j := by
  unfold am bm
  simp only [hM γ.2 (col j.1) l h x d]

omit [DecidableEq Ec] in
/-- Step 5d: `E Q ≤ W* · E Σ_cells ‖M‖²_w`. -/
theorem E_Qm (Λ2 : FinProb Γ2) {S0 : ℝ}
    (hS : (Λ2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
      (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn p.1 p.2 r e j ^ 2) ≤ S0) :
    (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E (fun p => Qm Mn p.1 p.2)
      ≤ Wstar * S0 := by
  rw [E_prod, E_prod]
  rw [E_comm (pi fun _ : Fin R => Mk) Λ2
    (fun m g => (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x => Qm Mn (m, g) x)]
  have hswap : ∀ g : Γ2, ((pi fun _ : Fin R => Mk).E fun m =>
        (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x => Qm Mn (m, g) x)
      = (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E fun x =>
          (pi fun _ : Fin R => Mk).E fun m => Qm Mn (m, g) x := fun g =>
    E_comm (pi fun _ : Fin R => Mk) (pi fun _ : Cx × Fin 128 => uniform (Fin 16))
      (fun m x => Qm Mn (m, g) x)
  simp only [hswap]
  have hpt : ∀ (g : Γ2) (x : Cx × Fin 128 → Fin 16),
      ((pi fun _ : Fin R => Mk).E fun m => Qm Mn (m, g) x)
        ≤ Wstar * ∑ e, ∑ r, ∑ j, wL j * Mn g x r e j ^ 2 := by
    intro g x
    have hb : ∀ (m : Fin R → Fin (2 ^ 129)) (e : Ec) (k : Fin 128), bm Mn (m, g) x e k
        = ∑ r, ∑ p, (nm (mk (m r)) k p : ℝ) * ∑ j, (pc j p : ℝ) * Mn g x r e j := by
      intro m e k
      unfold bm
      refine sum_congr rfl fun r _ => ?_
      simp only [Lm, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
    unfold Qm
    simp only [hb]
    rw [E_sum, mul_sum]
    refine sum_le_sum fun e _ => ?_
    refine (maskfold_energy fun r p => ∑ j, (pc j p : ℝ) * Mn g x r e j).trans (le_of_eq ?_)
    simp only [pack_sq_real]
  refine (Λ2.E_mono fun g =>
    (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E_mono fun x => hpt g x).trans ?_
  simp only [E_const_mul]
  rw [E_prod] at hS
  exact mul_le_mul_of_nonneg_left hS Wstar_nonneg

/-- **Step 5 of Lemma 5.4.** For 4,688 digit cells laid out with at most 10 per column and
`Σ_e m_e² ≤ 42,992`, independent colex masks, independent uniform digit codes, and other cell
content `Mn` that reads only the digits of the columns `Rd` allows, with
`E Σ_cells ‖M‖²_w ≤ 262,528 + 229,376 (105,744.4398224/65,536 + 1/4) + 43,008`:
`‖z‖²_w = 1,210,582,240 + X + Q` with `E X = 0`, `‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Q ≥ 0`
and `E Q ≤ 39,879,985.98`. -/
theorem core (Λ2 : FinProb Γ2) (hcard : (Fintype.card Cx : ℝ) = 4688)
    (hcount : ∑ t : Cx, ∑ t' : Cx, (if col t = col t' then (1 : ℝ) else 0) ≤ 42992)
    (hm : ∀ e, (#(univ.filter fun t => col t = e) : ℝ) ≤ 10)
    (hinj : ∀ t t', t ≠ t' → col t = col t' → row t ≠ row t')
    (Rd : Ec → Ec → Prop) (hirr : ∀ e, ¬ Rd e e)
    (hn : ∀ e, #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5)
    (hM : ∀ g e (l : Cx × Fin 128), ¬ Rd e (col l.1) → ∀ x d r j,
      Mn g (Function.update x l d) r e j = Mn g x r e j)
    (hS : (Λ2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
      (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn p.1 p.2 r e j ^ 2)
        ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008) :
    ∃ X Qr : ((Fin R → Fin (2 ^ 129)) × Γ2) × (Cx × Fin 128 → Fin 16) → ℝ,
      (∀ p, ∑ e, ∑ k, wL k * (Tm row col p.1 p.2 e k + bm Mn p.1 p.2 e k) ^ 2
        = 1210582240 + X p + Qr p) ∧ (∀ p, 0 ≤ Qr p) ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E X = 0 ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E (fun p => X p ^ 2)
          ≤ (7418961.029176903 + 25524876.707169098) ^ 2 ∧
      (((pi fun _ : Fin R => Mk).prod fun _ => Λ2).prod
        fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E Qr ≤ 39879985.9776081 := by
  have hm1 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E xi = 0 := fun _ => xi_mean
  have hm2 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E (fun d => xi d ^ 2) = 85 / 4 :=
    fun _ => xi_sq
  have hm4 : ∀ _ : Cx × Fin 128, (uniform (Fin 16)).E (fun d => xi d ^ 4) ≤ 3 * (85 / 4 : ℝ) ^ 2 :=
    fun _ => xi_four
  have hD : ∀ γ : (Fin R → Fin (2 ^ 129)) × Γ2, 85 / 4 * ∑ j, Gm row col γ j j = 1210582240 := by
    intro γ
    rw [Gm_trace, hcard]
    norm_num
  have hdep : ∀ (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (j l : Cx × Fin 128),
      ¬ Rd (col j.1) (col l.1) → ∀ x d,
        am row col Mn γ (Function.update x l d) j = am row col Mn γ x j :=
    fun γ j l h x d => am_dep row col Mn Rd hM γ j l h x d
  have hQ0 : ∀ (γ : (Fin R → Fin (2 ^ 129)) × Γ2) (x : Cx × Fin 128 → Fin 16), 0 ≤ Qm Mn γ x :=
    fun γ x => sum_nonneg fun e _ => sum_nonneg fun k _ =>
      mul_nonneg (wL_nonneg k) (sq_nonneg _)
  have hQ := (E_Qm Mn Λ2 hS).trans
    (EQ0_of_inputs Wstar_le (by norm_num) (le_refl (105744.4398224 : ℝ)))
  have hXm := normX_mean ((pi fun _ : Fin R => Mk).prod fun _ => Λ2)
    (fun _ : Cx × Fin 128 => uniform (Fin 16)) xi (Gm row col) (am row col Mn) hm1 hm2 hD
    fun γ j x d => hdep γ j j (hirr _) x d
  have hs : (0 : ℝ) ≤ 85 / 4 := by norm_num
  have hK : (0 : ℝ) ≤ 38440 := by norm_num
  have hXs := normX_sq ((pi fun _ : Fin R => Mk).prod fun _ => Λ2)
    (fun _ : Cx × Fin 128 => uniform (Fin 16)) xi (Gm row col) (am row col Mn) hm1 hm2 hm4
    hs hD (Gm_symm row col) (Gm_fro row col Λ2 hcard hcount hinj)
    (fun i : Cx × Fin 128 => col i.1) Rd hirr hdep hn (Qm Mn) hK
    (am_sq_le row col Mn hm) hQ
  refine ⟨normX xi 1210582240 (Gm row col) (am row col Mn), fun p => Qm Mn p.1 p.2,
    fun p => ?_, fun p => hQ0 _ _, hXm, ?_, hQ⟩
  · exact (norm_decomp row col Mn p.1 p.2).trans
      (normX_decomp xi (Gm row col) (am row col Mn) (Qm Mn) p)
  · exact hXs.trans (pow_le_pow_left₀ (by positivity) (add_le_add r2_bound r3_bound) 2)

end Core

end L3

end AkitaOffset

end


/-! ## The layout of `S_3` (Step 5c) and the tools of the coupling (Step 4) -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-! ### The digit cells -/

/-- The cells of `S_3` that hold balanced base-16 digits: the two low digits of each of the 1,024
response elements and the eight digits of each of the 330 field elements. -/
abbrev Cx : Type := (Fin 1024 × Fin 2) ⊕ (Fin (30 + 300) × Fin 8)

/-- The cell number of a digit cell in the layout `lay3`. -/
def cellOf : Cx → ℕ
  | Sum.inl a => 3 * a.1.val + a.2.val
  | Sum.inr a => 3072 + (8 * a.1.val + a.2.val)

theorem cellOf_lt (t : Cx) : cellOf t < 5712 := by
  rcases t with ⟨m, d⟩ | ⟨f, i⟩
  · have := m.isLt
    have := d.isLt
    simp only [cellOf]
    omega
  · have := f.isLt
    have := i.isLt
    simp only [cellOf]
    omega

theorem cellOf_injective : Function.Injective cellOf := by
  rintro (⟨m, d⟩ | ⟨f, i⟩) (⟨m', d'⟩ | ⟨f', i'⟩) h
  · have := d.isLt
    have := d'.isLt
    simp only [cellOf] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
  · have := m.isLt
    have := d.isLt
    simp only [cellOf] at h
    omega
  · have := m'.isLt
    have := d'.isLt
    simp only [cellOf] at h
    omega
  · have := i.isLt
    have := i'.isLt
    simp only [cellOf] at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))

theorem not_top_cellOf (t : Cx) : ¬ (cellOf t < 3072 ∧ cellOf t % 3 = 2) := by
  rcases t with ⟨m, d⟩ | ⟨f, i⟩
  · have := d.isLt
    simp only [cellOf]
    omega
  · simp only [cellOf]
    omega

/-- Every cell is a top-digit cell, a digit cell, or a binary or zero cell. -/
theorem trich (n : ℕ) : (n < 3072 ∧ n % 3 = 2) ∨ (∃ t, cellOf t = n) ∨ 5712 ≤ n := by
  by_cases h1 : n < 3072
  · by_cases h2 : n % 3 = 2
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr (Or.inl ⟨Sum.inl (⟨n / 3, by omega⟩, ⟨n % 3, by omega⟩), ?_⟩)
      simp only [cellOf]
      omega
  · by_cases h3 : n < 5712
    · refine Or.inr (Or.inl ⟨Sum.inr (⟨(n - 3072) / 8, by omega⟩, ⟨(n - 3072) % 8, by omega⟩), ?_⟩)
      simp only [cellOf]
      omega
    · exact Or.inr (Or.inr (by omega))

/-- The kind of a cell: 0 digit, 1 top digit, 2 binary, 3 zero. -/
def kind (n : ℕ) : Fin 4 :=
  if n < 3072 then (if n % 3 = 2 then 1 else 0)
  else if n < 5712 then 0 else if n < 5904 then 2 else 3

theorem kind_cellOf (t : Cx) : kind (cellOf t) = 0 := by
  have h1 := not_top_cellOf t
  have h2 := cellOf_lt t
  unfold kind
  split_ifs <;> first | rfl | omega

theorem kind_top {n : ℕ} (h1 : n < 3072) (h2 : n % 3 = 2) : kind n = 1 := by
  unfold kind
  rw [ite_eq_left h1, ite_eq_left h2]

theorem kind_bin {n : ℕ} (h1 : 5712 ≤ n) (h2 : n < 5904) : kind n = 2 := by
  unfold kind
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem kind_zero {n : ℕ} (h : 5904 ≤ n) : kind n = 3 := by
  unfold kind
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The fold row of a digit cell. -/
def rowC (t : Cx) : Fin 12 := ⟨cellOf t / 512, by have := cellOf_lt t; omega⟩

/-- The fold column of a digit cell. -/
def colC (t : Cx) : Fin 512 := ⟨cellOf t % 512, Nat.mod_lt _ (by norm_num)⟩

theorem cell_iff (t : Cx) (r : Fin 12) (e : Fin 512) :
    cellOf t = r.val * 512 + e.val ↔ rowC t = r ∧ colC t = e := by
  have := r.isLt
  have := e.isLt
  constructor
  · intro h
    exact ⟨Fin.ext (by simp only [rowC]; omega), Fin.ext (by simp only [colC]; omega)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [rowC, colC]
    omega

theorem hinjC (t t' : Cx) (hne : t ≠ t') (hc : colC t = colC t') : rowC t ≠ rowC t' := by
  intro hr
  apply hne
  apply cellOf_injective
  have h1 := congrArg Fin.val hc
  have h2 := congrArg Fin.val hr
  simp only [rowC, colC] at h1 h2
  omega

theorem card_Cx : (Fintype.card Cx : ℝ) = 4688 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The number of digit cells in fold column `e`. -/
def me (e : Fin 512) : ℕ := #(univ.filter fun r : Fin 12 => kind (r.val * 512 + e.val) = 0)

theorem me_le : ∀ e, me e ≤ 10 := by decide +kernel

theorem me_sq : ∑ e : Fin 512, me e ^ 2 = 42992 := by decide +kernel

set_option linter.constructorNameAsVariable false in
theorem fiber_le (e : Fin 512) : #(univ.filter fun t : Cx => colC t = e) ≤ me e := by
  unfold me
  refine card_le_card_of_injOn rowC ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    have h2 : (rowC t).val * 512 + e.val = cellOf t := ((cell_iff t _ e).2 ⟨rfl, ht⟩).symm
    rw [h2]
    exact kind_cellOf t
  · intro t ht t' ht' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    by_contra hne
    exact hinjC t t' hne (ht.trans ht'.symm) h

theorem hmC (e : Fin 512) : (#(univ.filter fun t : Cx => colC t = e) : ℝ) ≤ 10 := by
  exact_mod_cast (fiber_le e).trans (me_le e)

theorem count_le :
    ∑ t : Cx, ∑ t' : Cx, (if colC t = colC t' then (1 : ℝ) else 0) ≤ 42992 := by
  have h := fiber_mul colC (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]
  have h1 : ∀ e, (∑ t : Cx, if colC t = e then (1 : ℝ) else 0)
      = (#(univ.filter fun t : Cx => colC t = e) : ℝ) := fun e => by
    rw [Finset.sum_boole]
  simp only [h1]
  calc ∑ e, (#(univ.filter fun t : Cx => colC t = e) : ℝ)
          * (#(univ.filter fun t : Cx => colC t = e) : ℝ)
      ≤ ∑ e, (me e : ℝ) * (me e : ℝ) := sum_le_sum fun e _ =>
        mul_le_mul (by exact_mod_cast fiber_le e) (by exact_mod_cast fiber_le e)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ e : Fin 512, me e ^ 2 : ℕ) : ℝ) := by
        push_cast
        exact sum_congr rfl fun e _ => by ring
    _ = 42992 := by
        rw [me_sq]
        norm_num

/-- Step 5c: the top digit of column `e` reads the low digits of columns `e − 1` and `e − 2`. -/
def Rd (e e' : Fin 512) : Prop := (e'.val + 1) % 512 = e.val ∨ (e'.val + 2) % 512 = e.val

theorem hirrC (e : Fin 512) : ¬ Rd e e := by
  intro h
  have := e.isLt
  unfold Rd at h
  omega

/-- No two columns read each other, so the class of mutually readable columns is a point. -/
theorem hnC (e : Fin 512) : #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5 := by
  have hsub : (univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ⊆ {e} := by
    intro e' h
    rw [mem_singleton]
    rcases (mem_filter.1 h).2 with h | ⟨h1, h2⟩
    · exact h
    · unfold Rd at h1 h2
      have := e.isLt
      have := e'.isLt
      exact Fin.ext (by omega)
  exact (card_le_card hsub).trans (by rw [card_singleton]; norm_num)

/-! ### The digits of `y_2 = z_2 + o` as functions of two uniform codes -/

/-- The base-16 code of the lowest digit of `w`. -/
def code (w : ℤ) : Fin 16 := ⟨(w % 16).toNat, by omega⟩

theorem code_val (w : ℤ) : ((code w).val : ℤ) = w % 16 := by
  simp only [code]
  omega

/-- The top digit of `y_2` as a function of `z_2` and the codes of the two low digits. -/
def tau (z : ℤ) (d0 d1 : Fin 16) : ℤ :=
  (z + ((d0.val : ℤ) + 16 * (d1.val : ℤ) - z) % 256) / 256

theorem half16 : half 16 = 8 := by norm_num [half]

theorem low16 (y : ℤ) : lowDigit 16 y = ((code (y + 136)).val : ℤ) - 8 := by
  rw [code_val]
  unfold lowDigit
  rw [half16]
  push_cast
  omega

theorem top16 (y : ℤ) : top 16 y = (y + 8) / 16 := by
  rw [top_eq (by norm_num), half16]
  rfl

theorem mid16 (y : ℤ) : lowDigit 16 (top 16 y) = ((code ((y + 136) / 16)).val : ℤ) - 8 := by
  rw [low16, top16, code_val, code_val]
  omega

theorem top2_16 (z u : ℤ) (h0 : 0 ≤ u) (h1 : u < 256) :
    top 16 (top 16 (z + (u - 136)))
      = tau z (code (z + (u - 136) + 136)) (code ((z + (u - 136) + 136) / 16)) := by
  rw [top16, top16]
  unfold tau
  rw [code_val, code_val]
  omega

theorem code_pair {w w' : ℤ} (h0 : code w = code w') (h1 : code (w / 16) = code (w' / 16)) :
    w % 256 = w' % 256 := by
  have a0 := congrArg (fun c : Fin 16 => (c.val : ℤ)) h0
  have a1 := congrArg (fun c : Fin 16 => (c.val : ℤ)) h1
  simp only [code_val] at a0 a1
  omega

theorem half256 : half 256 = 128 := by norm_num [half]

theorem sum_fin256 (F : ℤ → ℝ) :
    ∑ d : Fin 256, F ((d.val : ℤ) - 128) = ∑ u ∈ offsets 256, F u := by
  refine sum_nbij (fun d => (d.val : ℤ) - 128) (fun d _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · have h := d.isLt
    simp only [offsets, half256, mem_Ico]
    omega
  · intro a _ b _ h
    simp only at h
    exact Fin.ext (by omega)
  · intro u hu
    simp only [offsets, half256, coe_Ico, Set.mem_Ico] at hu
    refine ⟨⟨(u + 128).toNat, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    simp only
    omega

theorem sum_codes (F : ℕ → ℝ) :
    ∑ d1 : Fin 16, ∑ d0 : Fin 16, F (d0.val + 16 * d1.val) = ∑ c : Fin 256, F c.val := by
  have h := Equiv.sum_comp (finProdFinEquiv (m := 16) (n := 16)) (fun c : Fin (16 * 16) => F c.val)
  simp only [finProdFinEquiv_apply_val] at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem sum_shift (z : ℤ) (G : ℤ → ℝ) :
    ∑ c : Fin 256, G (((c.val : ℤ) - z) % 256) = ∑ u : Fin 256, G (u.val : ℤ) := by
  have hinj : Function.Injective
      (fun c : Fin 256 => (⟨(((c.val : ℤ) - z) % 256).toNat, by omega⟩ : Fin 256)) := by
    intro a b h
    have := a.isLt
    have := b.isLt
    have h' := congrArg Fin.val h
    simp only at h'
    exact Fin.ext (by omega)
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ fun c => ?_
  refine congrArg G ?_
  simp only
  omega

theorem tau_sum (z : ℤ) :
    ∑ d1 : Fin 16, ∑ d0 : Fin 16, ((tau z d0 d1 : ℤ) : ℝ) ^ 2
      ≤ 256 * ((z : ℝ) ^ 2 / 65536 + 1 / 4) := by
  have e1 : ∑ d1 : Fin 16, ∑ d0 : Fin 16, ((tau z d0 d1 : ℤ) : ℝ) ^ 2
      = ∑ c : Fin 256, (((z + ((c.val : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2 := by
    rw [← sum_codes fun c => (((z + ((c : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2]
    refine sum_congr rfl fun d1 _ => sum_congr rfl fun d0 _ => ?_
    unfold tau
    push_cast
    rfl
  have e2 : ∑ c : Fin 256, (((z + ((c.val : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2
      = ∑ u : Fin 256, (((z + (u.val : ℤ)) / 256 : ℤ) : ℝ) ^ 2 :=
    sum_shift z fun v => (((z + v) / 256 : ℤ) : ℝ) ^ 2
  have e3 : ∑ u : Fin 256, (((z + (u.val : ℤ)) / 256 : ℤ) : ℝ) ^ 2
      = ∑ u ∈ offsets 256, ((top 256 (z + u) : ℤ) : ℝ) ^ 2 := by
    rw [← sum_fin256 fun u => ((top 256 (z + u) : ℤ) : ℝ) ^ 2]
    refine sum_congr rfl fun u _ => ?_
    rw [top_eq (by norm_num), half256]
    have : (z + ((u.val : ℤ) - 128) + 128) / ((256 : ℕ) : ℤ) = (z + (u.val : ℤ)) / 256 := by
      push_cast
      rw [show z + ((u.val : ℤ) - 128) + 128 = z + (u.val : ℤ) by ring]
    rw [this]
  have h2 := sum_top_sq_le (b := 256) (by decide) (by norm_num) z
  have h3 : (4 * ((256 : ℕ) : ℝ) ^ 2 * ∑ u ∈ offsets 256, ((top 256 (z + u) : ℤ) : ℝ) ^ 2)
      ≤ ((256 : ℕ) : ℝ) * (4 * (z : ℝ) ^ 2 + ((256 : ℕ) : ℝ) ^ 2) := by exact_mod_cast h2
  rw [e1, e2, e3]
  norm_num at h3 ⊢
  linarith

/-- D2 for two base-16 codes: `E τ² ≤ z²/65536 + 1/4`. -/
theorem tau_mean {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b) (z : ℤ) :
    (pi fun _ : ι => uniform (Fin 16)).E (fun x => ((tau z (x a) (x b) : ℤ) : ℝ) ^ 2)
      ≤ (z : ℝ) ^ 2 / 65536 + 1 / 4 := by
  rw [E_pi_resample (fun _ : ι => uniform (Fin 16)) a]
  have h : ∀ (x : ι → Fin 16) (d : Fin 16),
      ((tau z (Function.update x a d a) (Function.update x a d b) : ℤ) : ℝ) ^ 2
        = ((tau z d (x b) : ℤ) : ℝ) ^ 2 := fun x d => by
    rw [Function.update_self, Function.update_of_ne hab.symm]
  simp only [h]
  rw [E_pi_eval (fun _ : ι => uniform (Fin 16)) b
    (fun d1 => (uniform (Fin 16)).E fun d => ((tau z d d1 : ℤ) : ℝ) ^ 2)]
  simp only [uniform_E, Fintype.card_fin]
  rw [← sum_div, div_div, div_le_iff₀ (by norm_num)]
  have := tau_sum z
  push_cast at this ⊢
  linarith

/-! ### The coupling inequality -/

/-- If `φ` embeds `α` in `β`, the uniform law on `α` pushed along `φ` is within
`1 − |α|/|β|` of the uniform law on `β`, for every test function with values in `[0, 1]`. -/
theorem coupling_inj {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (φ : α → β) (hφ : Function.Injective φ) (f : β → ℝ) (h0 : ∀ b, 0 ≤ f b) (h1 : ∀ b, f b ≤ 1) :
    (uniform α).E (fun a => f (φ a))
      ≤ (uniform β).E f + (1 - (Fintype.card α : ℝ) / Fintype.card β) := by
  rw [uniform_E, uniform_E]
  have hs : ∑ a, f (φ a) ≤ ∑ b, f b := by
    rw [← sum_image (s := univ) (g := φ) (f := f) fun a _ b _ h => hφ h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => h0 b
  have hsA : ∑ a, f (φ a) ≤ (Fintype.card α : ℝ) := by
    calc ∑ a, f (φ a) ≤ ∑ _a : α, (1 : ℝ) := sum_le_sum fun a _ => h1 _
      _ = Fintype.card α := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hAB : (Fintype.card α : ℝ) ≤ Fintype.card β := by
    exact_mod_cast Fintype.card_le_of_injective φ hφ
  have hB : (0 : ℝ) < Fintype.card β := lt_of_lt_of_le hA hAB
  have e : (∑ b, f b) / (Fintype.card β : ℝ) + (1 - (Fintype.card α : ℝ) / Fintype.card β)
      = ((∑ b, f b) + Fintype.card β - Fintype.card α) / Fintype.card β := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hA hB]
  nlinarith [mul_nonneg (sub_nonneg.2 hAB) (sub_nonneg.2 hsA), mul_le_mul_of_nonneg_right hs hA.le]

/-- Bernoulli: `1 − (1 − 99/2^32)^42240 ≤ 42240 · 99 / 2^32`. -/
theorem tv_bound (r : ℝ) (hr : r = 1 + (-99 / 2 ^ 32)) :
    1 - r ^ 42240 ≤ 42240 * 99 / 2 ^ 32 := by
  have hb := one_add_mul_le_pow (a := (-99 / 2 ^ 32 : ℝ)) (by norm_num) 42240
  rw [← hr] at hb
  have e : ((42240 : ℕ) : ℝ) = 42240 := by norm_num
  rw [e] at hb
  linarith

end L3

end AkitaOffset

end


/-! ## The coupled fold of the model and `NormLaw (z3 bl3 s)` -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-! ### The coupled history -/

/-- What the coupled fold reads besides the L3 challenge and the digit codes: the L2 challenge
and the binary scalars of the two keys. -/
abbrev G2 : Type := (Fin 30 → Fin (2 ^ 129)) × ((Fin 384 → Zq) × (Fin 384 → Zq))

/-- The coupled history `H'`: the L3 challenge, `G2`, and one uniform base-16 code for every
coefficient of every digit cell. -/
abbrev Hc : Type := ((Fin 12 → Fin (2 ^ 129)) × G2) × (Cx × Fin 128 → Fin 16)

/-- The binary scalars of `S_3` in the order of `mkWit`. -/
def binOf (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (v : Fin (384 + 384)) : Zq :=
  if h : v.val < 384 then b.1 ⟨v.val, h⟩ else b.2 ⟨v.val - 384, by omega⟩

/-- The binary and zero cells of `S_3`. -/
def binC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (n : ℕ) (j : Fin 128) : ℤ :=
  cells lay3 bl (⟨fun _ _ => 0, fun _ _ => 0, binOf b⟩ : Wit 1024 (30 + 300) (384 + 384)) n j

/-- The L2 fold `z_2`. -/
def z2f (s : S2) (m2 : Fin 30 → Fin (2 ^ 129)) (p : Fin 1024) (j : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (m2 r).val) (cells2 s) p j

/-- The cells of the coupled `S_3`: digit cells hold the codes, top-digit cells the function
`tau` of `z_2` and the two codes below, the others the binary digits or zero. -/
def cellsC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
    (x : Cx × Fin 128 → Fin 16) (n : ℕ) (j : Fin 128) : ℤ :=
  if n < 3072 ∧ n % 3 = 2 then
    tau (z2f s g.1 ⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩ j)
      (x (Sum.inl (⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩, 0), j))
      (x (Sum.inl (⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩, 1), j))
  else if h : ∃ t : Cx, cellOf t = n then ((x (h.choose, j)).val : ℤ) - 8
  else binC bl g.2 n j

/-- The coupled fold `z'`. -/
def zc (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc) (i : I3) : ℤ :=
  foldZ (fun r => mask31 (p.1.1 r).val) (cellsC bl s p.1.2 p.2) i.1 i.2

section Cells

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
  (x : Cx × Fin 128 → Fin 16) (j : Fin 128)

theorem cellsC_xi (t : Cx) : cellsC bl s g x (cellOf t) j = ((x (t, j)).val : ℤ) - 8 := by
  unfold cellsC
  split_ifs with a b
  · exact absurd a (not_top_cellOf t)
  · rw [cellOf_injective b.choose_spec]
  · exact absurd ⟨t, rfl⟩ b

theorem cellsC_top (m : Fin 1024) :
    cellsC bl s g x (m.val * 3 + 2) j
      = tau (z2f s g.1 m j) (x (Sum.inl (m, 0), j)) (x (Sum.inl (m, 1), j)) := by
  have hm := m.isLt
  have hc : m.val * 3 + 2 < 3072 ∧ (m.val * 3 + 2) % 3 = 2 := ⟨by omega, by omega⟩
  have h1 : (m.val * 3 + 2) / 3 % 1024 = m.val := by omega
  simp only [cellsC, hc, and_self, ↓reduceIte, h1, Fin.eta]

theorem cellsC_rest {n : ℕ} (h : 5712 ≤ n) : cellsC bl s g x n j = binC bl g.2 n j := by
  unfold cellsC
  split_ifs with a b
  · exact absurd a.1 (by omega)
  · obtain ⟨t, rfl⟩ := b
    exact absurd (cellOf_lt t) (by omega)
  · rfl

theorem binC_sq (b : (Fin 384 → Zq) × (Fin 384 → Zq)) {n : ℕ} (hn : 5712 ≤ n) :
    binC bl b n j ^ 2 ≤ 1 := by
  unfold binC cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · exact bin_digit_sq _ _
  · norm_num

theorem binC_zero (b : (Fin 384 → Zq) × (Fin 384 → Zq)) {n : ℕ} (hn : 5904 ≤ n) :
    binC bl b n j = 0 := by
  unfold binC cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · exact absurd c (by simp only [lay3]; omega)
  · rfl

end Cells

/-! ### The cells of the model's `S_3` -/

section Cells3

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 1024 (30 + 300) (384 + 384))

theorem cells3_resp (m : Fin 1024) (d : ℕ) (hd : d < 3) (k : Fin 128) :
    cells lay3 bl S (m.val * 3 + d) k = digit 16 3 (S.y m k) d := by
  have hp := m.isLt
  have h0 : m.val * 3 + d < 1024 * 3 := by omega
  have h1 : (m.val * 3 + d) / 3 = m.val := by omega
  have h2 : (m.val * 3 + d) % 3 = d := by omega
  simp only [cells, lay3, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells3_field (f : Fin (30 + 300)) (d : ℕ) (hd : d < 8) (k : Fin 128) :
    cells lay3 bl S (1024 * 3 + (f.val * 8 + d)) k
      = digit 16 8 (fieldRep 16 8 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 1024 * 3 + (f.val * 8 + d) < 1024 * 3 := by omega
  have h0' : 1024 * 3 + (f.val * 8 + d) - 1024 * 3 < (30 + 300) * 8 := by omega
  have h1 : (1024 * 3 + (f.val * 8 + d) - 1024 * 3) / 8 = f.val := by omega
  have h2 : (1024 * 3 + (f.val * 8 + d) - 1024 * 3) % 8 = d := by omega
  simp only [cells, lay3, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells3_rest (S' : Wit 1024 (30 + 300) (384 + 384)) (hb : S.bin = S'.bin) {n : ℕ}
    (hn : 5712 ≤ n) (k : Fin 128) : cells lay3 bl S n k = cells lay3 bl S' n k := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · rw [hb]
  · rfl

end Cells3

/-! ### The embedding of the real history (Step 4) -/

/-- The digit codes of the real `S_3`. -/
def PhiX (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (i : Cx × Fin 128) : Fin 16 :=
  match i.1 with
  | Sum.inl md =>
    code (if md.2.val = 0 then y2 s a md.1 i.2 + 136 else (y2 s a md.1 i.2 + 136) / 16)
  | Sum.inr fi => FieldDigits.enc16 ((mkWit (y2 s a) c).fld fi.1 i.2) fi.2

/-- The embedding of the real history in the coupled one. -/
def Phi (s : S2) (h : H3) : Hc :=
  ((h.2, (h.1.2.1, (h.1.1.1.2, h.1.1.2.2))), PhiX s h.1.1 h.1.2)

theorem mkWit_y {nR nT nE nB : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT nB × Offs nE nB) :
    (mkWit y c).y = y := rfl

theorem mkWit_bin (y : Fin 1024 → Fin 128 → ℤ) (c : Offs 300 384 × Offs 30 384) :
    (mkWit y c).bin = binOf (c.1.2, c.2.2) := rfl

theorem binC_eq (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (S : Wit 1024 (30 + 300) (384 + 384)) (b : (Fin 384 → Zq) × (Fin 384 → Zq))
    (hb : S.bin = binOf b) {n : ℕ} (hn : 5712 ≤ n) (k : Fin 128) :
    cells lay3 bl S n k = binC bl b n k := by
  unfold binC
  exact cells3_rest bl S _ hb hn k

theorem digit3_low (y : ℤ) : digit 16 3 y 0 = lowDigit 16 y := rfl

theorem digit3_mid (y : ℤ) : digit 16 3 y 1 = lowDigit 16 (top 16 y) := rfl

theorem digit3_top (y : ℤ) : digit 16 3 y 2 = top 16 (top 16 y) := rfl

theorem PhiX_low (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (m : Fin 1024) (d : Fin 2)
    (j : Fin 128) (hd : d.val = 0) :
    PhiX s c a (Sum.inl (m, d), j) = code (y2 s a m j + 136) := by
  show code (if d.val = 0 then _ else _) = _
  rw [ite_eq_left hd]

theorem PhiX_mid (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (m : Fin 1024) (d : Fin 2)
    (j : Fin 128) (hd : d.val = 1) :
    PhiX s c a (Sum.inl (m, d), j) = code ((y2 s a m j + 136) / 16) := by
  show code (if d.val = 0 then _ else _) = _
  rw [ite_eq_right (by omega)]

theorem PhiX_fld (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (f : Fin (30 + 300))
    (i : Fin 8) (j : Fin 128) :
    PhiX s c a (Sum.inr (f, i), j) = FieldDigits.enc16 ((mkWit (y2 s a) c).fld f j) i := rfl

theorem y2_eq (s : S2) (a : At 2) (m : Fin 1024) (j : Fin 128) :
    y2 s a m j = z2f s a.1 m j + (((a.2 m j).val : ℤ) - 136) := rfl

theorem cells_eq (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (c : Offs 300 384 × Offs 30 384) (a : At 2) (n : ℕ) (j : Fin 128) :
    cells lay3 bl (mkWit (y2 s a) c) n j
      = cellsC bl s (a.1, (c.1.2, c.2.2)) (PhiX s c a) n j := by
  rcases trich n with ⟨h1, h2⟩ | ⟨t, rfl⟩ | h5
  · obtain ⟨m, rfl⟩ : ∃ m : Fin 1024, n = m.val * 3 + 2 :=
      ⟨⟨n / 3, by omega⟩, by simp only; omega⟩
    rw [cells3_resp _ _ m 2 (by norm_num), cellsC_top, mkWit_y, digit3_top,
      PhiX_low s c a m 0 j rfl, PhiX_mid s c a m 1 j rfl, y2_eq]
    have hu := (a.2 m j).isLt
    exact top2_16 (z2f s a.1 m j) ((a.2 m j).val : ℤ) (by omega) (by omega)
  · rw [cellsC_xi]
    rcases t with ⟨m, d⟩ | ⟨f, i⟩
    · have hd := d.isLt
      have e : cellOf (Sum.inl (m, d)) = m.val * 3 + d.val := by
        simp only [cellOf]
        omega
      rw [e, cells3_resp _ _ m d.val (by omega), mkWit_y]
      have hd01 : d.val = 0 ∨ d.val = 1 := by omega
      rcases hd01 with h0 | h0
      · rw [PhiX_low s c a m d j h0, h0, digit3_low]
        exact low16 _
      · rw [PhiX_mid s c a m d j h0, h0, digit3_mid]
        exact mid16 _
    · have hi := i.isLt
      have e : cellOf (Sum.inr (f, i)) = 1024 * 3 + (f.val * 8 + i.val) := by
        simp only [cellOf]
        omega
      rw [e, cells3_field _ _ f i.val hi, PhiX_fld]
      exact (FieldDigits.digit_enc16 _ i).symm
  · rw [cellsC_rest _ _ _ _ _ h5]
    exact binC_eq bl _ _ (mkWit_bin _ c) h5 j

theorem z3_eq (bl3 : BinLay) (s : S2) (h : H3) : z3 bl3 s h = zc bl3 s (Phi s h) := by
  funext i
  have e : cells lay3 bl3 (mkWit (y2 s h.1.2) h.1.1)
      = cellsC bl3 s (h.1.2.1, (h.1.1.1.2, h.1.1.2.2)) (PhiX s h.1.1 h.1.2) :=
    funext fun n => funext fun j => cells_eq bl3 s h.1.1 h.1.2 n j
  unfold z3 zc
  rw [e]
  rfl

theorem Phi_injective (s : S2) : Function.Injective (Phi s) := by
  rintro ⟨⟨⟨⟨t1, b1⟩, ⟨e1, b2⟩⟩, ⟨m2, u⟩⟩, m3⟩ ⟨⟨⟨⟨t1', b1'⟩, ⟨e1', b2'⟩⟩, ⟨m2', u'⟩⟩, m3'⟩ heq
  simp only [Phi, Prod.mk.injEq] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hx⟩ := heq
  have hu : u = u' := funext fun m => funext fun j => by
    have h0 : code (y2 s (m2, u) m j + 136) = code (y2 s (m2, u') m j + 136) :=
      congrFun hx (Sum.inl (m, 0), j)
    have h1 : code ((y2 s (m2, u) m j + 136) / 16) = code ((y2 s (m2, u') m j + 136) / 16) :=
      congrFun hx (Sum.inl (m, 1), j)
    have h := code_pair h0 h1
    have e := y2_eq s (m2, u) m j
    have e' := y2_eq s (m2, u') m j
    have a := (u m j).isLt
    have a' := (u' m j).isLt
    simp only at e e'
    exact Fin.ext (by omega)
  subst hu
  have hfld : ∀ (f : Fin (30 + 300)) (j : Fin 128),
      (mkWit (y2 s (m2, u)) ((t1, b1), (e1, b2))).fld f j
        = (mkWit (y2 s (m2, u)) ((t1', b1), (e1', b2))).fld f j := fun f j =>
    FieldDigits.enc16_injective (funext fun i => congrFun hx (Sum.inr (f, i), j))
  have he : e1 = e1' := funext fun f => funext fun j => by
    have h := hfld (Fin.castAdd 300 f) j
    simpa [mkWit] using h
  have ht : t1 = t1' := funext fun f => funext fun j => by
    have h := hfld (Fin.natAdd 30 f) j
    simpa [mkWit] using h
  rw [he, ht]

/-! ### Cardinalities -/

theorem card_key :
    (Fintype.card H3 : ℝ) * ((2 : ℝ) ^ 32) ^ 42240 = ((q : ℕ) : ℝ) ^ 42240 * (Fintype.card Hc : ℝ) := by
  have e3 : Fintype.card H3 = Fintype.card
      (((((Fin 300 → Fin 128 → Zq) × (Fin 384 → Zq)) × ((Fin 30 → Fin 128 → Zq) × (Fin 384 → Zq)))
        × ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
        × (Fin 12 → Fin (2 ^ 129))) := rfl
  rw [e3]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, ZMod.card,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num]
  generalize (2 : ℝ) = t
  generalize ((q : ℕ) : ℝ) = Q
  ring

theorem tv_card : 1 - (Fintype.card H3 : ℝ) / Fintype.card Hc ≤ 42240 * 99 / 2 ^ 32 := by
  have hpos : (0 : ℝ) < Fintype.card Hc := by exact_mod_cast Fintype.card_pos
  have hT : ((2 : ℝ) ^ 32) ^ 42240 ≠ 0 := by positivity
  have hr : (Fintype.card H3 : ℝ) / Fintype.card Hc = (((q : ℕ) : ℝ) / 2 ^ 32) ^ 42240 := by
    rw [div_pow, div_eq_div_iff hpos.ne' hT]
    exact card_key
  rw [hr]
  exact tv_bound _ (by norm_num [q])

/-! ### The decomposition of the coupled fold -/

/-- The centered digit of cell `n`, zero when `n` is not a digit cell. -/
def celXi (x : Cx × Fin 128 → Fin 16) (n : ℕ) (j : Fin 128) : ℝ :=
  ∑ t : Cx, if cellOf t = n then xi (x (t, j)) else 0

theorem celXi_cell (x : Cx × Fin 128 → Fin 16) (t : Cx) (j : Fin 128) :
    celXi x (cellOf t) j = xi (x (t, j)) := by
  unfold celXi
  rw [Fintype.sum_eq_single t]
  · rw [ite_eq_left rfl]
  · intro t' h
    rw [ite_eq_right fun e => h (cellOf_injective e)]

theorem celXi_none (x : Cx × Fin 128 → Fin 16) {n : ℕ} (h : ¬ ∃ t, cellOf t = n) (j : Fin 128) :
    celXi x n j = 0 := by
  unfold celXi
  exact sum_eq_zero fun t _ => by rw [ite_eq_right fun e => h ⟨t, e⟩]

/-- The content of cell `(r, e)` besides its centered digit. -/
def Mn (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
    (x : Cx × Fin 128 → Fin 16) (r : Fin 12) (e : Fin 512) (j : Fin 128) : ℝ :=
  ((cellsC bl s g x (r.val * 512 + e.val) j : ℤ) : ℝ) - celXi x (r.val * 512 + e.val) j

section MnFacts

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
  (x : Cx × Fin 128 → Fin 16) (r : Fin 12) (e : Fin 512) (j : Fin 128)

theorem Mn_xi {t : Cx} (ht : cellOf t = r.val * 512 + e.val) : Mn bl s g x r e j = -1 / 2 := by
  unfold Mn
  rw [← ht, cellsC_xi, celXi_cell]
  unfold xi
  push_cast
  ring

theorem Mn_top {m : Fin 1024} (hm : r.val * 512 + e.val = m.val * 3 + 2) :
    Mn bl s g x r e j
      = ((tau (z2f s g.1 m j) (x (Sum.inl (m, 0), j)) (x (Sum.inl (m, 1), j)) : ℤ) : ℝ) := by
  have hmm := m.isLt
  have hno : ¬ ∃ t, cellOf t = m.val * 3 + 2 := by
    rintro ⟨t, ht⟩
    exact not_top_cellOf t (by rw [ht]; constructor <;> omega)
  unfold Mn
  rw [hm, cellsC_top, celXi_none x hno, sub_zero]

theorem Mn_rest (h : 5712 ≤ r.val * 512 + e.val) :
    Mn bl s g x r e j = ((binC bl g.2 (r.val * 512 + e.val) j : ℤ) : ℝ) := by
  have hno : ¬ ∃ t, cellOf t = r.val * 512 + e.val := by
    rintro ⟨t, ht⟩
    exact absurd (cellOf_lt t) (by omega)
  unfold Mn
  rw [cellsC_rest _ _ _ _ _ h, celXi_none x hno, sub_zero]

end MnFacts

/-- Step 5c: `M_{r,e}` reads only the digit codes of the columns that `Rd e` allows. -/
theorem hMC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2) (e : Fin 512)
    (l : Cx × Fin 128) (hl : ¬ Rd e (colC l.1)) (x : Cx × Fin 128 → Fin 16) (d : Fin 16)
    (r : Fin 12) (j : Fin 128) :
    Mn bl s g (Function.update x l d) r e j = Mn bl s g x r e j := by
  have he := e.isLt
  rcases trich (r.val * 512 + e.val) with ⟨h1, h2⟩ | ⟨t, ht⟩ | h5
  · obtain ⟨m, hm⟩ : ∃ m : Fin 1024, r.val * 512 + e.val = m.val * 3 + 2 :=
      ⟨⟨(r.val * 512 + e.val) / 3, by omega⟩, by simp only; omega⟩
    have hne : ∀ i : Fin 2, (Sum.inl (m, i), j) ≠ l := by
      intro i hi
      apply hl
      rw [← hi]
      have hi01 : i.val = 0 ∨ i.val = 1 := by omega
      unfold Rd
      rcases hi01 with h0 | h0
      · right
        simp only [colC, cellOf, h0]
        omega
      · left
        simp only [colC, cellOf, h0]
        omega
    rw [Mn_top bl s g _ r e j hm, Mn_top bl s g _ r e j hm, Function.update_of_ne (hne 0),
      Function.update_of_ne (hne 1)]
  · rw [Mn_xi bl s g _ r e j ht, Mn_xi bl s g _ r e j ht]
  · rw [Mn_rest bl s g _ r e j h5, Mn_rest bl s g _ r e j h5]

theorem tm_eq (γ1 : Fin 12 → Fin (2 ^ 129)) (x : Cx × Fin 128 → Fin 16) (e : Fin 512)
    (k : Fin 128) :
    ∑ r : Fin 12, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ) * celXi x (r.val * 512 + e.val) j
      = ∑ i : Cx × Fin 128,
          if colC i.1 = e then (Lm (mk (γ1 (rowC i.1))) k i.2 : ℝ) * xi (x i) else 0 := by
  rw [Fintype.sum_prod_type]
  unfold celXi
  simp only [mul_sum]
  calc ∑ r : Fin 12, ∑ j : Fin 128, ∑ t : Cx, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0)
      = ∑ r : Fin 12, ∑ t : Cx, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) :=
        sum_congr rfl fun r _ => sum_comm
    _ = ∑ t : Cx, ∑ r : Fin 12, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) := sum_comm
    _ = ∑ t : Cx, ∑ j : Fin 128, ∑ r : Fin 12, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) :=
        sum_congr rfl fun t _ => sum_comm
    _ = ∑ t : Cx, ∑ j : Fin 128,
          if colC t = e then (Lm (mk (γ1 (rowC t))) k j : ℝ) * xi (x (t, j)) else 0 := by
        refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
        by_cases hc : colC t = e
        · rw [ite_eq_left hc, Fintype.sum_eq_single (rowC t)]
          · rw [ite_eq_left ((cell_iff t _ e).2 ⟨rfl, hc⟩)]
          · intro r hr
            rw [ite_eq_right fun h => hr ((cell_iff t r e).1 h).1.symm, mul_zero]
        · rw [ite_eq_right hc]
          exact sum_eq_zero fun r _ => by
            rw [ite_eq_right fun h => hc ((cell_iff t r e).1 h).2, mul_zero]

theorem zc_cast (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc)
    (e : Fin 512) (k : Fin 128) :
    ((zc bl s p (e, k) : ℤ) : ℝ) = Tm rowC colC p.1 p.2 e k + bm (Mn bl s) p.1 p.2 e k := by
  have h0 : zc bl s p (e, k)
      = ∑ r : Fin 12, ∑ j : Fin 128,
          Lm (mk (p.1.1 r)) k j * cellsC bl s p.1.2 p.2 (r.val * 512 + e.val) j := by
    unfold zc foldZ
    exact sum_congr rfl fun r _ => negMul_pack _ _ _
  have hc : ∀ (r : Fin 12) (j : Fin 128),
      ((cellsC bl s p.1.2 p.2 (r.val * 512 + e.val) j : ℤ) : ℝ)
        = celXi p.2 (r.val * 512 + e.val) j + Mn bl s p.1.2 p.2 r e j := fun r j => by
    unfold Mn
    ring
  rw [h0]
  push_cast
  simp only [hc, mul_add, sum_add_distrib]
  rw [tm_eq]
  rfl

theorem zc_norm (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc) :
    ∑ i : I3, wL i.2 * ((zc bl s p i : ℤ) : ℝ) ^ 2
      = ∑ e, ∑ k, wL k * (Tm rowC colC p.1 p.2 e k + bm (Mn bl s) p.1 p.2 e k) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun k _ => ?_
  rw [← zc_cast]

/-! ### Step 5d: the energy of the non-digit content -/

/-- The law of `G2`. -/
def Lam2 : FinProb G2 :=
  (pi fun _ : Fin 30 => Mk).prod fun _ => uniform ((Fin 384 → Zq) × (Fin 384 → Zq))

/-- The bound on the weighted energy of `M_{r,e}` by the kind of the cell. -/
def cv (κ : Fin 4) : ℝ :=
  if κ = 0 then 56 else if κ = 1 then 224 * (105744.4398224 / 65536 + 1 / 4)
  else if κ = 2 then 224 else 0

theorem cells2_mem (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    constructor <;> omega
  · constructor <;> norm_num

/-- `E z_2² ≤ 105,744.4398224` (`completeness.md` Lemma 7.3) under the law of `G2`. -/
theorem z2_sq (s : S2) (m : Fin 1024) (j : Fin 128) :
    Lam2.E (fun g => ((z2f s g.1 m j : ℤ) : ℝ) ^ 2) ≤ 105744.4398224 := by
  unfold Lam2
  rw [E_prod]
  simp only [E_const]
  have h := fold_sq_le j (fun r : Fin 30 => cells2 s (r.val * 1024 + m.val))
    (fun r j' => cells2_mem s _ j')
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by norm_num)))
  rfl

theorem top_cell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (r : Fin 12)
    (e : Fin 512) {m : Fin 1024} (hm : r.val * 512 + e.val = m.val * 3 + 2) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ 224 * (105744.4398224 / 65536 + 1 / 4) := by
  rw [E_sum]
  calc ∑ j, (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
          (fun p => wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ ∑ j, wL j * (105744.4398224 / 65536 + 1 / 4) := sum_le_sum fun j _ => ?_
    _ = 224 * (105744.4398224 / 65536 + 1 / 4) := by rw [← sum_mul, sum_wL]
  rw [E_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (wL_nonneg j)
  rw [E_prod]
  have hne : (Sum.inl (m, (0 : Fin 2)), j) ≠ ((Sum.inl (m, (1 : Fin 2)), j) : Cx × Fin 128) := by
    intro h
    have h' := Sum.inl.inj (Prod.mk.inj h).1
    exact absurd (Prod.mk.inj h').2 (by decide)
  have hin : ∀ g : G2, (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun x => Mn bl s g x r e j ^ 2)
      ≤ ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 / 65536 + 1 / 4 := by
    intro g
    simp only [Mn_top bl s g _ r e j hm]
    exact tau_mean hne (z2f s g.1 m j)
  refine (E_mono _ hin).trans ?_
  have hfun : (fun g : G2 => ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 / 65536 + 1 / 4)
      = fun g => 1 / 65536 * ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 + 1 / 4 := by
    funext g
    ring
  rw [hfun, E_add, E_const_mul, E_const]
  have := z2_sq s m j
  linarith

theorem cell_le (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (r : Fin 12)
    (e : Fin 512) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ cv (kind (r.val * 512 + e.val)) := by
  rcases trich (r.val * 512 + e.val) with ⟨h1, h2⟩ | ⟨t, ht⟩ | h5
  · obtain ⟨m, hm⟩ : ∃ m : Fin 1024, r.val * 512 + e.val = m.val * 3 + 2 :=
      ⟨⟨(r.val * 512 + e.val) / 3, by omega⟩, by simp only; omega⟩
    rw [kind_top h1 h2]
    exact (top_cell bl s r e hm).trans (le_of_eq (by norm_num [cv]))
  · rw [← ht, kind_cellOf]
    refine E_le_of_le _ fun p => ?_
    simp only [Mn_xi bl s p.1 p.2 r e _ ht]
    rw [← sum_mul, sum_wL]
    norm_num [cv]
  · by_cases h6 : r.val * 512 + e.val < 5904
    · rw [kind_bin h5 h6]
      refine E_le_of_le _ fun p => ?_
      simp only [Mn_rest bl s p.1 p.2 r e _ h5]
      calc ∑ j, wL j * ((binC bl p.1.2 (r.val * 512 + e.val) j : ℤ) : ℝ) ^ 2
          ≤ ∑ j, wL j * 1 := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast binC_sq bl j p.1.2 h5) (wL_nonneg j)
        _ = cv 2 := by
            simp only [mul_one, sum_wL]
            norm_num [cv]
    · have h7 : 5904 ≤ r.val * 512 + e.val := by omega
      rw [kind_zero h7]
      refine E_le_of_le _ fun p => ?_
      have hz : ∀ j, Mn bl s p.1 p.2 r e j = 0 := fun j => by
        rw [Mn_rest bl s p.1 p.2 r e j h5, binC_zero bl j p.1.2 h7, Int.cast_zero]
      simp only [hz]
      norm_num [cv]

/-- The number of cells of kind `κ` in fold column `e`. -/
def kc (κ : Fin 4) (e : Fin 512) : ℕ :=
  #(univ.filter fun r : Fin 12 => kind (r.val * 512 + e.val) = κ)

theorem kc_sum0 : ∑ e : Fin 512, kc 0 e = 4688 := by decide +kernel

theorem kc_sum1 : ∑ e : Fin 512, kc 1 e = 1024 := by decide +kernel

theorem kc_sum2 : ∑ e : Fin 512, kc 2 e = 192 := by decide +kernel

theorem hSC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by
  refine (le_of_eq (E_sum _ (fun (e : Fin 512) (p : G2 × (Cx × Fin 128 → Fin 16)) =>
    ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2))).trans ?_
  calc ∑ e : Fin 512, (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
          (fun p => ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ ∑ e : Fin 512, ∑ r : Fin 12, cv (kind (r.val * 512 + e.val)) :=
        sum_le_sum fun e _ =>
          (le_of_eq (E_sum _ (fun (r : Fin 12) (p : G2 × (Cx × Fin 128 → Fin 16)) =>
            ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2))).trans
            (sum_le_sum fun r _ => cell_le bl s r e)
    _ = ∑ e : Fin 512, ∑ κ : Fin 4, (kc κ e : ℝ) * cv κ :=
        sum_congr rfl fun e _ => sum_fiber (fun r : Fin 12 => kind (r.val * 512 + e.val)) cv
    _ = ∑ κ : Fin 4, ((∑ e : Fin 512, kc κ e : ℕ) : ℝ) * cv κ := by
        rw [sum_comm]
        refine sum_congr rfl fun κ _ => ?_
        rw [Nat.cast_sum, sum_mul]
    _ = 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by
        have c0 : cv 0 = 56 := by norm_num [cv]
        have c1 : cv 1 = 224 * (105744.4398224 / 65536 + 1 / 4) := by norm_num [cv]
        have c2 : cv 2 = 224 := by norm_num [cv]
        have c3 : cv 3 = 0 := by norm_num [cv]
        rw [Fin.sum_univ_four, kc_sum0, kc_sum1, kc_sum2, c0, c1, c2, c3, mul_zero]
        norm_num

/-! ### Steps 4 and 5 for the model's L3 fold -/

/-- The coupled law: every coordinate of `Hc` uniform and independent. -/
def muC : FinProb Hc :=
  ((pi fun _ : Fin 12 => Mk).prod fun _ => Lam2).prod
    fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)

theorem muC_uniform : muC = uniform Hc := by
  unfold muC Lam2 Mk
  simp only [pi_eq_piD, piD_uniform, prod_uniform]

/-- **Lemma 5.4, Steps 4 and 5, on the model.** For every binary layout and every legal `S_2`,
the L3 fold `z_3` is within total variation `42,240 · 99 / 2^32` of a fold `z'` with
`‖z'‖²_w = 1,210,582,240 + X + Qr`, `E X = 0`, `‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Qr ≥ 0`
and `E Qr ≤ 39,879,985.98`. -/
theorem normLaw_z3 (bl3 : BinLay) (s : S2) : NormLaw (z3 bl3 s) := by
  obtain ⟨X, Qr, hN, hQ0, hX0, hX2, hQ⟩ := core rowC colC (Mn bl3 s) Lam2 card_Cx count_le hmC
    hinjC Rd hirrC hnC (hMC bl3 s) (hSC bl3 s)
  refine ⟨Hc, inferInstance, muC, zc bl3 s, X, Qr, ?_, ?_, hQ0, hX0, hX2, hQ⟩
  · intro f hf0 hf1
    rw [muC_uniform]
    have h1 : (uniform H3).E (fun h => f (z3 bl3 s h))
        = (uniform H3).E (fun h => (fun p => f (zc bl3 s p)) (Phi s h)) := by
      simp only [z3_eq]
    rw [h1]
    refine (coupling_inj (Phi s) (Phi_injective s) (fun p => f (zc bl3 s p)) (fun p => hf0 _)
      (fun p => hf1 _)).trans ?_
    have := tv_card
    linarith
  · intro p
    rw [zc_norm]
    exact hN p

/-- **Row T_4in** (`completeness-v2.md` Lemma 5.4): `Pr[𝔈_4] ≤ 0.089525291961` for every
`E*_4 ≥ 3375362830429151595/137438950304`, with no hypothesis left. -/
theorem row4in {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    Row4in e4 0.089525291961 := by
  have hf : f32 = FieldDigits.fE 32 7 := rfl
  refine row4in_of_normLaw ?_ ?_ ?_ normLaw_z3 he4
  · rw [hf, FieldDigits.mean32]
    rfl
  · rw [hf, FieldDigits.var32]
    unfold FieldDigits.vf32 FieldDigits.mf32
    norm_num
  · intro v
    rw [hf]
    exact FieldDigits.fE_le_32 v

end L3

end AkitaOffset

end

#print axioms AkitaOffset.L3.core
#print axioms AkitaOffset.L3.Phi_injective
#print axioms AkitaOffset.L3.tv_card
#print axioms AkitaOffset.L3.hSC
#print axioms AkitaOffset.L3.normLaw_z3
#print axioms AkitaOffset.L3.row4in

