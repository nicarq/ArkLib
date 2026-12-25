import Mathlib

/-! The L4 entry row `T_4in` of `offset/completeness-v2.md` Lemma 5.4 (H-plane concentration).

The blocks `OffsetDigit`, `Chain` (first part), `AkitaOffset.uniformPr`, `Bernstein` and `Chain`
(second part) restate `offset/lean/OffsetDigits.lean`, `offset/swarm/s15-lean-probability/Chain.lean`,
`offset/lean-plan/Target.lean` and `offset/lean-plan/Bernstein.lean` with identical text, because
`lean-check.sh` checks one file. `l4entry/build.sh` copies them. -/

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

#print axioms Chain.FinProb.E_quadForm
#print axioms Chain.FinProb.E_quadForm_sq
#print axioms Chain.FinProb.E_cross
#print axioms Chain.FinProb.E_cross_sq
#print axioms Chain.FinProb.normX_mean
#print axioms Chain.FinProb.normX_sq
#print axioms AkitaOffset.L4.lowSq_mean
#print axioms AkitaOffset.L4.lowSq_var
#print axioms AkitaOffset.L4.topSq_mean_le
#print axioms AkitaOffset.L4.topSq_var_le
#print axioms AkitaOffset.L4.entry_abstract
#print axioms AkitaOffset.L4.tail_F_le
#print axioms AkitaOffset.L4.parts_sum
#print axioms AkitaOffset.L4.field_units
#print axioms AkitaOffset.L4.entry_C1
#print axioms AkitaOffset.L4.lemma54_coupled
#print axioms AkitaOffset.C1.pack_sq
#print axioms AkitaOffset.C1.energy4_le
#print axioms AkitaOffset.C1.E4_le
#print axioms AkitaOffset.C1.row4in_of_normLaw
