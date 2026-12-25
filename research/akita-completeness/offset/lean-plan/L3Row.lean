import Mathlib

/-! The L3 row `π_3` of the abort bound: `AkitaOffset.C1.Row3 0.119194` (`offset/hr.md` Section 3,
Lemmas 3.1, 3.2, 3.3 and Theorem 3.6) for the model of `Model.lean`, from the kernel facts of
`Pi3Rows.lean`, which enter as the structure `Pi3.Pi3Kernel`.

`lean-check.sh` checks one file, so `l3row/build.sh` copies these blocks with identical text:
`Model.lean` up to `Row3`, namespace `TopRows` of `TopRows.lean`, namespace `ColexLaw` of
`Colex.lean`, `FieldDigits.lean` up to `digit16_mem`, `packenergy/part1_pack.lean` up to
`pack128_w`, and from `Pi3Rows.lean` the definitions that its final statements mention together
with those statements (`l3row/extract_pi3.py`). The new text starts at `namespace L3Row`. -/

section ModelBlock

open Finset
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
end Chain

namespace OffsetDigit

/-- Half of the base, `h = b / 2`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit `((x + h) mod b) - h`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Top digit, so that `x = lowDigit b x + b * top b x`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

end OffsetDigit

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- PLACEHOLDER (slice M1). The abstract model of the F′ fold chain at C1 under policy P_256 in
the ideal-offset model M\* of `completeness-final.md` Section 1.1. -/
structure FoldChainModel where
  /-- Admitted requests: a legal root witness with the data that `𝒢` fixes. -/
  Request : Type
  /-- The oracle answers outside every root phase. -/
  Pre : Type
  /-- The oracle answers of one root phase: mask words, proof-of-work words, pool candidates,
  offsets and the fallback table, indexed by stage, attempt, site and coordinate. -/
  Phase : Type
  /-- The proof string. -/
  Proof : Type
  [fintypePre : Fintype Pre]
  [fintypePhase : Fintype Phase]
  /-- P_256 as a function of the request and of all answers; `none` is abort. -/
  run : Request → Pre → (Fin 256 → Phase) → Option Proof

attribute [instance] FoldChainModel.fintypePre FoldChainModel.fintypePhase

/-- The per-chain bound of `completeness-final.md` Section 7. -/
def B : ℝ := 0.451487605665

/-- The proof-of-work term of Section 6.4. -/
def epsPow : ℝ := 6419200 * Real.exp (-128)

/-- The capped-sampler term of Lemma 1.1. -/
def epsSamp : ℝ := 91652480 * (99 / 2 ^ 32) ^ 8

/-- The digest-collision term of Lemma 1.1 at the count of Lemma 1.2(c). -/
def epsColl : ℝ := 4465382391808 ^ 2 / 2 ^ 257

/-- **Target of scope S1, abort bound in M\*.** Every answer is uniform and the answers of
different root phases are independent, so the space is the uniform law on a product. -/
def AbortBoundIdeal (M : FoldChainModel) : Prop :=
  ∀ x : M.Request, ∀ [DecidablePred fun ω : M.Pre × (Fin 256 → M.Phase) => M.run x ω.1 ω.2 = none],
    uniformPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none) ≤ B ^ 256 + epsPow

/-- PLACEHOLDER (slice M2). The same chain with the concrete offset derivation of model M: the
side digest oracle, the offset stream oracle keyed by digests, and the capped sampler. -/
structure DerivedChainModel extends FoldChainModel where
  /-- The answers of the side digest oracle and of the offset oracle that the run reads. -/
  Derive : Type
  [fintypeDerive : Fintype Derive]
  /-- P_256 with offsets derived through the side digest. -/
  runDerived : Request → Pre → Derive → (Fin 256 → Phase) → Option Proof

attribute [instance] DerivedChainModel.fintypeDerive

/-- **Target of scope S1, Theorem 8.1 at C1 with `M_0 = 0`.** -/
def AbortBound (M : DerivedChainModel) : Prop :=
  ∀ x : M.Request,
    ∀ [DecidablePred fun ω : M.Pre × M.Derive × (Fin 256 → M.Phase) =>
      M.runDerived x ω.1 ω.2.1 ω.2.2 = none],
    uniformPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
      (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none) ≤ B ^ 256 + epsPow + epsSamp + epsColl

/-! ## Uniform probability: tools -/

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

theorem uniformPr_eq_uPr {α : Type} [Fintype α] (A : α → Prop) [DecidablePred A] :
    uniformPr α A = uPr α A := by
  unfold uPr uniformPr
  congr!

section Tools

variable {α β : Type} [Fintype α] [Fintype β]

theorem uPr_def (A : α → Prop) : uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

theorem uPr_mono {A B : α → Prop} (h : ∀ a, A a → B a) : uPr α A ≤ uPr α B := by
  rw [uPr_def, uPr_def]
  have hc : #(univ.filter A) ≤ #(univ.filter B) :=
    card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h a ha
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem uPr_congr {A B : α → Prop} (h : ∀ a, A a ↔ B a) : uPr α A = uPr α B :=
  le_antisymm (uPr_mono fun a => (h a).1) (uPr_mono fun a => (h a).2)

theorem uPr_nonneg (A : α → Prop) : 0 ≤ uPr α A := by
  rw [uPr_def]
  positivity

theorem uPr_false : uPr α (fun _ => False) = 0 := by
  simp [uPr_def]

theorem uPr_or_le (A B : α → Prop) : uPr α (fun a => A a ∨ B a) ≤ uPr α A + uPr α B := by
  simp only [uPr_def]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
  exact ha

theorem uPr_le_add_of_imp {A B C : α → Prop} (h : ∀ a, A a → B a ∨ C a) :
    uPr α A ≤ uPr α B + uPr α C :=
  (uPr_mono h).trans (uPr_or_le B C)

/-- A finite probability space whose weights are all `1 / card` gives the uniform probability. -/
theorem Pr_eq_uPr_of_const (P : Chain.FinProb α) (h : ∀ a, P.w a = 1 / Fintype.card α)
    (A : α → Prop) : P.Pr A = uPr α A := by
  unfold Chain.FinProb.Pr Chain.FinProb.E
  simp only [h, uPr_def]
  rw [← mul_sum, sum_boole, one_div, inv_mul_eq_div]

/-- The uniform law as a `Chain.FinProb`. -/
def unif (α : Type) [Fintype α] [Nonempty α] : Chain.FinProb α where
  w _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_one := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact_mod_cast Fintype.card_ne_zero

theorem unif_Pr [Nonempty α] (A : α → Prop) : (unif α).Pr A = uPr α A :=
  Pr_eq_uPr_of_const _ (fun _ => rfl) A

/-- The uniform law on `G × (Fin N → D)` is `Chain.chainSpace` of uniform laws. This is the
product shape of completeness-v2.md Lemma 4.2. -/
theorem chainSpace_unif_Pr [Nonempty α] [Nonempty β] (N : ℕ) (A : α × (Fin N → β) → Prop) :
    (Chain.chainSpace (unif α) fun (_ : Fin N) (_ : α) => unif β).Pr A
      = uPr (α × (Fin N → β)) A := by
  refine Pr_eq_uPr_of_const _ (fun p => ?_) A
  simp only [Chain.chainSpace, Chain.FinProb.prod, Chain.FinProb.pi, unif, prod_const, card_univ,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow]
  rw [one_div_pow, one_div_mul_one_div]

theorem uPr_prod_le [Nonempty α] [Nonempty β] {A : α × β → Prop} {c : ℝ}
    (h : ∀ a, uPr β (fun b => A (a, b)) ≤ c) : uPr (α × β) A ≤ c := by
  have hw : ∀ p, ((unif α).prod fun _ => unif β).w p = 1 / Fintype.card (α × β) := by
    intro p
    simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
    rw [one_div_mul_one_div]
  rw [← Pr_eq_uPr_of_const _ hw, Chain.FinProb.Pr_prod]
  refine (unif α).E_le_of_le fun a => ?_
  rw [unif_Pr]
  exact h a

theorem uPr_or_bound {A B : α → Prop} {a b : ℝ} (ha : uPr α A ≤ a) (hb : uPr α B ≤ b) :
    uPr α (fun p => A p ∨ B p) ≤ a + b :=
  (uPr_or_le A B).trans (add_le_add ha hb)

/-- Finite union bound. -/
theorem uPr_exists_le [Nonempty α] {ι : Type} [Fintype ι] (A : ι → α → Prop) :
    uPr α (fun a => ∃ i, A i a) ≤ ∑ i, uPr α (A i) := by
  rw [← unif_Pr]
  refine ((unif α).Pr_exists_le A).trans_eq ?_
  simp only [unif_Pr]

/-- A map all of whose fibres have the same positive size. -/
def Bal (f : α → β) : Prop := ∃ c : ℕ, 0 < c ∧ ∀ y, #(univ.filter fun x => f x = y) = c

/-- The image of the uniform law under a balanced map is uniform. -/
theorem Bal.uPr {f : α → β} (hf : Bal f) (A : β → Prop) :
    uPr α (fun x => A (f x)) = uPr β A := by
  obtain ⟨c, hc, h⟩ := hf
  have h1 : Fintype.card α = Fintype.card β * c := by
    have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun x _ => mem_univ _
    simp only [h, sum_const, card_univ, smul_eq_mul] at h0
    exact h0
  have h2 : #(univ.filter fun x => A (f x)) = #(univ.filter A) * c := by
    have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun x => A (f x))
      (t := univ.filter A) fun x hx => by simpa using hx
    rw [h0]
    have h3 : ∀ y ∈ univ.filter A,
        #((univ.filter fun x => A (f x)).filter fun x => f x = y) = c := by
      intro y hy
      rw [← h y]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      constructor
      · exact fun hx => hx.2
      · intro hx
        exact ⟨by rw [hx]; exact hy, hx⟩
    rw [sum_congr rfl h3, sum_const, smul_eq_mul]
  rw [uPr_def, uPr_def, h1, h2]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast hc.ne')

omit [Fintype β] in
theorem bal_equiv (e : α ≃ β) : Bal e :=
  ⟨1, one_pos, fun y => by
    rw [card_eq_one]
    refine ⟨e.symm y, ?_⟩
    ext x
    simp [Equiv.eq_symm_apply]⟩

omit [Fintype β] in
theorem bal_id : Bal (id : α → α) := bal_equiv (Equiv.refl α)

theorem bal_fst [Nonempty β] : Bal (Prod.fst : α × β → α) :=
  ⟨Fintype.card β, Fintype.card_pos, fun a => by
    have h : (univ.filter fun p : α × β => p.1 = a) = ({a} : Finset α) ×ˢ (univ : Finset β) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h, card_product, card_singleton, one_mul, card_univ]⟩

theorem bal_snd [Nonempty α] : Bal (Prod.snd : α × β → β) :=
  ⟨Fintype.card α, Fintype.card_pos, fun b => by
    have h : (univ.filter fun p : α × β => p.2 = b) = (univ : Finset α) ×ˢ ({b} : Finset β) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h, card_product, card_singleton, mul_one, card_univ]⟩

theorem Bal.comp {γ : Type} [Fintype γ] {g : β → γ} {f : α → β} (hg : Bal g) (hf : Bal f) :
    Bal fun x => g (f x) := by
  obtain ⟨cf, hcf, hf⟩ := hf
  obtain ⟨cg, hcg, hg⟩ := hg
  refine ⟨cg * cf, Nat.mul_pos hcg hcf, fun z => ?_⟩
  have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun x => g (f x) = z)
    (t := univ.filter fun y => g y = z) fun x hx => by simpa using hx
  rw [h0]
  have h3 : ∀ y ∈ univ.filter (fun y => g y = z),
      #((univ.filter fun x => g (f x) = z).filter fun x => f x = y) = cf := by
    intro y hy
    rw [← hf y]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [hx]; exact hy, hx⟩
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, hg z]

omit [Fintype β] in
theorem Bal.prodMap {α' β' : Type} [Fintype α'] {f : α → β} {g : α' → β'}
    (hf : Bal f) (hg : Bal g) : Bal (Prod.map f g) := by
  obtain ⟨cf, hcf, hf⟩ := hf
  obtain ⟨cg, hcg, hg⟩ := hg
  refine ⟨cf * cg, Nat.mul_pos hcf hcg, fun y => ?_⟩
  rw [← hf y.1, ← hg y.2, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp [Prod.ext_iff]

end Tools

section PiTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type} [∀ i, Fintype (W i)]
  [∀ i, Nonempty (W i)]

theorem bal_eval (h : ι) : Bal (fun ω : ∀ i, W i => ω h) :=
  (bal_fst (α := W h) (β := ∀ j : {j // j ≠ h}, W j)).comp (bal_equiv (Equiv.piSplitAt h W))

theorem bal_eval2 (a b : ι) (hab : b ≠ a) : Bal (fun ω : ∀ i, W i => (ω a, ω b)) :=
  (Bal.prodMap (bal_id (α := W a)) (bal_eval (W := fun j : {j // j ≠ a} => W j) ⟨b, hab⟩)).comp
    (bal_equiv (Equiv.piSplitAt a W))

/-- Coordinates in `J` from `ω`, the others from `ω₀`. -/
def merge (J : ι → Prop) (ω ω₀ : ∀ i, W i) : ∀ i, W i := fun i => if J i then ω i else ω₀ i

/-- Conditioning on the coordinates outside `J`: a bound that holds for every value of those
coordinates holds on average. -/
theorem uPr_merge_le (J : ι → Prop) {A : (∀ i, W i) → Prop} {c : ℝ}
    (h : ∀ ω₀, uPr (∀ i, W i) (fun ω => A (merge J ω ω₀)) ≤ c) : uPr (∀ i, W i) A ≤ c := by
  have h1 : uPr ((∀ i, W i) × (∀ i, W i)) (fun p => A (merge J p.2 p.1)) ≤ c :=
    uPr_prod_le (A := fun p => A (merge J p.2 p.1)) fun ω₀ => h ω₀
  let σ : ((∀ i, W i) × (∀ i, W i)) ≃ ((∀ i, W i) × (∀ i, W i)) :=
    Function.Involutive.toPerm (fun p => (merge J p.2 p.1, merge J p.1 p.2)) (by
      intro p
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : J i <;>
        simp [merge, hi])
  have h2 : uPr ((∀ i, W i) × (∀ i, W i)) (fun p => A (merge J p.2 p.1)) = uPr (∀ i, W i) A :=
    ((bal_fst (α := ∀ i, W i) (β := ∀ i, W i)).comp (bal_equiv σ)).uPr A
  rw [← h2]
  exact h1

end PiTools

/-! ## A chain of seven retry stages

`Spec` is the shape of policy P_256 and of the candidate chain of completeness-v2.md Section 4,
with the types and the stage functions as parameters. Everything proved here is deterministic or
is a statement about uniform laws on products. `C1Spec` below instantiates it. -/

/-- The outcome of a part of one root phase. -/
inductive Res (α : Type) : Type
  /-- A proof-of-work search found no counter: P_256 aborts. -/
  | powFail : Res α
  /-- A rejection, an exhausted stage, a zero tensor factor or a field pool failure: P_256 goes
  to the next root phase. -/
  | fail : Res α
  | ok : α → Res α

namespace Res

def bind {α β : Type} : Res α → (α → Res β) → Res β
  | powFail, _ => powFail
  | fail, _ => fail
  | ok a, k => k a

/-- `r` has failed, or `r` and `r'` agree. -/
def Follows {α : Type} (r r' : Res α) : Prop := r = fail ∨ r = r'

theorem Follows.bind {α β : Type} {r r' : Res α} {k k' : α → Res β} (h : Follows r r')
    (hk : ∀ a, Follows (k a) (k' a)) : Follows (r.bind k) (r'.bind k') := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · cases r with
    | powFail => exact Or.inr rfl
    | fail => exact Or.inl rfl
    | ok a => exact hk a

end Res

/-- Attempts `0, 1, ...` in order: a failed proof-of-work search stops everything, a rejected
attempt moves on, and the first admitted attempt is kept. -/
def scan {σ : Type} : (K : ℕ) → (Fin K → Prop) → (Fin K → Option σ) → Res σ
  | 0, _, _ => .fail
  | K + 1, pw, t =>
    if pw 0 then
      match t 0 with
      | some s => .ok s
      | none => scan K (fun k => pw k.succ) (fun k => t k.succ)
    else .powFail

/-- The first admitted attempt, with the proof-of-work searches left out. -/
def firstSome {σ : Type} : (K : ℕ) → (Fin K → Option σ) → Option σ
  | 0, _ => none
  | K + 1, t =>
    match t 0 with
    | some s => some s
    | none => firstSome K (fun k => t k.succ)

theorem scan_ok {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ) (s : σ),
    scan K pw t = .ok s → firstSome K t = some s
  | 0, _, _, _, h => by simp [scan] at h
  | K + 1, pw, t, s, h => by
    unfold scan at h
    unfold firstSome
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp only [Res.ok.injEq] at h
        simp [h]
      | none =>
        rw [ht] at h
        exact scan_ok K _ _ s h
    · simp only [hp, ↓reduceIte] at h
      simp at h

theorem scan_fail {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ),
    scan K pw t = .fail → firstSome K t = none
  | 0, _, _, _ => rfl
  | K + 1, pw, t, h => by
    unfold scan at h
    unfold firstSome
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp at h
      | none =>
        rw [ht] at h
        exact scan_fail K _ _ h
    · simp only [hp, ↓reduceIte] at h
      simp at h

theorem scan_powFail {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ),
    scan K pw t = .powFail → ∃ k, ¬ pw k
  | 0, _, _, h => by simp [scan] at h
  | K + 1, pw, t, h => by
    unfold scan at h
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp at h
      | none =>
        rw [ht] at h
        obtain ⟨k, hk⟩ := scan_powFail K _ _ h
        exact ⟨k.succ, hk⟩
    · exact ⟨0, hp⟩

theorem firstSome_none {σ : Type} : ∀ (K : ℕ) (t : Fin K → Option σ),
    firstSome K t = none → ∀ k, t k = none
  | 0, _, _, k => k.elim0
  | K + 1, t, h, k => by
    unfold firstSome at h
    cases ht : t 0 with
    | some s' =>
      rw [ht] at h
      simp at h
    | none =>
      rw [ht] at h
      refine Fin.cases ht (fun j => ?_) k
      exact firstSome_none K _ h j

theorem firstSome_some {σ : Type} : ∀ (K : ℕ) (t : Fin K → Option σ) (s : σ),
    firstSome K t = some s → ∃ k, t k = some s
  | 0, _, _, h => by simp [firstSome] at h
  | K + 1, t, s, h => by
    unfold firstSome at h
    cases ht : t 0 with
    | some s' =>
      rw [ht] at h
      exact ⟨0, ht.trans h⟩
    | none =>
      rw [ht] at h
      obtain ⟨k, hk⟩ := firstSome_some K _ s h
      exact ⟨k.succ, hk⟩

theorem firstSome_one {σ : Type} (o : Option σ) : firstSome 1 (fun _ => o) = o := by
  cases o <;> rfl

/-- One attempt at index 0 is followed by the scan of all attempts. -/
theorem scan_one_follows {σ : Type} (K : ℕ) (pw : Fin (K + 1) → Prop)
    (t : Fin (K + 1) → Option σ) :
    Res.Follows (scan 1 (fun _ => pw 0) (fun _ => t 0)) (scan (K + 1) pw t) := by
  unfold scan
  by_cases hp : pw 0
  · simp only [hp, ↓reduceIte]
    cases t 0 with
    | some s => exact Or.inr rfl
    | none => exact Or.inl rfl
  · simp only [hp, ↓reduceIte]
    exact Or.inr rfl

/-- P_256 over a list of root phases: abort on a proof-of-work failure, go on after a failed
phase, output the proof of the first completed phase. -/
def runList {α : Type} : List (Res α) → Option α
  | [] => none
  | .powFail :: _ => none
  | .fail :: l => runList l
  | .ok a :: _ => some a

/-- P_256 reaches a root phase in which a proof-of-work search fails. -/
def powHit {α : Type} : List (Res α) → Prop
  | [] => False
  | .powFail :: _ => True
  | .fail :: l => powHit l
  | .ok _ :: _ => False

theorem runList_none {α : Type} : ∀ l : List (Res α),
    runList l = none → powHit l ∨ ∀ r ∈ l, r = .fail
  | [], _ => Or.inr fun _ h => by simp at h
  | .powFail :: _, _ => Or.inl trivial
  | .fail :: l, h => by
    rcases runList_none l h with h1 | h1
    · exact Or.inl h1
    · refine Or.inr fun r hr => ?_
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact h1 r hr
  | .ok a :: _, h => by simp [runList] at h

theorem powHit_mem {α : Type} : ∀ l : List (Res α), powHit l → Res.powFail ∈ l
  | [], h => h.elim
  | .powFail :: _, _ => List.mem_cons_self
  | .fail :: l, h => List.mem_cons_of_mem _ (powHit_mem l h)
  | .ok _ :: _, h => h.elim

/-- The shape of the F′ fold chain: seven stages `h = 0, ..., 6` (L0 to L5 and T). -/
structure Spec where
  /-- Admitted requests, with the data the request fixes. -/
  Req : Type
  /-- Oracle answers outside every root phase. -/
  Pre : Type
  /-- Answers of one root phase that are not attached to a fold attempt: the once-only
  proof-of-work searches and the field challenge messages. -/
  Front : Type
  /-- `St h` is the stage input `S_h`; `St 7` is the kept terminal response. -/
  St : ℕ → Type
  /-- The `Z_q` offsets drawn after stage `h − 1` and before the attempts of stage `h`. -/
  Ph : ℕ → Type
  /-- The proof-of-work answers of one attempt of stage `h`. -/
  Pw : ℕ → Type
  /-- The other answers of one attempt of stage `h`: challenge message and response offset. -/
  At : ℕ → Type
  /-- Stage `h` has `Kx h + 1` attempts. -/
  Kx : ℕ → ℕ
  /-- The candidate chain makes one attempt at stage `h`, at index 0. -/
  one : ℕ → Prop
  init : Req → Pre → Front → St 0
  /-- The once-only sites between stage `h − 1` and the attempts of stage `h`, in order. -/
  block : ℕ → Front → Res Unit
  /-- Some once-only proof-of-work search of the phase fails. -/
  frontPow : Front → Prop
  /-- Some tensor factor of the phase is zero or some field pool of the phase runs out. -/
  frontZF : Front → Prop
  block_pow : ∀ h f, block h f = .powFail → frontPow f
  block_fail : ∀ h f, block h f = .fail → frontZF f
  /-- The search of an attempt finds a counter. -/
  powOK : (h : ℕ) → Pw h → Prop
  /-- The tests of an attempt other than its proof of work, and the next stage input. -/
  step : (h : ℕ) → Req → Pre → Front → St h → Ph h → At h → Option (St (h + 1))
  [fPre : Fintype Pre]
  [nPre : Nonempty Pre]
  [fFront : Fintype Front]
  [nFront : Nonempty Front]
  [fPh : ∀ h, Fintype (Ph h)]
  [nPh : ∀ h, Nonempty (Ph h)]
  [fPw : ∀ h, Fintype (Pw h)]
  [nPw : ∀ h, Nonempty (Pw h)]
  [fAt : ∀ h, Fintype (At h)]
  [nAt : ∀ h, Nonempty (At h)]

attribute [instance] Spec.fPre Spec.nPre Spec.fFront Spec.nFront Spec.fPh Spec.nPh Spec.fPw
  Spec.nPw Spec.fAt Spec.nAt

namespace Spec

variable (M : Spec)

/-- The answers of stage `h` in one root phase: `Φ_h`, then the proof-of-work answers and the
other answers of each attempt. -/
abbrev W (h : ℕ) : Type := M.Ph h × (Fin (M.Kx h + 1) → M.Pw h) × (Fin (M.Kx h + 1) → M.At h)

/-- The stage answers of one root phase. -/
abbrev Om : Type := (h : Fin 7) → M.W h

/-- All answers of one root phase. -/
abbrev Phase : Type := M.Front × M.Om

variable (x : M.Req) (g : M.Pre) (f : M.Front)

/-- The outcome of attempt `k` of stage `h` on input `s`, without its proof of work. -/
def tests (h : ℕ) (s : M.St h) (w : M.W h) (k : Fin (M.Kx h + 1)) : Option (M.St (h + 1)) :=
  M.step h x g f s w.1 (w.2.2 k)

/-- The stage input the candidate chain keeps at stage `h`, proof of work left out. -/
def kept (h : ℕ) (s : M.St h) (w : M.W h) : Option (M.St (h + 1)) :=
  if M.one h then M.tests x g f h s w 0 else firstSome _ (M.tests x g f h s w)

/-- Stage `h` of P_256. -/
def stageP (h : ℕ) (s : M.St h) (w : M.W h) : Res (M.St (h + 1)) :=
  (M.block h f).bind fun _ => scan _ (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)

/-- Stage `h` of the candidate chain. -/
def stageC (h : ℕ) (s : M.St h) (w : M.W h) : Res (M.St (h + 1)) :=
  (M.block h f).bind fun _ =>
    if M.one h then scan 1 (fun _ => M.powOK h (w.2.1 0)) (fun _ => M.tests x g f h s w 0)
    else scan _ (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)

/-- P_256 inside one root phase, through stage `h − 1`. -/
def runP : (h : ℕ) → h ≤ 7 → M.Om → Res (M.St h)
  | 0, _, _ => .ok (M.init x g f)
  | h + 1, hh, ω =>
    (runP h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.stageP x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

/-- The candidate chain through stage `h − 1`. -/
def runC : (h : ℕ) → h ≤ 7 → M.Om → Res (M.St h)
  | 0, _, _ => .ok (M.init x g f)
  | h + 1, hh, ω =>
    (runC h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.stageC x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

/-- The stage input `S_h` of the candidate chain with every proof of work, tensor factor and
field pool left out: `some s` on the event that the chain's tests pass through stage `h − 1`. -/
def reach : (h : ℕ) → h ≤ 7 → M.Om → Option (M.St h)
  | 0, _, _ => some (M.init x g f)
  | h + 1, hh, ω =>
    (reach h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.kept x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

theorem stageC_follows (h : ℕ) (s : M.St h) (w : M.W h) :
    Res.Follows (M.stageC x g f h s w) (M.stageP x g f h s w) := by
  unfold stageC stageP
  refine Res.Follows.bind (Or.inr rfl) fun _ => ?_
  by_cases ho : M.one h
  · simp only [ho, ↓reduceIte]
    exact scan_one_follows (M.Kx h) (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)
  · simp only [ho, ↓reduceIte]
    exact Or.inr rfl

theorem runC_follows : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    Res.Follows (M.runC x g f h hh ω) (M.runP x g f h hh ω)
  | 0, _, _ => Or.inr rfl
  | h + 1, hh, ω => by
    unfold runC runP
    exact Res.Follows.bind (runC_follows h _ ω) fun s => M.stageC_follows x g f h s _

/-- One root phase of P_256. -/
def phaseP (p : M.Phase) : Res (M.St 7) := M.runP x g p.1 7 le_rfl p.2

/-- The candidate chain `chain_n` of completeness-v2.md Section 4 on the answers of its root
phase. `Res.fail` is the event `R_n`: the chain fails with no proof-of-work failure before. -/
def chain (p : M.Phase) : Res (M.St 7) := M.runC x g p.1 7 le_rfl p.2

/-- P_256 with `N` root phases; `none` is abort. -/
def run (N : ℕ) (ω : Fin N → M.Phase) : Option (M.St 7) :=
  runList (List.ofFn fun n => M.phaseP x g (ω n))

/-- The event `Pow`: a proof-of-work search that P_256 performs fails. -/
def Pow (N : ℕ) (ω : Fin N → M.Phase) : Prop :=
  powHit (List.ofFn fun n => M.phaseP x g (ω n))

/-- **completeness-v2.md Lemma 4.1 (inclusion).** If P_256 aborts, a proof-of-work search of
P_256 failed or every candidate chain failed. The event `Pre` is empty in the model: no oracle
answer is read before the root loop except through `Pre`-measurable data (`M_0 = 0`, K5). -/
theorem inclusion (N : ℕ) (ω : Fin N → M.Phase) (h : M.run x g N ω = none) :
    M.Pow x g N ω ∨ ∀ n, M.chain x g (ω n) = .fail := by
  rcases runList_none _ h with h1 | h1
  · exact Or.inl h1
  · refine Or.inr fun n => ?_
    have h2 : M.phaseP x g (ω n) = .fail := h1 _ (List.mem_ofFn.2 ⟨n, rfl⟩)
    rcases M.runC_follows x g (ω n).1 7 le_rfl (ω n).2 with h3 | h3
    · exact h3
    · exact h3.trans h2

/-- Some proof-of-work search coordinate of the phase is a failing search, read or not. -/
def powAny (p : M.Phase) : Prop :=
  M.frontPow p.1 ∨ ∃ (h : Fin 7) (k : Fin (M.Kx h + 1)), ¬ M.powOK h ((p.2 h).2.1 k)

theorem runP_powFail : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    M.runP x g f h hh ω = .powFail → M.powAny (f, ω)
  | 0, _, _, h0 => by simp [runP] at h0
  | h + 1, hh, ω, h0 => by
    unfold runP at h0
    cases hr : M.runP x g f h (Nat.le_of_succ_le hh) ω with
    | powFail => exact runP_powFail h _ ω hr
    | fail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageP] at h0
      cases hb : M.block h f with
      | powFail => exact Or.inl (M.block_pow h f hb)
      | fail =>
        rw [hb] at h0
        simp at h0
      | ok u =>
        rw [hb] at h0
        obtain ⟨k, hk⟩ := scan_powFail _ _ _ h0
        exact Or.inr ⟨⟨h, Nat.lt_of_succ_le hh⟩, k, hk⟩

theorem Pow_powAny (N : ℕ) (ω : Fin N → M.Phase) (h : M.Pow x g N ω) :
    ∃ n, M.powAny (ω n) := by
  obtain ⟨n, hn⟩ := List.mem_ofFn.1 (powHit_mem _ h)
  exact ⟨n, M.runP_powFail x g (ω n).1 7 le_rfl (ω n).2 hn⟩

theorem reach_succ (h : ℕ) (hh : h + 1 ≤ 7) (ω : M.Om) (s' : M.St (h + 1)) :
    M.reach x g f (h + 1) hh ω = some s' ↔
      ∃ s, M.reach x g f h (Nat.le_of_succ_le hh) ω = some s
        ∧ M.kept x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩) = some s' := by
  rw [reach]
  cases M.reach x g f h (Nat.le_of_succ_le hh) ω with
  | none => simp
  | some s => simp

/-- `reach h` reads only the stages before `h`. -/
theorem reach_congr : ∀ (h : ℕ) (hh : h ≤ 7) (ω ω' : M.Om),
    (∀ j : Fin 7, j.val < h → ω j = ω' j) → M.reach x g f h hh ω = M.reach x g f h hh ω'
  | 0, _, _, _, _ => rfl
  | h + 1, hh, ω, ω', hω => by
    unfold reach
    rw [reach_congr h _ ω ω' fun j hj => hω j (Nat.lt_succ_of_lt hj),
      hω ⟨h, Nat.lt_of_succ_le hh⟩ (Nat.lt_succ_self h)]

theorem runC_ok : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om) (s : M.St h),
    M.runC x g f h hh ω = .ok s → M.reach x g f h hh ω = some s
  | 0, _, _, s, h0 => by
    simp only [runC, Res.ok.injEq] at h0
    simp [reach, h0]
  | h + 1, hh, ω, s', h0 => by
    unfold runC at h0
    cases hr : M.runC x g f h (Nat.le_of_succ_le hh) ω with
    | powFail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | fail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageC] at h0
      refine (M.reach_succ x g f h hh ω s').2 ⟨s, runC_ok h _ ω s hr, ?_⟩
      cases hb : M.block h f with
      | powFail =>
        rw [hb] at h0
        simp at h0
      | fail =>
        rw [hb] at h0
        simp at h0
      | ok u =>
        rw [hb] at h0
        simp only at h0
        unfold kept
        by_cases ho : M.one h
        · simp only [ho, ↓reduceIte] at h0 ⊢
          have h1 := scan_ok _ _ _ _ h0
          rwa [firstSome_one] at h1
        · simp only [ho, ↓reduceIte] at h0 ⊢
          exact scan_ok _ _ _ _ h0

/-- The chain's tests fail at stage `h`: it holds `S_h` and keeps no attempt. -/
def Fails (p : M.Phase) (h : Fin 7) : Prop :=
  ∃ s, M.reach x g p.1 h h.2.le p.2 = some s ∧ M.kept x g p.1 h s (p.2 h) = none

theorem runC_fail : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    M.runC x g f h hh ω = .fail → M.frontZF f ∨ ∃ j : Fin 7, M.Fails x g (f, ω) j
  | 0, _, _, h0 => by simp [runC] at h0
  | h + 1, hh, ω, h0 => by
    unfold runC at h0
    cases hr : M.runC x g f h (Nat.le_of_succ_le hh) ω with
    | powFail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | fail => exact runC_fail h _ ω hr
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageC] at h0
      cases hb : M.block h f with
      | powFail =>
        rw [hb] at h0
        simp at h0
      | fail => exact Or.inl (M.block_fail h f hb)
      | ok u =>
        rw [hb] at h0
        simp only at h0
        refine Or.inr ⟨⟨h, Nat.lt_of_succ_le hh⟩, s, M.runC_ok x g f h _ ω s hr, ?_⟩
        unfold kept
        by_cases ho : M.one h
        · simp only [ho, ↓reduceIte] at h0 ⊢
          have h1 := scan_fail _ _ _ h0
          rwa [firstSome_one] at h1
        · simp only [ho, ↓reduceIte] at h0 ⊢
          exact scan_fail _ _ _ h0

/-- **completeness-v2.md Lemma 4.4 (covering), stage form.** A failing chain has a zero tensor
factor or a failed field pool, or its tests fail at one of the seven stages. `C1.cover` refines
the stage events into the rows of the table. -/
theorem cover (p : M.Phase) (h : M.chain x g p = .fail) :
    M.frontZF p.1 ∨ ∃ j : Fin 7, M.Fails x g p j :=
  M.runC_fail x g p.1 7 le_rfl p.2 h

/-- An invariant of the steps holds at every stage input the chain reaches. -/
theorem reach_inv (Inv : (h : ℕ) → M.St h → Prop)
    (hstep : ∀ h s φ a s', M.step h x g f s φ a = some s' → Inv (h + 1) s')
    (h : ℕ) (hh : h + 1 ≤ 7) (ω : M.Om) (s' : M.St (h + 1))
    (hr : M.reach x g f (h + 1) hh ω = some s') : Inv (h + 1) s' := by
  obtain ⟨s, -, hk⟩ := (M.reach_succ x g f h hh ω s').1 hr
  unfold kept at hk
  by_cases ho : M.one h
  · simp only [ho, ↓reduceIte] at hk
    exact hstep h s _ _ s' hk
  · simp only [ho, ↓reduceIte] at hk
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ hk
    exact hstep h s _ _ s' hk

theorem kept_one (h : ℕ) (s : M.St h) (w : M.W h) (ho : M.one h) :
    M.kept x g f h s w = M.step h x g f s w.1 (w.2.2 0) := by
  simp only [kept, tests, ho, ↓reduceIte]

theorem kept_all (h : ℕ) (s : M.St h) (w : M.W h) (ho : ¬ M.one h) :
    M.kept x g f h s w = firstSome _ fun k => M.step h x g f s w.1 (w.2.2 k) := by
  simp only [kept, ho, ↓reduceIte]
  rfl

theorem bal_att0 (h : ℕ) : Bal (fun w : M.W h => w.2.2 0) :=
  (bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.At h) 0).comp (bal_snd.comp bal_snd)

theorem bal_phi_att0 (h : ℕ) : Bal (fun w : M.W h => (w.1, w.2.2 0)) :=
  Bal.prodMap bal_id ((bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.At h) 0).comp bal_snd)

theorem bal_phi_atts (h : ℕ) : Bal (fun w : M.W h => (w.1, w.2.2)) :=
  Bal.prodMap bal_id bal_snd

theorem bal_atts (h : ℕ) : Bal (fun w : M.W h => w.2.2) :=
  bal_snd.comp bal_snd

/-! ### Row bounds on a stage lift to the phase -/

/-- The chain reaches stage `h` with a good input `s`, and the answers of stage `h` are bad. -/
def Ev1 (h : Fin 7) (Good : M.St h → Prop) (Bad : M.Front → M.St h → M.W h → Prop)
    (p : M.Phase) : Prop :=
  ∃ s, M.reach x g p.1 h h.2.le p.2 = some s ∧ Good s ∧ Bad p.1 s (p.2 h)

/-- The same for the answers of two stages. -/
def Ev2 (a b : Fin 7) (Good : M.St a → Prop) (Bad : M.Front → M.St a → M.W a → M.W b → Prop)
    (p : M.Phase) : Prop :=
  ∃ s, M.reach x g p.1 a a.2.le p.2 = some s ∧ Good s ∧ Bad p.1 s (p.2 a) (p.2 b)

/-- A bound that holds for the answers of stage `h`, for every front and every good stage input,
holds for the event "the chain reaches stage `h` with a good input and the stage answers are
bad". This is freshness: the answers of stage `h` are independent of everything `S_h` reads. -/
theorem lift_one (h : Fin 7) (Good : M.St h → Prop)
    (Bad : M.Front → M.St h → M.W h → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ f s, Good s → uPr (M.W h) (Bad f s) ≤ c) :
    uPr M.Phase (M.Ev1 x g h Good Bad) ≤ c := by
  unfold Ev1
  refine uPr_prod_le fun f => ?_
  refine uPr_merge_le (fun j => j = h) fun ω₀ => ?_
  have hreach : ∀ ω : M.Om, M.reach x g f h h.2.le (merge (fun j => j = h) ω ω₀)
      = M.reach x g f h h.2.le ω₀ := fun ω =>
    M.reach_congr x g f h _ _ _ fun j hj => by
      have hne : j ≠ h := fun e => by
        rw [e] at hj
        exact lt_irrefl _ hj
      simp [merge, hne]
  have hcoord : ∀ ω : M.Om, merge (fun j => j = h) ω ω₀ h = ω h := fun ω => by simp [merge]
  cases hr : M.reach x g f h h.2.le ω₀ with
  | none =>
    refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
    obtain ⟨s, hs, -⟩ := hω
    rw [hreach ω, hr] at hs
    simp at hs
  | some s₀ =>
    by_cases hg : Good s₀
    · refine (uPr_mono (B := fun ω : M.Om => Bad f s₀ (ω h)) fun ω hω => ?_).trans ?_
      · obtain ⟨s, hs, -, hb⟩ := hω
        rw [hreach ω, hr] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hb' : Bad f s₀ (merge (fun j => j = h) ω ω₀ h) := hb
        rwa [hcoord ω] at hb'
      · rw [(bal_eval (W := fun j : Fin 7 => M.W j) h).uPr (Bad f s₀)]
        exact hrow f s₀ hg
    · refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
      obtain ⟨s, hs, hgs, -⟩ := hω
      rw [hreach ω, hr] at hs
      simp only [Option.some.injEq] at hs
      exact hg (hs ▸ hgs)

/-- The same for an event of two stages `a < b`. -/
theorem lift_two (a b : Fin 7) (hab : a < b) (Good : M.St a → Prop)
    (Bad : M.Front → M.St a → M.W a → M.W b → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ f s, Good s → uPr (M.W a × M.W b) (fun w => Bad f s w.1 w.2) ≤ c) :
    uPr M.Phase (M.Ev2 x g a b Good Bad) ≤ c := by
  unfold Ev2
  refine uPr_prod_le fun f => ?_
  refine uPr_merge_le (fun j => j = a ∨ j = b) fun ω₀ => ?_
  have hreach : ∀ ω : M.Om, M.reach x g f a a.2.le (merge (fun j => j = a ∨ j = b) ω ω₀)
      = M.reach x g f a a.2.le ω₀ := fun ω =>
    M.reach_congr x g f a _ _ _ fun j hj => by
      have hne : ¬ (j = a ∨ j = b) := by
        rintro (e | e)
        · rw [e] at hj
          exact lt_irrefl _ hj
        · rw [e] at hj
          exact lt_asymm hj hab
      simp [merge, hne]
  have hca : ∀ ω : M.Om, merge (fun j => j = a ∨ j = b) ω ω₀ a = ω a := fun ω => by simp [merge]
  have hcb : ∀ ω : M.Om, merge (fun j => j = a ∨ j = b) ω ω₀ b = ω b := fun ω => by simp [merge]
  cases hr : M.reach x g f a a.2.le ω₀ with
  | none =>
    refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
    obtain ⟨s, hs, -⟩ := hω
    rw [hreach ω, hr] at hs
    simp at hs
  | some s₀ =>
    by_cases hg : Good s₀
    · refine (uPr_mono (B := fun ω : M.Om => Bad f s₀ (ω a) (ω b)) fun ω hω => ?_).trans ?_
      · obtain ⟨s, hs, -, hb⟩ := hω
        rw [hreach ω, hr] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hb' : Bad f s₀ (merge (fun j => j = a ∨ j = b) ω ω₀ a)
            (merge (fun j => j = a ∨ j = b) ω ω₀ b) := hb
        rwa [hca ω, hcb ω] at hb'
      · rw [(bal_eval2 (W := fun j : Fin 7 => M.W j) a b (ne_of_gt hab)).uPr
          (fun w => Bad f s₀ w.1 w.2)]
        exact hrow f s₀ hg
    · refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
      obtain ⟨s, hs, hgs, -⟩ := hω
      rw [hreach ω, hr] at hs
      simp only [Option.some.injEq] at hs
      exact hg (hs ▸ hgs)

/-- **Transfer (completeness-v2.md Corollary 4.3 on the product space).** The probability space
is the uniform law on `Pre × (Fin N → Phase)`: one coordinate block per root phase, which is
Lemma 4.2. If every chain fails with probability at most `Bv` for every request and every value
of `Pre`, and a phase holds a failing proof-of-work search with probability at most `e`, then
P_256 aborts with probability at most `Bv ^ N + N * e`. -/
theorem abort_le (N : ℕ) {Bv e : ℝ}
    (hB : ∀ g, uPr M.Phase (fun p => M.chain x g p = .fail) ≤ Bv)
    (he : uPr M.Phase M.powAny ≤ e) :
    uPr (M.Pre × (Fin N → M.Phase)) (fun ω => M.run x ω.1 N ω.2 = none) ≤ Bv ^ N + N * e := by
  rw [← chainSpace_unif_Pr]
  have ht := Chain.transfer (unif M.Pre) (fun (_ : Fin N) (_ : M.Pre) => unif M.Phase)
    (fun ω => M.run x ω.1 N ω.2 = none) (fun ω => ∃ n, M.powAny (ω.2 n)) (fun _ => False)
    (fun _ g p => M.chain x g p = .fail) (B := Bv)
    (fun ω hω => by
      rcases M.inclusion x ω.1 N ω.2 hω with h1 | h1
      · exact Or.inl (M.Pow_powAny x ω.1 N ω.2 h1)
      · exact Or.inr (Or.inr h1))
    (fun _ g => by
      rw [unif_Pr]
      exact hB g)
  have hpow : (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
      (fun ω => ∃ n, M.powAny (ω.2 n)) ≤ N * e := by
    refine (Chain.FinProb.Pr_exists_le _ _).trans ?_
    have h1 : ∀ n : Fin N,
        (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
          (fun ω => M.powAny (ω.2 n)) ≤ e := by
      intro n
      rw [chainSpace_unif_Pr,
        ((bal_eval (W := fun _ : Fin N => M.Phase) n).comp
          (bal_snd (α := M.Pre) (β := Fin N → M.Phase))).uPr M.powAny]
      exact he
    calc ∑ n : Fin N, _ ≤ ∑ _n : Fin N, e := sum_le_sum fun n _ => h1 n
      _ = N * e := by simp
  have hfalse : (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
      (fun _ => False) = 0 := by
    rw [chainSpace_unif_Pr]
    exact uPr_false
  linarith

/-- **Independence (completeness-v2.md Lemma 4.2 and Corollary 4.3), in the form of
`Chain.Pr_all_chains_fail_le`.** On the uniform law of `Pre × (Fin N → Phase)`, if one chain
fails with probability at most `Bv` for every value of `Pre`, all `N` chains fail with
probability at most `Bv ^ N`. -/
theorem all_fail_le (N : ℕ) {Bv : ℝ}
    (hB : ∀ g, uPr M.Phase (fun p => M.chain x g p = .fail) ≤ Bv) :
    uPr (M.Pre × (Fin N → M.Phase)) (fun ω => ∀ n, M.chain x ω.1 (ω.2 n) = .fail) ≤ Bv ^ N := by
  rw [← chainSpace_unif_Pr]
  exact Chain.Pr_all_chains_fail_le (unif M.Pre) (fun (_ : Fin N) (_ : M.Pre) => unif M.Phase)
    (fun _ g p => M.chain x g p = .fail) (fun _ g => by
      rw [unif_Pr]
      exact hB g)

/-- A phase holds a failing proof-of-work search with probability at most the sum over its
searches. -/
theorem powAny_le {eF e : ℝ} (hF : uPr M.Front M.frontPow ≤ eF)
    (hS : ∀ h : Fin 7, uPr (M.Pw h) (fun a => ¬ M.powOK h a) ≤ e) :
    uPr M.Phase M.powAny ≤ eF + ∑ h : Fin 7, ∑ _k : Fin (M.Kx h + 1), e := by
  unfold powAny
  refine uPr_or_bound ?_ ?_
  · rw [(bal_fst (α := M.Front) (β := M.Om)).uPr M.frontPow]
    exact hF
  · refine (uPr_exists_le _).trans (sum_le_sum fun h _ => ?_)
    refine (uPr_exists_le _).trans (sum_le_sum fun k _ => ?_)
    rw [((bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.Pw h) k).comp
      ((bal_fst (α := Fin (M.Kx h + 1) → M.Pw h) (β := Fin (M.Kx h + 1) → M.At h)).comp
        ((bal_snd (α := M.Ph h)).comp
          ((bal_eval (W := fun j : Fin 7 => M.W j) h).comp
            (bal_snd (α := M.Front) (β := M.Om)))))).uPr (fun a => ¬ M.powOK h a)]
    exact hS h

end Spec

/-! ## The model at configuration C1

Sources: `offset/completeness-final.md` Sections 1.1 (model M\*), 1.2 (K1, K3, K4), 2.3
(Definition A), 2.4 (P_256), 2.5 (C1) and 4 (L1 to L17); `offset/swarm/s12-codec-plan/plan_C1.log`
for the once-only sites; `offset/soundness/cost.log` for the offset site lengths. -/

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

/-! ### Oracle answers -/

/-- The answers of one proof-of-work search at target `g` (K3): the 8 check bytes of each of
the `2^(g+7)` counters. -/
abbrev Search (g : ℕ) : Type := Fin (2 ^ (g + 7)) → Fin (2 ^ 64)

/-- (A1): some counter has its low `g` bits zero. -/
def searchOK (g : ℕ) (a : Search g) : Prop := ∃ c, (a c).val % 2 ^ g = 0

/-- K1: the number of four-byte candidates squeezed for a field message of `len` elements,
`4·len + k` rounded up to whole 8-byte words, with `k` least such that
`(k + 1)(25 − ⌈log2(4·len + k)⌉) ≥ 161`. -/
def poolCands (len : ℕ) : ℕ :=
  (4 * len + ((List.range 64).find? fun k => 161 ≤ (k + 1) * (25 - Nat.clog 2 (4 * len + k))).getD 0)
    + (4 * len + ((List.range 64).find? fun k => 161 ≤ (k + 1) * (25 - Nat.clog 2 (4 * len + k))).getD 0) % 2

/-- The candidates of one field challenge message. -/
abbrev PoolAns (len : ℕ) : Type := Fin (poolCands len) → Fin (2 ^ 32)

/-- The field pool does not run out: at least `4·len` candidates are below `q`. -/
def poolOK (len : ℕ) (a : PoolAns len) : Prop := 4 * len ≤ #(univ.filter fun i => (a i).val < q)

/-- Coordinate `c` of element `j` of a field message: accepted candidate number `4j + c`. -/
def poolElt (len : ℕ) (a : PoolAns len) (j : ℕ) (c : Fin 4) : Zq :=
  ((((List.ofFn a).filter fun w => w.val < q).getD (4 * j + c.val) 0).val : Zq)

/-- The once-only sites between fold `h − 1` and the attempts of fold `h`, in order, as runs
(target `g`, field message length, repetitions). Read from `plan_C1.log` and the logged
30-variable run `events_nv30_first0.log`: 498 sites, none before fold 0 (K5) and none after the
terminal fold. Each site is one proof-of-work search followed by one field message (K2). -/
def siteRuns : ℕ → List (ℕ × ℕ × ℕ)
  | 1 => [(12, 1, 1), (5, 26, 1), (3, 4, 1), (3, 1, 26), (1, 1, 2), (2, 1, 26)]
  | 2 => [(12, 1, 1), (5, 22, 1), (3, 4, 1), (2, 1, 22), (1, 1, 1), (3, 1, 22), (1, 1, 2),
      (2, 1, 22), (2, 2, 1), (2, 1, 20)]
  | 3 => [(8, 1, 1), (5, 20, 1), (3, 5, 1), (2, 1, 20), (1, 1, 1), (3, 1, 20), (1, 1, 2),
      (2, 1, 20), (2, 2, 1), (2, 1, 18)]
  | 4 => [(8, 1, 1), (5, 18, 1), (3, 5, 1), (3, 1, 18), (2, 1, 1), (3, 1, 18), (1, 1, 2),
      (2, 1, 18), (2, 2, 1), (2, 1, 16)]
  | 5 => [(8, 1, 1), (5, 17, 1), (3, 4, 1), (2, 1, 17), (1, 1, 1), (3, 1, 18), (5, 1, 1),
      (1, 1, 1), (3, 1, 17), (2, 1, 1), (1, 1, 1), (2, 1, 17), (2, 2, 1), (2, 1, 15)]
  | 6 => [(8, 1, 1), (5, 17, 1), (3, 4, 1), (2, 1, 17), (1, 1, 1), (3, 1, 18), (4, 1, 1),
      (1, 1, 1), (3, 1, 17), (2, 1, 1), (1, 1, 1), (2, 1, 17), (2, 2, 1), (2, 1, 15)]
  | _ => []

/-- The sites of block `h` as (target, message length). -/
def sites (h : ℕ) : List (ℕ × ℕ) :=
  (siteRuns h).flatMap fun r => List.replicate r.2.2 (r.1, r.2.1)

theorem sites_total : ∑ h : Fin 7, (sites h.val).length = 498 := by decide

/-- The trailing sites of block `h` that belong to the extension opening reduction of the
evaluation-trace receiver, fold `h` (folds 2 to 5 and T). Their messages carry
22, 20, 18, 17 and 17 challenge elements. -/
def eorSites : ℕ → ℕ
  | 2 => 21
  | 3 => 19
  | 4 => 17
  | 5 => 16
  | 6 => 16
  | _ => 0

/-- The answers of one root phase outside the fold attempts: for each once-only site its
proof-of-work answers and its field message candidates. -/
abbrev Front : Type :=
  (h : Fin 7) → (i : Fin (sites h.val).length) →
    Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2

/-- The tensor-factor event at a site (Section 6.3): one of the challenge elements of an
extension opening reduction is the zero of `F_{q^4}`. The model takes each of the 94 factors of
the tensor factors to be one challenge element; the paper proof uses only that each vanishes
with probability `1/q^4`. -/
def tensorZero (h : Fin 7) (i : Fin (sites h.val).length)
    (a : PoolAns ((sites h.val)[i.val]).2) : Prop :=
  (sites h.val).length - eorSites h.val ≤ i.val ∧
    ∃ j < ((sites h.val)[i.val]).2, ∀ c, poolElt _ a j c = 0

/-- A site of the phase with a failing proof-of-work search. -/
def frontPow (f : Front) : Prop := ∃ h i, ¬ searchOK _ (f h i).1

/-- A site of the phase whose field pool runs out or whose tensor factor is zero. -/
def frontZF (f : Front) : Prop := ∃ h i, ¬ poolOK _ (f h i).2 ∨ tensorZero h i (f h i).2

/-- The sites of a block in order: a failed search aborts, a failed pool or a zero tensor
factor ends the phase. -/
def siteScan {ι : Type} (pow zf : ι → Prop) : List ι → Res Unit
  | [] => .ok ()
  | i :: l => if pow i then .powFail else if zf i then .fail else siteScan pow zf l

theorem siteScan_pow {ι : Type} (pow zf : ι → Prop) :
    ∀ l : List ι, siteScan pow zf l = .powFail → ∃ i, pow i
  | [], h => by simp [siteScan] at h
  | i :: l, h => by
    unfold siteScan at h
    by_cases hp : pow i
    · exact ⟨i, hp⟩
    · simp only [hp, ↓reduceIte] at h
      by_cases hz : zf i
      · simp [hz] at h
      · simp only [hz, ↓reduceIte] at h
        exact siteScan_pow pow zf l h

theorem siteScan_fail {ι : Type} (pow zf : ι → Prop) :
    ∀ l : List ι, siteScan pow zf l = .fail → ∃ i, zf i
  | [], h => by simp [siteScan] at h
  | i :: l, h => by
    unfold siteScan at h
    by_cases hp : pow i
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      by_cases hz : zf i
      · exact ⟨i, hz⟩
      · simp only [hz, ↓reduceIte] at h
        exact siteScan_fail pow zf l h

/-- The once-only sites of block `h`. -/
def block (h : ℕ) (f : Front) : Res Unit :=
  if hh : h < 7 then
    siteScan (fun i => ¬ searchOK _ (f ⟨h, hh⟩ i).1)
      (fun i => ¬ poolOK _ (f ⟨h, hh⟩ i).2 ∨ tensorZero ⟨h, hh⟩ i (f ⟨h, hh⟩ i).2)
      (List.finRange (sites h).length)
  else .ok ()

/-- The oracle answers outside every root phase: the setup scalars and the 262,528 offsets of
site `E_0`, which are derived in `Y_0`. The number of setup scalars is a placeholder: no
statement reads it. -/
abbrev Pre : Type := (Fin (2 ^ 23) → Zq) × (Fin 262528 → Zq)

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

/-- The fold-work targets of L0 to T (K3). -/
def foldTarget (h : ℕ) : ℕ := [10, 6, 4, 3, 3, 3, 3].getD h 3

/-- The proof-of-work answers of one attempt of stage `h`. -/
abbrev Pw (h : ℕ) : Type := Search (foldTarget h)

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

/-! ### The request and the protocol maps the proof does not read -/

/-- An admitted request, with the maps of the protocol that the abort analysis quantifies over.
The abort bound is claimed for every value of this type.
* `s0`: the root witness; every value is legal (digits in `[−64, 63]`).
* `unrank0`, `filter`, `binLay3`, `binLay4`: layout parameters the notes do not fix.
* `build1`, `build2`: how `S_1` and `S_2` are assembled. The notes give their layout only through
  the folds (L15, L16), and ρ_0, ρ_1, ρ_2, π_3 and T_4in are claimed for every legal `S_1`
  and `S_2`.
* `imgT`, `imgE`: the values that the `Z_q` offsets of keys `T_h` and `E_h` are added to
  (commitment images and openings). They may read everything fixed before the key, and the
  `E_h` values may read the `T_h` cells. -/
structure Request where
  s0 : S0
  unrank0 : L0Unrank
  filter : Filter
  binLay3 : Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32
  binLay4 : Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32
  build1 : Pre → Front → S0 → At 0 → S1
  build2 : Pre → Front → S1 → Ph 1 → At 1 → S2
  imgT2 : Pre → Front → St 2 → Offs 300 384
  imgE2 : Pre → Front → St 2 → Offs 300 384 → Offs 30 384
  imgT3 : Pre → Front → St 3 → Offs 96 384
  imgE3 : Pre → Front → St 3 → Offs 96 384 → Offs 12 384
  imgT4 : Pre → Front → St 4 → Offs 56 0
  imgE4 : Pre → Front → St 4 → Offs 56 0 → Offs 8 0
  imgT5 : Pre → Front → St 5 → Offs 56 0
  imgE5 : Pre → Front → St 5 → Offs 56 0 → Offs 7 0

/-- The cells that offsets `φ` give: `image + offset`, key `T_h` first. -/
def shift {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB')
    (φ : Offs nT nB × Offs nE nB') : Offs nT nB × Offs nE nB' :=
  (φ.1 + a, φ.2 + b (φ.1 + a))

/-- For fixed images the cells are a bijective function of the offsets. This is the freshness
of the field cells (completeness-v2.md Lemma 5.2) in the model. -/
def shiftEquiv {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB') :
    Offs nT nB × Offs nE nB' ≃ Offs nT nB × Offs nE nB' :=
  (Equiv.addRight a).prodShear fun u => Equiv.addRight (b (u + a))

theorem shiftEquiv_apply {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB')
    (φ : Offs nT nB × Offs nE nB') : shiftEquiv a b φ = shift a b φ := rfl

/-- The next stage input from the tested value and the cells: the field elements are the
openings (key `E_h`) and then the images (key `T_h`); the binary scalars are those of `T_h` and
then those of `E_h`. The order of the openings and images is read from `l5scope/l5.md`
Section 2 for `S_5`. -/
def mkWit {nR nT nE nB : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT nB × Offs nE nB) :
    Wit nR (nE + nT) (nB + nB) where
  y := y
  fld f := if h : f.val < nE then c.2.1 ⟨f.val, h⟩ else c.1.1 ⟨f.val - nE, by omega⟩
  bin v := if h : v.val < nB then c.1.2 ⟨v.val, h⟩ else c.2.2 ⟨v.val - nB, by omega⟩

/-! ### The seven stages (Definition A, L1, L15, L16) -/

/-- L15: the L0 response, 2,560 ring elements of dimension 2,048. -/
def z0 (U : L0Unrank) (s : S0) (a : At 0) (p : Fin 2560) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 1024,
    negMul (embed 64 32 2048 (mask0 U (a r).val)) (fun j => ((s r p j).val : ℤ) - 64) k

/-- (A3) at L0. -/
def ok0 (U : L0Unrank) (s : S0) (a : At 0) : Prop := InRange (-149796) 112347 (z0 U s a)

/-- L16: the L1 response, 256 ring elements of dimension 2,048. -/
def z1 (s : S1) (a : At 1) (p : Fin 256) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 110,
    negMul (embed 128 16 2048 (mask31 (a r).val)) (fun j => ((s r p j).val : ℤ) - 4) k

/-- (A3) at L1. -/
def ok1 (s : S1) (a : At 1) : Prop := InRange (-2184) 1911 (z1 s a)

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

/-- An L3 attempt on cells `c`. -/
def try3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3)
    (c : Offs 96 384 × Offs 12 384) (a : At 3) : Option (St 4) :=
  if ok3 bl s a then some (mkWit (y3 bl s a) c) else none

/-- The L4 response for masks `m`. -/
def z4 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (m : Fin 8 → Fin 128 → ℤ) : Fin 256 → Fin 128 → ℤ :=
  foldZ m (cells lay4 bl s)

/-- An L4 attempt on cells `c`: the pool (A2), the cap on `z_4` (A4), the range of
`y_4 = z_4 + o^(4)` (A3), with `o^(4)` in `W_4 = [−32, 31]`. -/
def try4 (F : Filter) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (c : Offs 56 0 × Offs 8 0) (a : At 4) : Option (St 5) :=
  (poolMasks F 8 a.1).bind fun m =>
    if normSq (z4 bl s m) ≤ 776026197 ∧
        InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) c)
    else none

/-- The L5 response for masks `m`. -/
def z5 (s : St 5) (m : Fin 7 → Fin 128 → ℤ) : Fin 128 → Fin 128 → ℤ :=
  foldZ m (cells lay5 noBin s)

/-- An L5 attempt on cells `c`, as at L4, with the cap of C1. -/
def try5 (F : Filter) (s : St 5) (c : Offs 56 0 × Offs 7 0) (a : At 5) : Option (St 6) :=
  (poolMasks F 7 a.1).bind fun m =>
    if normSq (z5 s m) ≤ 1603011704 ∧
        InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z5 s m p k + ((a.2 p k).val - 32)) c)
    else none

/-- The Rice parameter-8 cost of a coordinate is `9 + ⌊u/256⌋` bits, `u` its zigzag code
(cited from `l5scope/l5.md`; the zigzag convention is the usual one, the source says only
`u ≤ 2|v|`). -/
def riceBits {P : ℕ} (z : Fin P → Fin 128 → ℤ) : ℕ :=
  ∑ p, ∑ k, (9 + (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256)

/-- A terminal attempt: the pool (A2), the 16-bit fit and the payload of at most 24,576 bytes
(T1), the cap (T2). -/
def tryT (F : Filter) (s : St 6) (a : At 6) : Option (St 7) :=
  (poolMasks F 5 a).bind fun m =>
    if InRange (-32768) 32767 (foldZ (P := 128) m (cells lay5 noBin s)) ∧
        riceBits (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 8 * 24576 ∧
        normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370 then
      some (foldZ m (cells lay5 noBin s))
    else none

/-- The tests of an attempt of stage `h` other than its proof of work, and the next stage
input. -/
def step : (h : ℕ) → Request → Pre → Front → St h → Ph h → At h → Option (St (h + 1))
  | 0, x, g, f, s, _, a => if ok0 x.unrank0 s a then some (x.build1 g f s a) else none
  | 1, x, g, f, s, φ, a => if ok1 s a then some (x.build2 g f s φ a) else none
  | 2, x, g, f, s, φ, a => try2 s (shift (x.imgT2 g f s) (x.imgE2 g f s) φ) a
  | 3, x, g, f, s, φ, a => try3 x.binLay3 s (shift (x.imgT3 g f s) (x.imgE3 g f s) φ) a
  | 4, x, g, f, s, φ, a => try4 x.filter x.binLay4 s (shift (x.imgT4 g f s) (x.imgE4 g f s) φ) a
  | 5, x, g, f, s, φ, a => try5 x.filter s (shift (x.imgT5 g f s) (x.imgE5 g f s) φ) a
  | 6, x, _, _, s, _, a => tryT x.filter s a
  | _ + 7, _, _, _, _, _, _ => none

/-- The fold chain of F′ at C1: L0 has one attempt per root phase (the nonce is the phase), L1
to T have 4,096; the candidate chain makes one attempt at L0 to L3. -/
def C1Spec : Spec where
  Req := Request
  Pre := Pre
  Front := Front
  St := St
  Ph := Ph
  Pw := Pw
  At := At
  Kx h := if h = 0 then 0 else 4095
  one h := h ≤ 3
  init x _ _ := x.s0
  block := block
  frontPow := frontPow
  frontZF := frontZF
  block_pow h f hb := by
    unfold block at hb
    by_cases hh : h < 7
    · simp only [hh, ↓reduceDIte] at hb
      obtain ⟨i, hi⟩ := siteScan_pow _ _ _ hb
      exact ⟨⟨h, hh⟩, i, hi⟩
    · simp [hh] at hb
  block_fail h f hb := by
    unfold block at hb
    by_cases hh : h < 7
    · simp only [hh, ↓reduceDIte] at hb
      obtain ⟨i, hi⟩ := siteScan_fail _ _ _ hb
      exact ⟨⟨h, hh⟩, i, hi⟩
    · simp [hh] at hb
  powOK h := searchOK (foldTarget h)
  step := step

/-- **The model**: P_256 with 256 root phases on the uniform law of
`Pre × (Fin 256 → Phase)`. -/
def C1Ideal : FoldChainModel where
  Request := Request
  Pre := Pre
  Phase := C1Spec.Phase
  Proof := St 7
  run x g ω := C1Spec.run x g 256 ω

end C1

/-! ## The rows of the table of Section 7, the covering and the assembly

Each row of the table of `completeness-final.md` Section 7 is a named predicate `Row…` on the
answers of one or two stages. `C1.cover_rows` is `completeness-v2.md` Lemma 4.4, and
`C1.abortBoundIdeal_of_rows` is the assembly: the twelve row bounds and the per-search
proof-of-work bound imply `AbortBoundIdeal C1Ideal`. -/

theorem uPr_comp_le {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Bal f)
    {A : β → Prop} {B : α → Prop} {c : ℝ} (h : ∀ a, B a → A (f a)) (hc : uPr β A ≤ c) :
    uPr α B ≤ c :=
  (uPr_mono h).trans ((hf.uPr A).le.trans hc)

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hp, h⟩
  · simp [hp] at h

theorem ite_none {α : Type} {p : Prop} [Decidable p] {a : α}
    (h : (if p then some a else none) = none) : ¬ p := by
  intro hp
  simp [hp] at h

theorem bind_ite_some {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} {b : β} (h : (o.bind fun m => if C m then some (W m) else none) = some b) :
    ∃ m, o = some m ∧ C m ∧ W m = b := by
  cases o with
  | none => simp at h
  | some m =>
    have h' : (if C m then some (W m) else none) = some b := h
    exact ⟨m, rfl, ite_some h'⟩

theorem bind_ite_none {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} (h : (o.bind fun m => if C m then some (W m) else none) = none) (m : α)
    (hm : o = some m) : ¬ C m := by
  subst hm
  have h' : (if C m then some (W m) else none) = none := h
  exact ite_none h'

namespace C1

abbrev i0 : Fin 7 := ⟨0, by norm_num⟩
abbrev i1 : Fin 7 := ⟨1, by norm_num⟩
abbrev i2 : Fin 7 := ⟨2, by norm_num⟩
abbrev i3 : Fin 7 := ⟨3, by norm_num⟩
abbrev i4 : Fin 7 := ⟨4, by norm_num⟩
abbrev i5 : Fin 7 := ⟨5, by norm_num⟩
abbrev i6 : Fin 7 := ⟨6, by norm_num⟩

/-- The layouts of the binary cells: bijections between cell coefficients and scalar bits. -/
abbrev BinLay : Type := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32

/-! ### Energies, legality and admission -/

/-- `E(S_4)`: the physical energy of the 8 × 256 cells of `S_4`. -/
def E4 (bl : BinLay) (s : St 4) : ℝ := energy 2048 (cells lay4 bl s)

/-- `E(S_5)`: the physical energy of the 7 × 128 cells of `S_5`. -/
def E5 (s : St 5) : ℝ := energy 896 (cells lay5 noBin s)

/-- `E(S_T)`: the physical energy of the 5 × 128 cells of `S_T`. -/
def ET (s : St 6) : ℝ := energy 640 (cells lay5 noBin s)

/-- `S_4` is legal: the L3 range test passed on its response part. -/
def Legal4 (s : St 4) : Prop := InRange (-528) 495 s.y

/-- `S_5` is legal: the L4 range test passed on its response part. -/
def Legal5 (s : St 5) : Prop := InRange (-2080) 2015 s.y

/-- `S_T` is legal: the L5 range test passed on its response part. -/
def Legal6 (s : St 6) : Prop := InRange (-2080) 2015 s.y

/-- Definition A at L4 without (A1): the pool gives 8 masks (A2), the cap holds (A4) and the
tested value is in range (A3). -/
def adm4 (F : Filter) (bl : BinLay) (s : St 4) (a : At 4) : Prop :=
  ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197 ∧
    InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))

/-- Definition A at L5 without (A1). -/
def adm5 (F : Filter) (s : St 5) (a : At 5) : Prop :=
  ∃ m, poolMasks F 7 a.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
    InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- Definition A at T without (A1): pool, (T1) and (T2). -/
def admT (F : Filter) (s : St 6) (a : At 6) : Prop :=
  ∃ m, poolMasks F 5 a = some m ∧
    InRange (-32768) 32767 (foldZ (P := 128) m (cells lay5 noBin s)) ∧
    riceBits (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 8 * 24576 ∧
    normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370

/-- `π_5(S_5)`: the probability over one L5 attempt of `G_5` (the pool gives 7 masks, all in the
inner set `I`) and a range failure (completeness-v2.md Lemma 4.4). -/
def pi5 (F : Filter) (s : St 5) : ℝ :=
  uPr (At 5) fun a => ∃ m, poolMasks F 7 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
    ¬ InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- `S_5 ∈ 𝒮_5 = {E(S_5) ≤ E*_5 and π_5(S_5) ≤ θ_5}`. -/
def In5 (F : Filter) (e5 θ5 : ℝ) (s : St 5) : Prop := E5 s ≤ e5 ∧ pi5 F s ≤ θ5

/-! ### The events of the rows on the answers they read

Field cells enter as uniform values: the model adds the offsets of `Φ_h` to images that are
fixed before them, and `shiftEquiv` turns that into a change of variables. -/

/-- X3 on the cells of `S_3`, the L2 attempt and the L3 attempt: L2 passes and the L3 range
test fails. -/
def X3loc (bl : BinLay) (s : S2) (w : (Ph 2 × At 2) × At 3) : Prop :=
  ok2 s w.1.2 ∧ ¬ ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2

/-- 𝔈_4 on the cells of `S_3` and `S_4` and the L2 and L3 attempts: both pass and
`E(S_4) > E*_4`. -/
def E4loc (bl3 bl4 : BinLay) (e4 : ℝ) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) : Prop :=
  ok2 s w.1.2 ∧ ok3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2 ∧
    e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1)

/-- Row ρ_0: for every unranking map and every root witness, one L0 attempt is rejected with
probability at most `ρ`. -/
def Row0 (ρ : ℝ) : Prop :=
  ∀ (U : L0Unrank) (s : S0), uPr (At 0) (fun a => ¬ ok0 U s a) ≤ ρ

/-- Row ρ_1: for every legal `S_1`. -/
def Row1 (ρ : ℝ) : Prop := ∀ s : S1, uPr (At 1) (fun a => ¬ ok1 s a) ≤ ρ

/-- Row ρ_2: for every legal `S_2`. -/
def Row2 (ρ : ℝ) : Prop := ∀ s : S2, uPr (At 2) (fun a => ¬ ok2 s a) ≤ ρ

/-- Row π_3: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`,
one L2 attempt and one L3 attempt. -/
def Row3 (π : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : S2), uPr ((Ph 2 × At 2) × At 3) (X3loc bl s) ≤ π

end C1

end AkitaOffset

end

end ModelBlock

section TopBlock

open Finset MeasureTheory ProbabilityTheory

namespace TopRows

section Maclaurin

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum of degree `k` of `x` over `s`. -/
def esym (x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

omit [DecidableEq ι] in
theorem esym_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) : 0 ≤ esym x s k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

omit [DecidableEq ι] in
theorem esym_zero (x : ι → ℝ) (s : Finset ι) : esym x s 0 = 1 := by simp [esym]

omit [DecidableEq ι] in
theorem esym_one (x : ι → ℝ) (s : Finset ι) : esym x s 1 = ∑ i ∈ s, x i := by
  simp [esym, powersetCard_one, sum_map]

theorem esym_erase_succ (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    esym x s (k + 1) = x i * esym x (s.erase i) k + esym x (s.erase i) (k + 1) := by
  have hs : s = insert i (s.erase i) := (insert_erase hi).symm
  have hni : i ∉ s.erase i := notMem_erase i s
  conv_lhs => rw [hs]
  unfold esym
  rw [powersetCard_succ_insert hni, sum_union, add_comm]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun t ht => ?_
      rw [prod_insert]
      exact fun h => hni (mem_powersetCard.mp ht |>.1 h)
    · intro t ht t' ht' h
      have h1 : i ∉ t := fun h => hni (mem_powersetCard.mp ht |>.1 h)
      have h2 : i ∉ t' := fun h => hni (mem_powersetCard.mp ht' |>.1 h)
      rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨t', _, rfl⟩ := mem_image.mp ht'
    exact hni (mem_powersetCard.mp ht |>.1 (mem_insert_self i t'))

theorem sum_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, esym x (s.erase i) k = ((#s : ℝ) - k) * esym x s k := by
  unfold esym
  rw [sum_comm' (s' := fun t => s \ t) (t' := s.powersetCard k), mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨hts, hk⟩ := mem_powersetCard.mp ht
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hts, hk, Nat.cast_sub]
    exact hk ▸ card_le_card hts
  · intro i t
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

theorem sum_mul_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, x i * esym x (s.erase i) k = (k + 1 : ℝ) * esym x s (k + 1) := by
  unfold esym
  have hR : (k + 1 : ℝ) * ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, x i =
      ∑ t ∈ s.powersetCard (k + 1), ∑ _i ∈ t, ∏ i ∈ t, x i := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
    push_cast
    ring
  rw [hR]
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨hi, ⟨hts, hit⟩, hk⟩ := h
    exact ⟨⟨insert_subset hi hts, by rw [card_insert_of_notMem hit, hk]⟩, mem_insert_self _ _⟩
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨⟨hts, hk⟩, hi⟩ := h
    exact ⟨hts hi, ⟨(erase_subset _ _).trans hts, notMem_erase _ _⟩, by
      rw [card_erase_of_mem hi, hk]; rfl⟩
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [prod_insert h.2.1.2]

/-- The step of Maclaurin's inequality: `n (k+2) e_{k+2} ≤ (n-k-1) e_1 e_{k+1}`. -/
theorem esym_step {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
      ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) * esym x s (k + 1) := by
  set R : ℝ := ∑ i ∈ s, x i ^ 2 * esym x (s.erase i) k with hRdef
  have h1 : (∑ i ∈ s, x i) * esym x s (k + 1) = R + (k + 2) * esym x s (k + 2) := by
    rw [sum_mul, hRdef]
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [esym_erase_succ x hi k]
    ring
  have h2 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k := by
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← sum_mul_esym_erase x (s.erase i) k, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hsym : ∑ i ∈ s, ∑ j ∈ s.erase i, x j ^ 2 * esym x ((s.erase i).erase j) k =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    rw [sum_comm' (s' := fun j => s.erase j) (t' := s)]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [erase_right_comm]
    · intro i j
      simp only [mem_erase]
      tauto
  have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    have hle : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x i ^ 2 * esym x ((s.erase i).erase j) k +
            x j ^ 2 * esym x ((s.erase i).erase j) k) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he := esym_nonneg hx ((s.erase i).erase j) k
      nlinarith [mul_nonneg (sq_nonneg (x i - x j)) he]
    refine hle.trans (le_of_eq ?_)
    simp_rw [← sum_div, sum_add_distrib]
    rw [hsym]
    ring
  have h4 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k =
      ((#s : ℝ) - (k + 1)) * R := by
    rw [hRdef, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_esym_erase, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    push_cast
    ring
  have hR : R = (∑ i ∈ s, x i) * esym x s (k + 1) - (k + 2) * esym x s (k + 2) := by linarith
  have h5 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) ≤ ((#s : ℝ) - (k + 1)) * R := by
    rw [h2, ← h4]
    exact h3
  rw [hR] at h5
  nlinarith [h5]

/-- **Maclaurin's inequality** for nonnegative reals: the mean of the products over the
`k`-subsets of `s` is at most the `k`-th power of the mean. -/
theorem esym_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    esym x s k ≤ (#s).choose k * ((∑ i ∈ s, x i) / #s) ^ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases k with _ | k
    · simp [esym]
    · simp [esym, powersetCard_eq_empty.mpr (show #(∅ : Finset ι) < k + 1 by simp)]
  have hn : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  induction k with
  | zero => simp [esym_zero]
  | succ k ih =>
    rcases k with _ | k
    · rw [esym_one]
      simp [mul_div_cancel₀ _ hn.ne']
    · have hstep := esym_step hx s k
      rcases le_or_gt (#s) (k + 1) with hle | hlt
      · have h0 : esym x s (k + 1 + 1) = 0 := by
          unfold esym
          rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
        rw [h0]
        positivity
      · have hc : ((#s).choose (k + 2) : ℝ) * (k + 2) = (#s).choose (k + 1) * ((#s : ℝ) - (k + 1)) := by
          have h := Nat.choose_succ_right_eq (#s) (k + 1)
          have h' : (((#s).choose (k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) =
              (((#s).choose (k + 1) * (#s - (k + 1)) : ℕ) : ℝ) := by rw [h]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le] at h'
          push_cast at h'
          linarith
        have hpos : (0 : ℝ) < (#s : ℝ) - (k + 1) := by
          have : ((k + 1 : ℕ) : ℝ) < #s := by exact_mod_cast hlt
          push_cast at this
          linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have e1 : (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
            ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hpos.le hS))
        have e2 : ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) =
            (#s : ℝ) * (k + 2) * ((#s).choose (k + 2) * ((∑ i ∈ s, x i) / #s) ^ (k + 2)) := by
          have hcancel : (#s : ℝ) * ((∑ i ∈ s, x i) / #s) = ∑ i ∈ s, x i :=
            mul_div_cancel₀ _ hn.ne'
          calc ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
                ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1))
              = ((#s).choose (k + 1) * ((#s : ℝ) - (k + 1))) * (∑ i ∈ s, x i) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by ring
            _ = ((#s).choose (k + 2) * (k + 2)) * ((#s : ℝ) * ((∑ i ∈ s, x i) / #s)) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by rw [hc, hcancel]
            _ = _ := by ring
        rw [e2] at e1
        exact le_of_mul_le_mul_left e1 (by positivity)

end Maclaurin

section Rademacher

/-- The sign `±1` coded by a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sum_bool_exp_sg (a : ℝ) : ∑ b : Bool, Real.exp (sg b * a) = 2 * Real.cosh a := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp [sg]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The moment generating function of a Rademacher sum. -/
theorem rademacher_mgf (a : J → ℝ) :
    ∑ e : J → Bool, Real.exp (∑ c, sg (e c) * a c) =
      2 ^ Fintype.card J * ∏ c, Real.cosh (a c) := by
  simp_rw [Real.exp_sum]
  have h := prod_univ_sum (fun _ : J => (univ : Finset Bool)) (fun c b => Real.exp (sg b * a c))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [sum_bool_exp_sg, prod_mul_distrib, prod_const, card_univ]

omit [DecidableEq J] in
theorem prod_cosh_le (y : J → ℝ) : ∏ c, Real.cosh (y c) ≤ Real.exp ((∑ c, y c ^ 2) / 2) := by
  rw [sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun c _ => (Real.cosh_pos _).le) fun c _ => Real.cosh_le_exp_half_sq _

theorem integral_exp_mul_gaussian (t : ℝ) :
    ∫ g, Real.exp (t * g) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simpa [mgf] using h

theorem integral_exp_sq_gaussian {s : ℝ} (hs : s < 1 / 2) :
    ∫ g, Real.exp (s * g ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hb : 0 < 1 / 2 - s := by linarith
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_gaussian]
  have h2 : Real.pi / (1 / 2 - s) = 2 * Real.pi / (1 - 2 * s) := by
    field_simp
  rw [h2, Real.sqrt_div (by positivity), ← div_eq_inv_mul,
    div_div_cancel_left₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

theorem integrable_exp_sq_gaussian {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun g : ℝ => Real.exp (s * g ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_exp_sq_gaussian hs] at h0
  have : 0 < √(1 - 2 * s) := Real.sqrt_pos.mpr (by linarith)
  exact (inv_pos.mpr this).ne' h0

/-- The moment generating function of the square of a Rademacher sum (Gaussian
linearization): `E exp (s (a·ε)²) ≤ (1 - 2 s ‖a‖²)^(-1/2)`. -/
theorem rademacher_sq_mgf (a : J → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs : 2 * s * ∑ c, a c ^ 2 < 1) :
    (∑ e : J → Bool, Real.exp (s * (∑ c, sg (e c) * a c) ^ 2)) / 2 ^ Fintype.card J ≤
      (√(1 - 2 * s * ∑ c, a c ^ 2))⁻¹ := by
  set A := ∑ c, a c ^ 2 with hA
  have hsA : s * A < 1 / 2 := by linarith
  have key : ∀ (e : J → Bool) (g : ℝ), ∑ c, sg (e c) * (√(2 * s) * g * a c) =
      (√(2 * s) * ∑ c, sg (e c) * a c) * g := by
    intro e g
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun c _ => by ring
  have h1 : ∀ e : J → Bool, Real.exp (s * (∑ c, sg (e c) * a c) ^ 2) =
      ∫ g, Real.exp (∑ c, sg (e c) * (√(2 * s) * g * a c)) ∂(gaussianReal 0 1) := by
    intro e
    have h := integral_exp_mul_gaussian (√(2 * s) * ∑ c, sg (e c) * a c)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    simp_rw [key]
    rw [h]
    congr 1
    ring
  have hint : ∀ e : J → Bool, Integrable
      (fun g : ℝ => Real.exp (∑ c, sg (e c) * (√(2 * s) * g * a c))) (gaussianReal 0 1) := by
    intro e
    simp_rw [key]
    exact integrable_exp_mul_gaussianReal _
  simp_rw [h1]
  rw [← MeasureTheory.integral_finsetSum _ fun e _ => hint e]
  simp_rw [rademacher_mgf]
  rw [div_le_iff₀ (by positivity)]
  have h2 : ∫ g, (2 : ℝ) ^ Fintype.card J * ∏ c, Real.cosh (√(2 * s) * g * a c)
        ∂(gaussianReal 0 1) ≤
      ∫ g, (2 : ℝ) ^ Fintype.card J * Real.exp (s * A * g ^ 2) ∂(gaussianReal 0 1) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun g => ?_)
      ((integrable_exp_sq_gaussian hsA).const_mul _) (ae_of_all _ fun g => ?_)
    · exact mul_nonneg (by positivity) (prod_nonneg fun c _ => (Real.cosh_pos _).le)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (prod_cosh_le _).trans (le_of_eq ?_)
      congr 1
      simp_rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * s by positivity)]
      rw [hA, mul_sum, sum_mul, sum_div]
      exact sum_congr rfl fun c _ => by ring
  refine h2.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_sq_gaussian hsA, mul_comm]
  congr 3
  ring

/-- The trace form of the Gaussian step of hr.md Lemma 3.4: for a real matrix `B`,
`E exp (θ ‖B ε‖²) ≤ (1 - 2 θ tr BᵀB)^(-1/2)`. -/
theorem rademacher_quadratic_mgf {ι : Type*} [Fintype ι] (B : ι → J → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : 2 * θ * ∑ j, ∑ c, B j c ^ 2 < 1) :
    (∑ e : J → Bool, Real.exp (θ * ∑ j, (∑ c, sg (e c) * B j c) ^ 2)) / 2 ^ Fintype.card J ≤
      (√(1 - 2 * θ * ∑ j, ∑ c, B j c ^ 2))⁻¹ := by
  set τ : ι → ℝ := fun j => ∑ c, B j c ^ 2 with hτ
  set T := ∑ j, τ j with hT
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => sum_nonneg fun c _ => sq_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => hτ0 j
  have hK : 1 ≤ (√(1 - 2 * θ * T))⁻¹ := by
    rw [one_le_inv₀ (Real.sqrt_pos.mpr (by linarith))]
    exact Real.sqrt_le_one.mpr (by nlinarith [mul_nonneg hθ hT0]) |>.trans le_rfl
  rcases hT0.eq_or_lt with hT' | hTpos
  · have hz : ∀ j c, B j c = 0 := by
      intro j c
      have h1 : τ j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => hτ0 j).mp hT'.symm j (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (B j c)).mp h1 c (mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
    simp only [hz, mul_zero, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rw [div_self (by positivity)]
    exact hK
  have hpt : ∀ e : J → Bool, Real.exp (θ * ∑ j, (∑ c, sg (e c) * B j c) ^ 2) ≤
      ∑ j, (τ j / T) * Real.exp (θ * T / τ j * (∑ c, sg (e c) * B j c) ^ 2) := by
    intro e
    have hconv := convexOn_exp.map_sum_le (t := univ) (w := fun j => τ j / T)
      (p := fun j => θ * T / τ j * (∑ c, sg (e c) * B j c) ^ 2)
      (fun j _ => div_nonneg (hτ0 j) hT0) (by rw [← sum_div, div_self hTpos.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    refine le_trans (le_of_eq ?_) hconv
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rcases (hτ0 j).eq_or_lt with h0 | hpos
    · have hz : ∀ c, B j c = 0 := fun c =>
        pow_eq_zero_iff (two_ne_zero) |>.mp
          ((sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (B j c)).mp h0.symm c (mem_univ _))
      simp [hz, ← h0]
    · field_simp
  have hrow : ∀ j, (∑ e : J → Bool,
      Real.exp (θ * T / τ j * (∑ c, sg (e c) * B j c) ^ 2)) / 2 ^ Fintype.card J ≤
        (√(1 - 2 * θ * T))⁻¹ := by
    intro j
    rcases (hτ0 j).eq_or_lt with h0 | hpos
    · simp only [← h0, div_zero, zero_mul, Real.exp_zero, sum_const, card_univ, nsmul_eq_mul,
        mul_one]
      rw [Fintype.card_fun, Fintype.card_bool]
      push_cast
      rw [div_self (by positivity)]
      exact hK
    · have hs : 2 * (θ * T / τ j) * ∑ c, B j c ^ 2 = 2 * θ * T := by
        change 2 * (θ * T / τ j) * τ j = 2 * θ * T
        field_simp
      have := rademacher_sq_mgf (B j) (s := θ * T / τ j) (by positivity) (by rw [hs]; exact h)
      rwa [hs] at this
  calc (∑ e : J → Bool, Real.exp (θ * ∑ j, (∑ c, sg (e c) * B j c) ^ 2)) / 2 ^ Fintype.card J
      ≤ (∑ e : J → Bool, ∑ j, (τ j / T) *
          Real.exp (θ * T / τ j * (∑ c, sg (e c) * B j c) ^ 2)) / 2 ^ Fintype.card J :=
        div_le_div_of_nonneg_right (sum_le_sum fun e _ => hpt e) (by positivity)
    _ = ∑ j, (τ j / T) * ((∑ e : J → Bool,
          Real.exp (θ * T / τ j * (∑ c, sg (e c) * B j c) ^ 2)) / 2 ^ Fintype.card J) := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum, mul_div_assoc]
    _ ≤ ∑ j, (τ j / T) * (√(1 - 2 * θ * T))⁻¹ :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (div_nonneg (hτ0 j) hT0)
    _ = (√(1 - 2 * θ * T))⁻¹ := by rw [← sum_mul, ← sum_div, div_self hTpos.ne', one_mul]

end Rademacher

section Hoeffding

open scoped ENNReal in
/-- **Hoeffding's lemma** for the uniform law on a finite type, from Mathlib's
`hasSubgaussianMGF_of_mem_Icc`. -/
theorem hoeffding_fin {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) {a b : ℝ}
    (hX : ∀ ω, X ω ∈ Set.Icc a b) :
    (∑ ω, Real.exp (X ω)) / Fintype.card Ω ≤
      Real.exp ((∑ ω, X ω) / Fintype.card Ω + (b - a) ^ 2 / 8) := by
  let : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  set μ : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count with hμ
  have hcard : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel hcard (by simp)⟩
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂μ = (∑ ω, f ω) / Fintype.card Ω := by
    intro f
    rw [hμ, integral_smul_measure, integral_count]
    simp [div_eq_inv_mul]
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := a) (b := b)
    (Measurable.of_discrete).aemeasurable (ae_of_all _ hX)
  have h1 := hsub.mgf_le 1
  have hab : a ≤ b := (hX (Classical.arbitrary Ω)).1.trans (hX _).2
  have hc : (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b - a) ^ 2 / 4 := by
    push_cast
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    ring
  rw [hc, mgf, hint, hint] at h1
  simp only [one_mul, Real.exp_sub, ← sum_div] at h1
  rw [div_div, div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity), Real.exp_add]
  have h8 : (b - a) ^ 2 / 4 * 1 ^ 2 / 2 = (b - a) ^ 2 / 8 := by ring
  rw [h8] at h1
  nlinarith [h1]

theorem two_point_mean_le (m f : ℝ) :
    (1 - f) * m ^ 2 + f * (m + 1) ^ 2 ≤ (m + f) ^ 2 + 1 / 4 := by
  nlinarith [sq_nonneg (f - 1 / 2)]

theorem two_point_range_le (m : ℝ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (2 * m + 1) ^ 2 / 8 ≤ (m + f) ^ 2 + 1 / 4 := by
  nlinarith [sq_nonneg (2 * m + 4 * f - 1), mul_nonneg hf0 (sub_nonneg.mpr hf1)]

/-- Step 3 of hr.md Lemma 3.4 for one coordinate. The top digit `⌊(z + u) / 256⌋` of `z` plus a
uniform offset has `E exp (c t²) ≤ exp ((c + c²) (z² / 65536 + 1/4))`. -/
theorem top_digit_mgf (z : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ u : Fin 256, Real.exp (c * (((z + (u : ℕ)) / 256 : ℤ) : ℝ) ^ 2)) / 256 ≤
      Real.exp ((c + c ^ 2) * ((z : ℝ) ^ 2 / 65536 + 1 / 4)) := by
  set n : ℤ := z / 256 with hn
  set r : ℕ := (z % 256).toNat with hr
  have hr256 : r < 256 := by omega
  have hz : z = 256 * n + r := by omega
  have hsplit : ∀ f : ℤ → ℝ, ∑ u : Fin 256, f ((z + (u : ℕ)) / 256) =
      (256 - r : ℝ) * f n + r * f (n + 1) := by
    intro f
    rw [Fin.sum_univ_eq_sum_range (fun u : ℕ => f ((z + u) / 256)) 256,
      ← sum_range_add_sum_Ico _ (show 256 - r ≤ 256 by omega)]
    have h1 : ∀ u ∈ range (256 - r), f ((z + (u : ℕ)) / 256) = f n := by
      intro u hu
      rw [mem_range] at hu
      congr 1
      omega
    have h2 : ∀ u ∈ Ico (256 - r) 256, f ((z + (u : ℕ)) / 256) = f (n + 1) := by
      intro u hu
      rw [mem_Ico] at hu
      congr 1
      omega
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, card_range, Nat.card_Ico,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    ring
  set x : ℝ := c * (n : ℝ) ^ 2 with hx
  set y : ℝ := c * ((n : ℝ) + 1) ^ 2 with hy
  have hmem : ∀ u : Fin 256, c * (((z + (u : ℕ)) / 256 : ℤ) : ℝ) ^ 2 ∈ Set.Icc (min x y) (max x y) := by
    intro u
    have hcase : (z + (u : ℕ)) / 256 = n ∨ (z + (u : ℕ)) / 256 = n + 1 := by omega
    rcases hcase with h | h <;> rw [h]
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · push_cast
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hH := hoeffding_fin (fun u : Fin 256 => c * (((z + (u : ℕ)) / 256 : ℤ) : ℝ) ^ 2) hmem
  rw [Fintype.card_fin] at hH
  push_cast at hH
  refine hH.trans (Real.exp_le_exp.mpr ?_)
  have hsum := hsplit fun t => c * (t : ℝ) ^ 2
  rw [hsum, max_sub_min_eq_abs, sq_abs]
  push_cast
  set f : ℝ := (r : ℝ) / 256 with hf
  have hf0 : 0 ≤ f := by positivity
  have hf1 : f ≤ 1 := by
    rw [hf, div_le_one (by norm_num)]
    exact_mod_cast hr256.le
  have hzr : (z : ℝ) = 256 * ((n : ℝ) + f) := by
    rw [hf, hz]
    push_cast
    ring
  have hrf : (r : ℝ) = 256 * f := by rw [hf]; ring
  rw [hzr, hrf, hx, hy]
  have e1 := two_point_mean_le (n : ℝ) f
  have e2 := two_point_range_le (n : ℝ) hf0 hf1
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  calc ((256 - 256 * f) * (c * (n : ℝ) ^ 2) + 256 * f * (c * ((n : ℝ) + 1) ^ 2)) / 256 +
        (c * ((n : ℝ) + 1) ^ 2 - c * (n : ℝ) ^ 2) ^ 2 / 8
      = c * ((1 - f) * (n : ℝ) ^ 2 + f * ((n : ℝ) + 1) ^ 2) +
          c ^ 2 * ((2 * (n : ℝ) + 1) ^ 2 / 8) := by ring
    _ ≤ c * (((n : ℝ) + f) ^ 2 + 1 / 4) + c ^ 2 * (((n : ℝ) + f) ^ 2 + 1 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hc) (mul_le_mul_of_nonneg_left e2 hc2)
    _ = (c + c ^ 2) * ((256 * ((n : ℝ) + f)) ^ 2 / 65536 + 1 / 4) := by ring

end Hoeffding

section MaskRow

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

/-- The cell `s` as the mask sees it at coefficient `k` of the product in `Z[X]/(X^128 + 1)`. -/
def aligned (s : Fin 128 → ℤ) (k i : Fin 128) : ℤ := if i ≤ k then s (k - i) else -s (k - i)

/-- Coefficient `k` of the negacyclic product `c * s` in `Z[X]/(X^128 + 1)`. -/
def nega (c s : Fin 128 → ℤ) (k : Fin 128) : ℤ := ∑ i, c i * aligned s k i

theorem sum_aligned_sq (s : Fin 128 → ℤ) (k : Fin 128) (g : ℤ → ℝ) (hg : ∀ x, g (-x) = g x) :
    ∑ i, g (aligned s k i) = ∑ x, g (s x) := by
  rw [← Equiv.sum_comp (Equiv.subLeft k) fun x => g (s x)]
  refine sum_congr rfl fun i _ => ?_
  unfold aligned
  split_ifs
  · rfl
  · rw [hg]; rfl

theorem nega_maskOf (A : Finset (Fin 128)) (e : Fin 128 → Bool) (s : Fin 128 → ℤ) (k : Fin 128) :
    ((nega (maskOf A e) s k : ℤ) : ℝ) =
      ∑ i, sg (e i) * (if i ∈ A then (aligned s k i : ℝ) else 0) := by
  unfold nega maskOf
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> cases e i <;> simp [hi, sg]

/-- Step 1 of hr.md Lemma 3.4: the fair signs give a product of hyperbolic cosines. -/
theorem sign_mgf (A : Finset (Fin 128)) (s : Fin 128 → ℤ) (k : Fin 128) (h : ℝ) :
    (∑ e : Fin 128 → Bool, Real.exp (h * (nega (maskOf A e) s k : ℤ))) / 2 ^ 128 =
      ∏ i ∈ A, Real.cosh (h * aligned s k i) := by
  have h1 : ∀ e : Fin 128 → Bool, h * ((nega (maskOf A e) s k : ℤ) : ℝ) =
      ∑ i, sg (e i) * (if i ∈ A then h * (aligned s k i : ℝ) else 0) := by
    intro e
    rw [nega_maskOf, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [rademacher_mgf, Fintype.card_fin, mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [apply_ite Real.cosh, Real.cosh_zero]
  rw [prod_ite_mem, univ_inter]

/-- The chord of the exponential on `[0, 256]`: `exp (h² v / 2) ≤ 1 + β v`. -/
theorem exp_chord (h : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 256) :
    Real.exp (h ^ 2 / 2 * v) ≤ 1 + (Real.exp (128 * h ^ 2) - 1) / 256 * v := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (128 * h ^ 2))
    (show 0 ≤ 1 - v / 256 by rw [sub_nonneg, div_le_one (by norm_num)]; exact hv)
    (show 0 ≤ v / 256 by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have e : v / 256 * (128 * h ^ 2) = h ^ 2 / 2 * v := by ring
  rw [e] at hconv
  linarith

/-- `β(h) = (e^{128 h²} − 1) / 256`, the chord slope of hr.md Lemma 3.4 Step 2. -/
noncomputable def bet (h : ℝ) : ℝ := (Real.exp (128 * h ^ 2) - 1) / 256

theorem bet_nonneg (h : ℝ) : 0 ≤ bet h := by
  unfold bet
  have : 1 ≤ Real.exp (128 * h ^ 2) := Real.one_le_exp (by positivity)
  exact div_nonneg (by linarith) (by norm_num)

theorem cosh_le_chord (h : ℝ) {v : ℝ} (hv : v ^ 2 ≤ 256) :
    Real.cosh (h * v) ≤ 1 + bet h * v ^ 2 := by
  refine (Real.cosh_le_exp_half_sq _).trans ?_
  have := exp_chord h (sq_nonneg v) hv
  rwa [show h ^ 2 / 2 * v ^ 2 = (h * v) ^ 2 / 2 by ring] at this

variable {ι : Type*} [DecidableEq ι]

/-- Maclaurin's inequality on one cylinder. -/
theorem cyl_sum_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {fx U : Finset ι} (hd : Disjoint fx U)
    (k : ℕ) :
    ∑ A ∈ U.powersetCard k, ∏ i ∈ fx ∪ A, x i ≤
      (∏ i ∈ fx, x i) * ((#U).choose k * ((∑ i ∈ U, x i) / #U) ^ k) := by
  have h1 : ∑ A ∈ U.powersetCard k, ∏ i ∈ fx ∪ A, x i = (∏ i ∈ fx, x i) * esym x U k := by
    unfold esym
    rw [mul_sum]
    refine sum_congr rfl fun A hA => ?_
    exact prod_union (disjoint_of_subset_right (mem_powersetCard.mp hA).1 hd)
  rw [h1]
  exact mul_le_mul_of_nonneg_left (esym_le hx U k) (prod_nonneg fun i _ => hx i)

/-- The exponent charged to a cylinder beyond `γ ‖s‖²` (`mkparams.psi`): the fixed positions,
and the surplus of the cylinders with `kk / a > 31 / 126` against the cell energy `14336`. -/
noncomputable def Cyl.kappa (c : Cyl) : ℝ :=
  256 * (1 - (c.kk : ℝ) / c.a) * c.fx.length + max 0 ((c.kk : ℝ) / c.a - 31 / 126) * 14336

/-- `W` of hr.md Lemma 3.4 as a function of the chord slope `β`. -/
noncomputable def Wf (b : ℝ) : ℝ :=
  (cyls.map fun c => ((c.a.choose c.kk : ℕ) : ℝ) * Real.exp (b * c.kappa)).sum / 2 ^ 98

/-- `γ = 31 β / 126`. -/
noncomputable def gam (h : ℝ) : ℝ := bet h * 31 / 126

theorem Cyl.card_free {c : Cyl} (hc : c.a ≤ 128) : #c.free = c.a := by
  unfold Cyl.free
  rw [Fin.card_filter_val_lt, min_eq_right hc]

theorem Cyl.card_fixed_le (c : Cyl) : #c.fixed ≤ c.fx.length := by
  refine (card_le_card_of_injOn (fun i : Fin 128 => i.val) (t := c.fx.toFinset) ?_ ?_).trans
    (List.toFinset_card_le _)
  · intro i hi
    simpa [Cyl.fixed] using hi
  · exact fun i _ j _ hij => Fin.ext hij

theorem Cyl.disjoint {c : Cyl} (hc : ∀ f ∈ c.fx, c.a ≤ f) : Disjoint c.fixed c.free := by
  rw [disjoint_left]
  intro i h1 h2
  simp only [Cyl.fixed, Cyl.free, mem_filter, mem_univ, true_and] at h1 h2
  exact absurd (hc _ h1) (not_le.mpr h2)

theorem cyl_exponent_le {β ρ Vf Vu V L : ℝ} (hβ : 0 ≤ β) (hρ1 : ρ ≤ 1)
    (hVf0 : 0 ≤ Vf) (hVu0 : 0 ≤ Vu) (hVfu : Vf + Vu ≤ V) (hV : V ≤ 14336) (hVf : Vf ≤ 256 * L) :
    β * Vf + β * ρ * Vu ≤
      β * (256 * (1 - ρ) * L + max 0 (ρ - 31 / 126) * 14336) + β * 31 / 126 * V := by
  have hm : (ρ - 31 / 126) * (Vf + Vu) ≤ max 0 (ρ - 31 / 126) * 14336 := by
    rcases le_total (ρ - 31 / 126) 0 with hneg | hpos
    · rw [max_eq_left hneg]
      nlinarith
    · rw [max_eq_right hpos]
      nlinarith
  have h1 : (1 - ρ) * Vf ≤ (1 - ρ) * (256 * L) :=
    mul_le_mul_of_nonneg_left hVf (by linarith)
  have key : Vf + ρ * Vu ≤ 256 * (1 - ρ) * L + max 0 (ρ - 31 / 126) * 14336 + 31 / 126 * V := by
    nlinarith
  have := mul_le_mul_of_nonneg_left key hβ
  nlinarith

/-- Steps 1 and 2 of hr.md Lemma 3.4 on one cylinder. -/
theorem cyl_row_le (h : ℝ) (v : Fin 128 → ℝ) (hv : ∀ i, v i ^ 2 ≤ 256)
    (hV : ∑ i, v i ^ 2 ≤ 14336) {c : Cyl} (hc1 : c.kk ≤ c.a) (hc2 : 0 < c.a) (hc3 : c.a ≤ 128)
    (hc4 : ∀ f ∈ c.fx, c.a ≤ f) :
    ∑ A ∈ c.free.powersetCard c.kk, ∏ i ∈ c.fixed ∪ A, Real.cosh (h * v i) ≤
      ((c.a.choose c.kk : ℕ) : ℝ) * Real.exp (bet h * c.kappa) *
        Real.exp (gam h * ∑ i, v i ^ 2) := by
  have hβ := bet_nonneg h
  set β := bet h with hβdef
  have hx0 : ∀ i, 0 ≤ 1 + β * v i ^ 2 := fun i => by positivity
  have hstep1 : ∑ A ∈ c.free.powersetCard c.kk, ∏ i ∈ c.fixed ∪ A, Real.cosh (h * v i) ≤
      ∑ A ∈ c.free.powersetCard c.kk, ∏ i ∈ c.fixed ∪ A, (1 + β * v i ^ 2) :=
    sum_le_sum fun A _ => Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
      fun i _ => cosh_le_chord h (hv i)
  refine hstep1.trans ((cyl_sum_le hx0 (Cyl.disjoint hc4) c.kk).trans ?_)
  rw [Cyl.card_free hc3]
  have hVall : ∑ i, v i ^ 2 ≤ 14336 := hV
  have ha : (0 : ℝ) < c.a := by exact_mod_cast hc2
  set Vf := ∑ i ∈ c.fixed, v i ^ 2 with hVf
  set Vu := ∑ i ∈ c.free, v i ^ 2 with hVu
  set V := ∑ i, v i ^ 2 with hVdef
  set ρ : ℝ := (c.kk : ℝ) / c.a with hρ
  have hk : c.kappa = 256 * (1 - ρ) * c.fx.length + max 0 (ρ - 31 / 126) * 14336 := rfl
  have hcard := Cyl.card_free hc3
  have hdis := Cyl.disjoint hc4
  have hfixle : (#c.fixed : ℝ) ≤ c.fx.length := by exact_mod_cast c.card_fixed_le
  have hgam : gam h = β * 31 / 126 := rfl
  clear_value β Vf Vu V ρ
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one ha]
    exact_mod_cast hc1
  have hVf0 : 0 ≤ Vf := hVf ▸ sum_nonneg fun i _ => sq_nonneg _
  have hVu0 : 0 ≤ Vu := hVu ▸ sum_nonneg fun i _ => sq_nonneg _
  have hVfu : Vf + Vu ≤ V := by
    rw [hVf, hVu, hVdef, ← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have hVf256 : Vf ≤ 256 * c.fx.length := by
    have h1 : Vf ≤ ∑ _i ∈ c.fixed, (256 : ℝ) := hVf ▸ sum_le_sum fun i _ => hv i
    rw [sum_const, nsmul_eq_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfixle (by norm_num))
  have hfix : ∏ i ∈ c.fixed, (1 + β * v i ^ 2) ≤ Real.exp (β * Vf) := by
    rw [hVf, mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => hx0 i) fun i _ => by
      rw [add_comm]; exact Real.add_one_le_exp _
  have hfree : ((∑ i ∈ c.free, (1 + β * v i ^ 2)) / c.a) ^ c.kk ≤ Real.exp (β * ρ * Vu) := by
    have h1 : (∑ i ∈ c.free, (1 + β * v i ^ 2)) / c.a = 1 + β * Vu / c.a := by
      rw [sum_add_distrib, sum_const, hcard, nsmul_eq_mul, mul_one, ← mul_sum,
        add_div, div_self ha.ne', hVu]
    rw [h1]
    have h2 : 1 + β * Vu / c.a ≤ Real.exp (β * Vu / c.a) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, hρ]
    exact congrArg Real.exp (by ring)
  have hexp : β * Vf + β * ρ * Vu ≤ β * c.kappa + gam h * V := by
    rw [hgam, hk]
    exact cyl_exponent_le hβ hρ1 hVf0 hVu0 hVfu hVall hVf256
  calc (∏ i ∈ c.fixed, (1 + β * v i ^ 2)) *
        ((c.a.choose c.kk : ℕ) * ((∑ i ∈ c.free, (1 + β * v i ^ 2)) / c.a) ^ c.kk)
      ≤ Real.exp (β * Vf) * ((c.a.choose c.kk : ℕ) * Real.exp (β * ρ * Vu)) :=
        mul_le_mul hfix (mul_le_mul_of_nonneg_left hfree (by positivity))
          (by positivity) (by positivity)
    _ = ((c.a.choose c.kk : ℕ) : ℝ) * Real.exp (β * Vf + β * ρ * Vu) := by
        rw [Real.exp_add]; ring
    _ ≤ ((c.a.choose c.kk : ℕ) : ℝ) * Real.exp (β * c.kappa + gam h * V) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- **Steps 1 and 2 of hr.md Lemma 3.4.** For a cell `s` with entries of square at most 256 and
energy at most 14336, one mask row has `E exp (h (c s)_k) ≤ W · exp (γ ‖s‖²)`. -/
theorem mask_row_mgf (h : ℝ) (s : Fin 128 → ℤ) (k : Fin 128) (hs : ∀ x, s x ^ 2 ≤ 256)
    (hE : ∑ x, s x ^ 2 ≤ 14336) :
    maskE (fun c => Real.exp (h * (nega c s k : ℤ))) ≤
      Wf (bet h) * Real.exp (gam h * ∑ x, (s x : ℝ) ^ 2) := by
  unfold maskE suppE Wf
  simp_rw [sign_mgf]
  rw [div_mul_eq_mul_div, ← List.sum_map_mul_right]
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun c hc => ?_) (by positivity)
  obtain ⟨h1, h2, h3, -, -, h4⟩ := cyls_valid c hc
  have hsq : ∑ i, ((aligned s k i : ℤ) : ℝ) ^ 2 = ∑ x, (s x : ℝ) ^ 2 :=
    sum_aligned_sq s k (fun x => (x : ℝ) ^ 2) fun x => by push_cast; ring
  have hv : ∀ i, ((aligned s k i : ℤ) : ℝ) ^ 2 ≤ 256 := by
    intro i
    have : (aligned s k i) ^ 2 ≤ 256 := by
      unfold aligned
      split_ifs
      · exact hs _
      · rw [neg_sq]; exact hs _
    exact_mod_cast this
  have hV : ∑ i, ((aligned s k i : ℤ) : ℝ) ^ 2 ≤ 14336 := by
    rw [hsq]
    exact_mod_cast hE
  have := cyl_row_le h (fun i => (aligned s k i : ℝ)) hv hV h1 h2 h3 fun f hf => (h4 f hf).1
  rw [hsq] at this
  exact this

end MaskRow

section Model

theorem suppE_mono {F G : Finset (Fin 128) → ℝ} (h : ∀ A, F A ≤ G A) : suppE F ≤ suppE G :=
  div_le_div_of_nonneg_right
    (List.sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _) (by positivity)

theorem suppE_const_mul (a : ℝ) (F : Finset (Fin 128) → ℝ) :
    suppE (fun A => a * F A) = a * suppE F := by
  unfold suppE
  simp_rw [← mul_sum]
  rw [List.sum_map_mul_left, mul_div_assoc]

theorem maskE_mono {F G : (Fin 128 → ℤ) → ℝ} (h : ∀ c, F c ≤ G c) : maskE F ≤ maskE G :=
  suppE_mono fun _ => div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

theorem maskE_const_mul (a : ℝ) (F : (Fin 128 → ℤ) → ℝ) :
    maskE (fun c => a * F c) = a * maskE F := by
  unfold maskE
  simp_rw [← mul_sum, mul_div_assoc]
  exact suppE_const_mul a _

theorem maskE_mul_const (a : ℝ) (F : (Fin 128 → ℤ) → ℝ) :
    maskE (fun c => F c * a) = maskE F * a := by
  simp_rw [mul_comm _ a]
  exact maskE_const_mul a F

theorem maskE_zero : maskE (fun _ => 0) = 0 := by
  have := maskE_const_mul 0 fun _ => 0
  simpa using this

theorem maskE_nonneg {F : (Fin 128 → ℤ) → ℝ} (h : ∀ c, 0 ≤ F c) : 0 ≤ maskE F :=
  maskE_zero ▸ maskE_mono h

/-- The top digit of `z` plus an offset. The offset is `u - 136` with `u` uniform on `[0, 256)`,
which is uniform on the window `[-136, 119]`, and `y = z + u - 136 = l + 256 t` with the low part
`l` in the window. -/
def topDigit (z : ℤ) (u : Fin 256) : ℤ := (z + (u : ℕ)) / 256

/-- Step 3 of hr.md Lemma 3.4: independent offsets. -/
theorem offset_mgf {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    (∑ u : ι → Fin 256, Real.exp (∑ i, c i * ((topDigit (z i) (u i) : ℤ) : ℝ) ^ 2)) /
        256 ^ Fintype.card ι ≤
      Real.exp (∑ i, (c i + c i ^ 2) * ((z i : ℝ) ^ 2 / 65536 + 1 / 4)) := by
  simp_rw [Real.exp_sum]
  have h := prod_univ_sum (fun _ : ι => (univ : Finset (Fin 256)))
    (fun i u => Real.exp (c i * ((topDigit (z i) u : ℤ) : ℝ) ^ 2))
  rw [Fintype.piFinset_univ] at h
  rw [← h, ← card_univ, ← prod_const, ← prod_div_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => top_digit_mgf (z i) (hc i)

/-- Coefficient `j` of an L2 response element: the sum over the 30 rows of mask times cell. The
masks have supports `A r` and signs `e (r, ·)`. -/
def resp (S : Fin 30 → Fin 128 → ℤ) (A : Fin 30 → Finset (Fin 128))
    (e : Fin 30 × Fin 128 → Bool) (j : Fin 128) : ℤ :=
  ∑ r, nega (maskOf (A r) fun i => e (r, i)) (S r) j

theorem resp_cast (S : Fin 30 → Fin 128 → ℤ) (A : Fin 30 → Finset (Fin 128))
    (e : Fin 30 × Fin 128 → Bool) (j : Fin 128) :
    ((resp S A e j : ℤ) : ℝ) = ∑ c : Fin 30 × Fin 128,
      sg (e c) * (if c.2 ∈ A c.1 then (aligned (S c.1) j c.2 : ℝ) else 0) := by
  unfold resp
  push_cast
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => nega_maskOf _ _ _ _

theorem sum_aligned_right (s : Fin 128 → ℤ) (i : Fin 128) (g : ℤ → ℝ) (hg : ∀ x, g (-x) = g x) :
    ∑ j, g (aligned s j i) = ∑ x, g (s x) := by
  rw [← Equiv.sum_comp (Equiv.subRight i) fun x => g (s x)]
  refine sum_congr rfl fun j _ => ?_
  unfold aligned
  split_ifs
  · rfl
  · rw [hg]; rfl

/-- The trace of Step 4 for one response element: `31 Σ_r ‖s_r‖²`. -/
theorem trace_le (S : Fin 30 → Fin 128 → ℤ) (hS : ∀ r, ∑ x, S r x ^ 2 ≤ 14336)
    (A : Fin 30 → Finset (Fin 128)) (hA : ∀ r, #(A r) ≤ 31) :
    ∑ j : Fin 128, ∑ c : Fin 30 × Fin 128,
      (if c.2 ∈ A c.1 then (aligned (S c.1) j c.2 : ℝ) else 0) ^ 2 ≤ 30 * 31 * 14336 := by
  have h1 : ∀ j : Fin 128, ∑ c : Fin 30 × Fin 128,
      (if c.2 ∈ A c.1 then (aligned (S c.1) j c.2 : ℝ) else 0) ^ 2 =
        ∑ r, ∑ i ∈ A r, (aligned (S r) j i : ℝ) ^ 2 := by
    intro j
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have h0 : ∀ i : Fin 128, (if i ∈ A r then (aligned (S r) j i : ℝ) else 0) ^ 2 =
        if i ∈ A r then (aligned (S r) j i : ℝ) ^ 2 else 0 := fun i => by
      split_ifs <;> simp
    simp_rw [h0]
    rw [sum_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ r, ∑ j, ∑ i ∈ A r, (aligned (S r) j i : ℝ) ^ 2 ≤ 31 * 14336 := by
    intro r
    rw [sum_comm]
    have h3 : ∀ i ∈ A r, ∑ j, (aligned (S r) j i : ℝ) ^ 2 = ∑ x, (S r x : ℝ) ^ 2 := fun i _ =>
      sum_aligned_right (S r) i (fun x => (x : ℝ) ^ 2) fun x => by push_cast; ring
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    have h4 : (∑ x, (S r x : ℝ) ^ 2) ≤ 14336 := by exact_mod_cast hS r
    have h5 : (#(A r) : ℝ) ≤ 31 := by exact_mod_cast hA r
    have h6 : (0 : ℝ) ≤ ∑ x, (S r x : ℝ) ^ 2 := sum_nonneg fun x _ => sq_nonneg _
    exact mul_le_mul h5 h4 h6 (by norm_num)
  calc ∑ r : Fin 30, ∑ j, ∑ i ∈ A r, (aligned (S r) j i : ℝ) ^ 2
      ≤ ∑ _r : Fin 30, (31 * 14336 : ℝ) := sum_le_sum fun r _ => h2 r
    _ = 30 * 31 * 14336 := by simp; ring

/-- The packing of 128 logical digits into a physical cell, with the two properties that the
top-row bound uses. `pack128` below is the code's map. -/
structure Packing where
  /-- The packing map. -/
  pack : (Fin 128 → ℤ) → Fin 128 → ℤ
  /-- The energy weight of a logical digit. -/
  w : Fin 128 → ℝ
  w_nonneg : ∀ j, 0 ≤ w j
  w_le : ∀ j, w j ≤ 2
  sum_w : ∑ j, w j = 224
  sum_w_sq : ∑ j, w j ^ 2 = 416
  energy : ∀ t, ∑ x, ((pack t x : ℤ) : ℝ) ^ 2 = ∑ j, w j * (t j : ℝ) ^ 2
  bound : ∀ t, (∀ j, -8 ≤ t j ∧ t j ≤ 7) → ∀ x, pack t x ^ 2 ≤ 256

/-- The logical top digits of the two L2 response elements under one position of `S_3`. -/
def topCell (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (A : Fin 30 → Finset (Fin 128))
    (e : Fin 30 × Fin 128 → Bool) (u : Fin 2 × Fin 128 → Fin 256) (m : Fin 2) (j : Fin 128) : ℤ :=
  topDigit (resp (S m) A e j) (u (m, j))

/-- The two top cells pass the L2 range test: every top digit is in `[-8, 7]`. -/
def Legal (t : Fin 2 → Fin 128 → ℤ) : Prop := ∀ m j, -8 ≤ t m j ∧ t m j ≤ 7

instance (t : Fin 2 → Fin 128 → ℤ) : Decidable (Legal t) := by unfold Legal; infer_instance

/-- The contribution of the two top rows to coefficient `k` of `z_3[e]`. -/
def Ytop (P : Packing) (k : Fin 128) (t : Fin 2 → Fin 128 → ℤ) (c₀ c₁ : Fin 128 → ℤ) : ℤ :=
  nega c₀ (P.pack (t 0)) k + nega c₁ (P.pack (t 1)) k

/-- The expectation over the L2 signs `e`, the L2 offsets `u` at the two top elements, and the
two L3 masks of the top rows, all independent. -/
noncomputable def topE (F : (Fin 30 × Fin 128 → Bool) → (Fin 2 × Fin 128 → Fin 256) →
    (Fin 128 → ℤ) → (Fin 128 → ℤ) → ℝ) : ℝ :=
  (∑ e, (∑ u, maskE fun c₀ => maskE fun c₁ => F e u c₀ c₁) /
    256 ^ Fintype.card (Fin 2 × Fin 128)) / 2 ^ Fintype.card (Fin 30 × Fin 128)

/-- `γ″ = (γ + 2γ²) / 32768`. -/
noncomputable def gam2 (h : ℝ) : ℝ := (gam h + 2 * gam h ^ 2) / 32768

/-- `T = 2 · 31 · 30 · 14336`, the bound on the trace. -/
def Ttr : ℝ := 26664960

/-- `Ψ(h)` of hr.md Lemma 3.4, without rounding. -/
noncomputable def Psi (h : ℝ) : ℝ :=
  Wf (bet h) ^ 2 * Real.exp (112 * gam h + 208 * gam h ^ 2) * (√(1 - 2 * gam2 h * Ttr))⁻¹

theorem gam_nonneg (h : ℝ) : 0 ≤ gam h := by
  unfold gam
  have := bet_nonneg h
  positivity

theorem gam2_nonneg (h : ℝ) : 0 ≤ gam2 h := by
  unfold gam2
  have := gam_nonneg h
  positivity

theorem Wf_nonneg (b : ℝ) : 0 ≤ Wf b :=
  div_nonneg (List.sum_nonneg fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    positivity) (by positivity)

theorem sq_le_64 {a : ℤ} (h1 : -8 ≤ a) (h2 : a ≤ 7) : a ^ 2 ≤ 64 := by nlinarith

/-- The masks of the two top rows, given legal top cells (Steps 1 and 2 for both rows). -/
theorem two_rows_le (P : Packing) (k : Fin 128) (h : ℝ) (t : Fin 2 → Fin 128 → ℤ) :
    (maskE fun c₀ => maskE fun c₁ =>
        if Legal t then Real.exp (h * (Ytop P k t c₀ c₁ : ℤ)) else 0) ≤
      Wf (bet h) ^ 2 * Real.exp (∑ i : Fin 2 × Fin 128, gam h * P.w i.2 * (t i.1 i.2 : ℝ) ^ 2) := by
  have hW := Wf_nonneg (bet h)
  by_cases hL : Legal t
  · simp only [hL, ite_true]
    have hcell : ∀ m, maskE (fun c => Real.exp (h * (nega c (P.pack (t m)) k : ℤ))) ≤
        Wf (bet h) * Real.exp (gam h * ∑ j, P.w j * (t m j : ℝ) ^ 2) := by
      intro m
      have hb := P.bound (t m) (hL m)
      have hE : ∑ x, P.pack (t m) x ^ 2 ≤ 14336 := by
        have h1 : ∑ j, P.w j * (t m j : ℝ) ^ 2 ≤ ∑ j, P.w j * 64 := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg j)
          have h2 : (t m j) ^ 2 ≤ 64 := sq_le_64 (hL m j).1 (hL m j).2
          exact_mod_cast h2
        rw [← sum_mul, P.sum_w, ← P.energy] at h1
        have h3 : ((∑ x, P.pack (t m) x ^ 2 : ℤ) : ℝ) ≤ ((14336 : ℤ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast h3
      have := mask_row_mgf h (P.pack (t m)) k hb hE
      rwa [P.energy] at this
    have hsplit : ∀ c₀ c₁ : Fin 128 → ℤ, Real.exp (h * (Ytop P k t c₀ c₁ : ℤ)) =
        Real.exp (h * (nega c₀ (P.pack (t 0)) k : ℤ)) *
          Real.exp (h * (nega c₁ (P.pack (t 1)) k : ℤ)) := by
      intro c₀ c₁
      rw [← Real.exp_add]
      unfold Ytop
      push_cast
      ring_nf
    simp_rw [hsplit, maskE_const_mul, maskE_mul_const]
    have hprod := mul_le_mul (hcell 0) (hcell 1) (maskE_nonneg fun c => (Real.exp_pos _).le)
      (by positivity)
    refine hprod.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Real.exp_add]
    simp_rw [mul_assoc, ← mul_sum]
    ring
  · simp only [hL, ite_false, maskE_zero]
    positivity

/-- The exponent after Step 3, in terms of `γ″` and the constants `112γ + 208γ²`. -/
theorem offset_exponent_le (P : Packing) {g : ℝ} (hg : 0 ≤ g) (z : Fin 2 × Fin 128 → ℤ) :
    ∑ i : Fin 2 × Fin 128, (g * P.w i.2 + (g * P.w i.2) ^ 2) * ((z i : ℝ) ^ 2 / 65536 + 1 / 4) ≤
      112 * g + 208 * g ^ 2 + (g + 2 * g ^ 2) / 32768 * ∑ i, (z i : ℝ) ^ 2 := by
  have h1 : ∀ i : Fin 2 × Fin 128,
      (g * P.w i.2 + (g * P.w i.2) ^ 2) * ((z i : ℝ) ^ 2 / 65536 + 1 / 4) ≤
        (g * P.w i.2 + g ^ 2 * P.w i.2 ^ 2) / 4 + (g + 2 * g ^ 2) / 32768 * (z i : ℝ) ^ 2 := by
    intro i
    have hw0 := P.w_nonneg i.2
    have hw2 := P.w_le i.2
    have hz : (0 : ℝ) ≤ (z i : ℝ) ^ 2 := sq_nonneg _
    have hcoef : g * P.w i.2 + (g * P.w i.2) ^ 2 ≤ 2 * g + 4 * g ^ 2 := by
      have : (g * P.w i.2) ^ 2 ≤ (g * 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 hg) 2
      nlinarith [mul_le_mul_of_nonneg_left hw2 hg]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hz]
  refine (sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp_rw [← mul_sum, Fin.sum_univ_two, P.sum_w, P.sum_w_sq]
  ring

/-- Step 4 of hr.md Lemma 3.4 with the trace bounded by `T`. -/
theorem signs_step {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] (B : ι → J → ℝ)
    {θ T : ℝ} (hθ : 0 ≤ θ) (htr : ∑ i, ∑ c, B i c ^ 2 ≤ T) (hh : 2 * θ * T < 1) :
    (∑ e : J → Bool, Real.exp (θ * ∑ i, (∑ c, sg (e c) * B i c) ^ 2)) / 2 ^ Fintype.card J ≤
      (√(1 - 2 * θ * T))⁻¹ := by
  have hle := mul_le_mul_of_nonneg_left htr (show 0 ≤ 2 * θ by positivity)
  refine (rademacher_quadratic_mgf B hθ (lt_of_le_of_lt hle hh)).trans ?_
  exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- **hr.md Lemma 3.4.** For every packing with the two stated properties, every coefficient
`k`, every `S_2` whose 60 cells under the two top elements have energy at most 14336, every
choice of the 30 L2 supports of weight at most 31, and every real `h` with `2γ″T < 1`: the
expectation of `1{top cells legal} · exp (h · Y_top)` over the L2 signs, the L2 offsets of the two
top elements and the two L3 masks is at most `Ψ(h)`. Since `Ψ(-h) = Ψ(h)`, this covers both
signs. -/
theorem top_rows_mgf (P : Packing) (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ)
    (hS : ∀ m r, ∑ x, S m r x ^ 2 ≤ 14336) (A : Fin 30 → Finset (Fin 128))
    (hA : ∀ r, #(A r) ≤ 31) (h : ℝ) (hh : 2 * gam2 h * Ttr < 1) :
    topE (fun e u c₀ c₁ =>
      if Legal (topCell S A e u) then Real.exp (h * (Ytop P k (topCell S A e u) c₀ c₁ : ℤ))
      else 0) ≤ Psi h := by
  have hg := gam_nonneg h
  have hg2 := gam2_nonneg h
  have hW := Wf_nonneg (bet h)
  set C : ℝ := Wf (bet h) ^ 2 * Real.exp (112 * gam h + 208 * gam h ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hu : ∀ e : Fin 30 × Fin 128 → Bool,
      (∑ u, maskE fun c₀ => maskE fun c₁ =>
        if Legal (topCell S A e u) then Real.exp (h * (Ytop P k (topCell S A e u) c₀ c₁ : ℤ))
        else 0) / 256 ^ Fintype.card (Fin 2 × Fin 128) ≤
      C * Real.exp (gam2 h * ∑ i : Fin 2 × Fin 128, ((resp (S i.1) A e i.2 : ℤ) : ℝ) ^ 2) := by
    intro e
    have h1 : (∑ u : Fin 2 × Fin 128 → Fin 256, maskE fun c₀ => maskE fun c₁ =>
        if Legal (topCell S A e u) then Real.exp (h * (Ytop P k (topCell S A e u) c₀ c₁ : ℤ))
        else 0) ≤ ∑ u : Fin 2 × Fin 128 → Fin 256, Wf (bet h) ^ 2 *
          Real.exp (∑ i : Fin 2 × Fin 128, gam h * P.w i.2 *
            ((topDigit (resp (S i.1) A e i.2) (u i) : ℤ) : ℝ) ^ 2) :=
      sum_le_sum fun u _ => two_rows_le P k h (topCell S A e u)
    have h2 := offset_mgf (fun i : Fin 2 × Fin 128 => resp (S i.1) A e i.2)
      (fun i => gam h * P.w i.2) fun i => mul_nonneg hg (P.w_nonneg i.2)
    have h3 := offset_exponent_le P hg fun i : Fin 2 × Fin 128 => resp (S i.1) A e i.2
    have h4 := h2.trans (Real.exp_le_exp.mpr h3)
    rw [Real.exp_add] at h4
    calc _ ≤ (∑ u : Fin 2 × Fin 128 → Fin 256, Wf (bet h) ^ 2 *
          Real.exp (∑ i : Fin 2 × Fin 128, gam h * P.w i.2 *
            ((topDigit (resp (S i.1) A e i.2) (u i) : ℤ) : ℝ) ^ 2)) /
            256 ^ Fintype.card (Fin 2 × Fin 128) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = Wf (bet h) ^ 2 * ((∑ u : Fin 2 × Fin 128 → Fin 256,
          Real.exp (∑ i : Fin 2 × Fin 128, gam h * P.w i.2 *
            ((topDigit (resp (S i.1) A e i.2) (u i) : ℤ) : ℝ) ^ 2)) /
            256 ^ Fintype.card (Fin 2 × Fin 128)) := by rw [← mul_sum, mul_div_assoc]
      _ ≤ Wf (bet h) ^ 2 * (Real.exp (112 * gam h + 208 * gam h ^ 2) *
            Real.exp (gam2 h * ∑ i : Fin 2 × Fin 128, ((resp (S i.1) A e i.2 : ℤ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hC]; ring
  have htr : ∑ i : Fin 2 × Fin 128, ∑ c : Fin 30 × Fin 128,
      (if c.2 ∈ A c.1 then (aligned (S i.1 c.1) i.2 c.2 : ℝ) else 0) ^ 2 ≤ Ttr := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    exact (add_le_add (trace_le (S 0) (hS 0) A hA) (trace_le (S 1) (hS 1) A hA)).trans
      (by unfold Ttr; norm_num)
  have hquad := signs_step (fun (i : Fin 2 × Fin 128) (c : Fin 30 × Fin 128) =>
    if c.2 ∈ A c.1 then (aligned (S i.1 c.1) i.2 c.2 : ℝ) else 0) hg2 htr hh
  unfold topE Psi
  calc _ ≤ (∑ e : Fin 30 × Fin 128 → Bool, C * Real.exp (gam2 h *
          ∑ i : Fin 2 × Fin 128, ((resp (S i.1) A e i.2 : ℤ) : ℝ) ^ 2)) /
            2 ^ Fintype.card (Fin 30 × Fin 128) :=
        div_le_div_of_nonneg_right (sum_le_sum fun e _ => hu e) (by positivity)
    _ = C * ((∑ e : Fin 30 × Fin 128 → Bool, Real.exp (gam2 h *
          ∑ i : Fin 2 × Fin 128, (∑ c : Fin 30 × Fin 128, sg (e c) *
            (if c.2 ∈ A c.1 then (aligned (S i.1 c.1) i.2 c.2 : ℝ) else 0)) ^ 2)) /
              2 ^ Fintype.card (Fin 30 × Fin 128)) := by
        simp_rw [resp_cast]
        rw [← mul_sum, mul_div_assoc]
    _ ≤ C * (√(1 - 2 * gam2 h * Ttr))⁻¹ := mul_le_mul_of_nonneg_left hquad hC0

end Model

section Numerics

/-- `x` rounded up to a multiple of `2^-80`. -/
def rnd (x : ℚ) : ℚ := ⌈x * 2 ^ 80⌉ / 2 ^ 80

theorem le_rnd (x : ℚ) : x ≤ rnd x := by
  unfold rnd
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

/-- The Taylor polynomial of `exp` of degree 7 with the remainder bound of `Real.exp_bound'`. -/
def t8 (y : ℚ) : ℚ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
    y ^ 8 * 9 / 322560

/-- A rational upper bound of `exp x` for `0 ≤ x ≤ 16`. -/
def expU (x : ℚ) : ℚ := t8 (x / 16) ^ 16

theorem exp_le_expU {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 16) : Real.exp (x : ℝ) ≤ ((expU x : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) ≤ 16 := by exact_mod_cast h1
  have hb := Real.exp_bound' (x := (x : ℝ) / 16) (by positivity) (by linarith) (n := 8)
    (by norm_num)
  have he : Real.exp (x : ℝ) = Real.exp ((x : ℝ) / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  unfold expU t8
  push_cast
  refine pow_le_pow_left₀ (Real.exp_pos _).le (hb.trans (le_of_eq ?_)) 16
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- `Cyl.kappa` as a rational. -/
def Cyl.kappaQ (c : Cyl) : ℚ :=
  256 * (1 - (c.kk : ℚ) / c.a) * c.fx.length + max 0 ((c.kk : ℚ) / c.a - 31 / 126) * 14336

theorem Cyl.kappa_eq (c : Cyl) : c.kappa = ((c.kappaQ : ℚ) : ℝ) := by
  unfold Cyl.kappa Cyl.kappaQ
  push_cast
  rfl

theorem Cyl.kappaQ_nonneg {c : Cyl} (hc : c.kk ≤ c.a) (ha : 0 < c.a) : 0 ≤ c.kappaQ := by
  unfold Cyl.kappaQ
  have h1 : (c.kk : ℚ) / c.a ≤ 1 := by
    rw [div_le_one (by exact_mod_cast ha)]
    exact_mod_cast hc
  have h2 : (0 : ℚ) ≤ max 0 ((c.kk : ℚ) / c.a - 31 / 126) := le_max_left _ _
  have h3 : (0 : ℚ) ≤ 1 - (c.kk : ℚ) / c.a := by linarith
  positivity

/-- The binomial coefficient by a quotient of factorials, which the kernel evaluates quickly. -/
def chooseQ (a k : ℕ) : ℚ := ((a.descFactorial k / k.factorial : ℕ) : ℚ)

theorem chooseQ_eq (a k : ℕ) : ((chooseQ a k : ℚ) : ℝ) = ((a.choose k : ℕ) : ℝ) := by
  unfold chooseQ
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_cast

/-- A rational upper bound of `Wf b` for `0 ≤ b ≤ bq`. -/
def WQ (bq : ℚ) : ℚ :=
  (cyls.map fun c => chooseQ c.a c.kk * expU (rnd (bq * c.kappaQ))).sum / 2 ^ 98

theorem Wf_le_WQ {b : ℝ} {bq : ℚ} (hb0 : 0 ≤ b) (hb : b ≤ bq)
    (h16 : ∀ c ∈ cyls, rnd (bq * c.kappaQ) ≤ 16) : Wf b ≤ ((WQ bq : ℚ) : ℝ) := by
  unfold Wf WQ
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [List.map_map]
  refine List.sum_le_sum fun c hc => ?_
  obtain ⟨h1, h2, -⟩ := cyls_valid c hc
  have hk0 : (0 : ℚ) ≤ c.kappaQ := Cyl.kappaQ_nonneg h1 h2
  have hk0' : (0 : ℝ) ≤ (c.kappaQ : ℝ) := by exact_mod_cast hk0
  have hbq0 : (0 : ℚ) ≤ bq := by exact_mod_cast hb0.trans hb
  have hle : b * c.kappa ≤ ((rnd (bq * c.kappaQ) : ℚ) : ℝ) := by
    rw [Cyl.kappa_eq]
    have h3 : ((bq * c.kappaQ : ℚ) : ℝ) ≤ ((rnd (bq * c.kappaQ) : ℚ) : ℝ) := by
      exact_mod_cast le_rnd _
    push_cast at h3
    exact (mul_le_mul_of_nonneg_right hb hk0').trans h3
  have hexp := (Real.exp_le_exp.mpr hle).trans
    (exp_le_expU ((mul_nonneg hbq0 hk0).trans (le_rnd _)) (h16 c hc))
  simp only [Function.comp_apply, Rat.cast_mul, chooseQ_eq]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

theorem Wf_mono {b b' : ℝ} (h : b ≤ b') : Wf b ≤ Wf b' := by
  unfold Wf
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun c hc => ?_) (by positivity)
  obtain ⟨h1, h2, -⟩ := cyls_valid c hc
  have hk0 : (0 : ℝ) ≤ c.kappa := by
    rw [Cyl.kappa_eq]
    exact_mod_cast Cyl.kappaQ_nonneg h1 h2
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hk0)) (by positivity)

/-- The rational value that bounds `Ψ(h)`, from an upper bound `bq` of `β(h)` and an upper bound
`r` of `(1 - 2γ″T)^(-1/2)`. -/
def PsiQ (bq r : ℚ) : ℚ :=
  WQ bq ^ 2 * expU (rnd (112 * (bq * 31 / 126) + 208 * (bq * 31 / 126) ^ 2)) * r

/-- The decidable conditions under which `Ψ(h) ≤ Ψq`. -/
def Cert (h bq r Ψq : ℚ) : Prop :=
  128 * h ^ 2 ≤ 16 ∧ (expU (128 * h ^ 2) - 1) / 256 ≤ bq ∧
  (∀ c ∈ cyls, rnd (bq * c.kappaQ) ≤ 16) ∧
  rnd (112 * (bq * 31 / 126) + 208 * (bq * 31 / 126) ^ 2) ≤ 16 ∧
  0 < r ∧
  1 ≤ r ^ 2 * (1 - 2 * ((bq * 31 / 126 + 2 * (bq * 31 / 126) ^ 2) / 32768) * 26664960) ∧
  PsiQ bq r ≤ Ψq

instance (h bq r Ψq : ℚ) : Decidable (Cert h bq r Ψq) := by unfold Cert; infer_instance

theorem inv_sqrt_le {x r : ℝ} (hr : 0 < r) (h : 1 ≤ r ^ 2 * x) : (√x)⁻¹ ≤ r := by
  have hx : 0 < x := by
    by_contra hx
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (neg_nonneg.mpr (not_lt.mp hx))]
  rw [inv_le_comm₀ (Real.sqrt_pos.mpr hx) hr]
  refine Real.le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  exact h

/-- The real arithmetic of `Psi_le_of_cert`. -/
theorem psi_arith {g gq r e eu W wq Ψq : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ gq) (hr : 0 < r)
    (hsq : 1 ≤ r ^ 2 * (1 - 2 * ((gq + 2 * gq ^ 2) / 32768) * 26664960))
    (hrnd : 112 * gq + 208 * gq ^ 2 ≤ e) (hEU : Real.exp e ≤ eu) (hW0 : 0 ≤ W) (hW : W ≤ wq)
    (hΨ : wq ^ 2 * eu * r ≤ Ψq) :
    2 * ((g + 2 * g ^ 2) / 32768) * 26664960 < 1 ∧
      W ^ 2 * Real.exp (112 * g + 208 * g ^ 2) *
        (√(1 - 2 * ((g + 2 * g ^ 2) / 32768) * 26664960))⁻¹ ≤ Ψq := by
  have hgsq : g ^ 2 ≤ gq ^ 2 := pow_le_pow_left₀ hg0 hg 2
  have hpos : 0 < 1 - 2 * ((gq + 2 * gq ^ 2) / 32768) * 26664960 := by
    by_contra hneg
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (neg_nonneg.mpr (not_lt.mp hneg))]
  have hxle : 2 * ((g + 2 * g ^ 2) / 32768) * 26664960 ≤
      2 * ((gq + 2 * gq ^ 2) / 32768) * 26664960 := by linarith
  refine ⟨by linarith, ?_⟩
  have hsqrt : (√(1 - 2 * ((g + 2 * g ^ 2) / 32768) * 26664960))⁻¹ ≤ r :=
    (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by linarith))).trans
      (inv_sqrt_le hr hsq)
  have hE : Real.exp (112 * g + 208 * g ^ 2) ≤ eu :=
    (Real.exp_le_exp.mpr (by linarith)).trans hEU
  refine le_trans ?_ hΨ
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hW0 hW 2) hE (Real.exp_pos _).le (by positivity))
    hsqrt (by positivity) (mul_nonneg (sq_nonneg _) ((Real.exp_pos _).le.trans hEU))

/-- A certificate gives the side condition of `top_rows_mgf` and a rational bound on `Ψ`. -/
theorem Psi_le_of_cert {h bq r Ψq : ℚ} (hc : Cert h bq r Ψq) :
    2 * gam2 (h : ℝ) * Ttr < 1 ∧ Psi (h : ℝ) ≤ ((Ψq : ℚ) : ℝ) := by
  obtain ⟨h16, hbq, hcyl, he16, hr, hsq, hΨ⟩ := hc
  have hβ0 := bet_nonneg (h : ℝ)
  have hβ : bet (h : ℝ) ≤ (bq : ℝ) := by
    have h1 := exp_le_expU (x := 128 * h ^ 2) (by positivity) h16
    have h2 : (((expU (128 * h ^ 2) - 1) / 256 : ℚ) : ℝ) ≤ (bq : ℝ) := by exact_mod_cast hbq
    push_cast at h1 h2
    unfold bet
    linarith
  have hg0 := gam_nonneg (h : ℝ)
  have hg : gam (h : ℝ) ≤ (bq : ℝ) * 31 / 126 := by
    unfold gam
    linarith
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsq' : (1 : ℝ) ≤ (r : ℝ) ^ 2 *
      (1 - 2 * (((bq : ℝ) * 31 / 126 + 2 * ((bq : ℝ) * 31 / 126) ^ 2) / 32768) * 26664960) := by
    have : ((1 : ℚ) : ℝ) ≤ ((r ^ 2 *
        (1 - 2 * ((bq * 31 / 126 + 2 * (bq * 31 / 126) ^ 2) / 32768) * 26664960) : ℚ) : ℝ) := by
      exact_mod_cast hsq
    push_cast at this
    exact this
  have hrnd : ((112 * (bq * 31 / 126) + 208 * (bq * 31 / 126) ^ 2 : ℚ) : ℝ) ≤
      ((rnd (112 * (bq * 31 / 126) + 208 * (bq * 31 / 126) ^ 2) : ℚ) : ℝ) := by
    exact_mod_cast le_rnd _
  push_cast at hrnd
  have hbq0 : (0 : ℚ) ≤ bq := by exact_mod_cast hβ0.trans hβ
  have hE0 : (0 : ℚ) ≤ rnd (112 * (bq * 31 / 126) + 208 * (bq * 31 / 126) ^ 2) :=
    (by positivity : (0 : ℚ) ≤ _).trans (le_rnd _)
  have hEU := exp_le_expU hE0 he16
  have hW : Wf (bet (h : ℝ)) ≤ ((WQ bq : ℚ) : ℝ) :=
    (Wf_mono hβ).trans (Wf_le_WQ (hβ0.trans hβ) le_rfl hcyl)
  have hΨ' : ((PsiQ bq r : ℚ) : ℝ) ≤ ((Ψq : ℚ) : ℝ) := by exact_mod_cast hΨ
  have hW0 := Wf_nonneg (bet (h : ℝ))
  unfold PsiQ at hΨ'
  push_cast at hΨ'
  unfold Psi gam2 Ttr
  exact psi_arith hg0 hg hr' hsq' hrnd hEU hW0 hW hΨ'

theorem cert_43 : Cert (43 / 1000) (315248026803406900785 / 302231454903657293676544)
    (65533347414350694024093 / 50000000000000000000000)
    (3245273637605977 / 2251799813685248) := by decide +kernel

theorem cert_46 : Cert (46 / 1000) (734506899003962821407 / 604462909807314587353088)
    (697989938117595309853813 / 500000000000000000000000)
    (7034040918126361 / 4503599627370496) := by decide +kernel

theorem cert_47 : Cert (47 / 1000) (1543156410168232263095 / 1208925819614629174706176)
    (143067595926620151577391 / 100000000000000000000000)
    (7254530164122609 / 4503599627370496) := by decide +kernel

end Numerics

section Packing128

/-- The code's packing map `pack_tensor_base_lift_i8_digits` at degree 128 and width 4 (layout
fact L2 of `completeness-final.md`; `range/gen_inputs.py` `pack`), on digits indexed by `ℕ`.
Physical coordinate `x = i + 16 q` reads logical digits of the tails `i` and `16 + i`: a single
digit for `q = 0, 4`, a sum `a + b` for `q = 1, 2, 3` and a difference `b - a` for `q = 5, 6, 7`. -/
def packN (T : ℕ → ℤ) (x : ℕ) : ℤ :=
  let i := x % 16
  let q := x / 16
  if q = 0 then T (4 * i)
  else if q < 4 then T (4 * i + q) + T (64 + 4 * i + 4 - q)
  else if q = 4 then T (64 + 4 * i)
  else T (64 + 4 * i + q - 4) - T (4 * i + 8 - q)

/-- The energy weight of logical digit `j`: 1 on the first coordinate of a tail, 2 elsewhere. -/
def packWN (j : ℕ) : ℤ := if j % 4 = 0 then 1 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem packN_energy (T : ℕ → ℤ) :
    ∑ x ∈ range 128, packN T x ^ 2 = ∑ j ∈ range 128, packWN j * T j ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, packN, packWN]
  norm_num
  ring

set_option maxRecDepth 100000 in
theorem packWN_sum : ∑ j ∈ range 128, packWN j = 224 ∧ ∑ j ∈ range 128, packWN j ^ 2 = 416 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, packWN]
  norm_num

theorem packN_sq_le {T : ℕ → ℤ} (hT : ∀ n, -8 ≤ T n ∧ T n ≤ 7) (x : ℕ) : packN T x ^ 2 ≤ 256 := by
  have h1 : ∀ a b : ℤ, -8 ≤ a → a ≤ 7 → -8 ≤ b → b ≤ 7 → (a + b) ^ 2 ≤ 256 := by
    intro a b _ _ _ _; nlinarith
  have h2 : ∀ a b : ℤ, -8 ≤ a → a ≤ 7 → -8 ≤ b → b ≤ 7 → (a - b) ^ 2 ≤ 256 := by
    intro a b _ _ _ _; nlinarith
  have h3 : ∀ a : ℤ, -8 ≤ a → a ≤ 7 → a ^ 2 ≤ 256 := by
    intro a _ _; nlinarith
  unfold packN
  simp only
  split_ifs
  · exact h3 _ (hT _).1 (hT _).2
  · exact h1 _ _ (hT _).1 (hT _).2 (hT _).1 (hT _).2
  · exact h3 _ (hT _).1 (hT _).2
  · exact h2 _ _ (hT _).1 (hT _).2 (hT _).1 (hT _).2

/-- A digit vector on `Fin 128` as a function on `ℕ`, zero outside. -/
def ext (t : Fin 128 → ℤ) (n : ℕ) : ℤ := if h : n < 128 then t ⟨n, h⟩ else 0

theorem ext_val (t : Fin 128 → ℤ) (j : Fin 128) : ext t j.val = t j := by simp [ext]

/-- The code's packing map. -/
def pack128 : Packing where
  pack t x := packN (ext t) x.val
  w j := packWN j.val
  w_nonneg j := by unfold packWN; split_ifs <;> norm_num
  w_le j := by unfold packWN; split_ifs <;> norm_num
  sum_w := by
    have h := Fin.sum_univ_eq_sum_range (fun j => packWN j) 128
    rw [packWN_sum.1] at h
    exact_mod_cast h
  sum_w_sq := by
    have h := Fin.sum_univ_eq_sum_range (fun j => packWN j ^ 2) 128
    rw [packWN_sum.2] at h
    exact_mod_cast h
  energy t := by
    have h1 := Fin.sum_univ_eq_sum_range (fun x => packN (ext t) x ^ 2) 128
    have h2 := Fin.sum_univ_eq_sum_range (fun j => packWN j * ext t j ^ 2) 128
    rw [packN_energy, ← h2] at h1
    simp_rw [ext_val] at h1
    exact_mod_cast h1
  bound t ht x := by
    refine packN_sq_le (fun n => ?_) _
    unfold ext
    split_ifs
    · exact ht _
    · norm_num

end Packing128

section Final

theorem Psi_neg (h : ℝ) : Psi (-h) = Psi h := by
  unfold Psi gam2 gam bet
  rw [neg_sq]

theorem suppE_one : suppE (fun _ => 1) = 1 := by
  unfold suppE
  have h1 : ∀ c ∈ cyls, (∑ _A ∈ c.free.powersetCard c.kk, (1 : ℝ)) =
      ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ) := by
    intro c hc
    obtain ⟨-, -, h3, -⟩ := cyls_valid c hc
    rw [sum_const, card_powersetCard, Cyl.card_free h3, nsmul_eq_mul, mul_one,
      Nat.choose_eq_descFactorial_div_factorial]
  rw [List.map_congr_left h1]
  have h2 : (cyls.map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum = 2 ^ 98 := by
    decide +kernel
  have h3 : (cyls.map fun c => ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ)).sum =
      (((cyls.map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum : ℕ) : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [h3, h2, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (pow_ne_zero _ two_ne_zero)

/-- **The top-row moment bound in the form the hazard sum consumes.** For the code's packing,
every coefficient `k`, every `S_2` whose cells under the two top elements have energy at most
14336 (every legal `S_2` does), every family of L2 supports of weight at most 31, and either sign:
the expectation of `1{top cells legal} · exp (± h · Y_top)` is at most `Ψq`, for the three
pairs `(h, Ψq)` that the L3 hazard sum uses. `Ψq` is the value of `hr/params.txt`. -/
theorem top_rows_bound {h Ψq : ℚ}
    (hh : (h, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
      (h, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
      (h, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : Fin 128)
    (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (hS : ∀ m r, ∑ x, S m r x ^ 2 ≤ 14336)
    (A : Fin 30 → Finset (Fin 128)) (hA : ∀ r, #(A r) ≤ 31) :
    topE (fun e u c₀ c₁ =>
      if Legal (topCell S A e u) then
        Real.exp (σ * (h : ℝ) * (Ytop pack128 k (topCell S A e u) c₀ c₁ : ℤ))
      else 0) ≤ ((Ψq : ℚ) : ℝ) := by
  have hcert : ∃ bq r, Cert h bq r Ψq := by
    rcases hh with hh | hh | hh <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    · exact ⟨_, _, cert_43⟩
    · exact ⟨_, _, cert_46⟩
    · exact ⟨_, _, cert_47⟩
  obtain ⟨bq, r, hc⟩ := hcert
  obtain ⟨h1, h2⟩ := Psi_le_of_cert hc
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact (top_rows_mgf pack128 k S hS A hA (h : ℝ) h1).trans h2
  · rw [neg_one_mul]
    have h1' : 2 * gam2 (-(h : ℝ)) * Ttr < 1 := by
      unfold gam2 gam bet
      rw [neg_sq]
      exact h1
    exact (top_rows_mgf pack128 k S hS A hA (-(h : ℝ)) h1').trans ((Psi_neg _).le.trans h2)

end Final

section Conditioning

/-- The low part of `z` plus an offset, as a residue: with `y = z + u - 136` and
`y = d₀ + 16 d₁ + 256 t`, `d₀, d₁ ∈ [-8, 7]`, the residue is `(d₀ + 8) + 16 (d₁ + 8)`. -/
def lowPart (z : ℤ) (u : Fin 256) : Fin 256 := ((z + (u : ℕ) : ℤ) : ZMod 256)

/-- For every `z`, the low part is a bijection of the offset (hr.md Lemma 3.1; Lemma 6.1 D1). -/
theorem lowPart_bijective (z : ℤ) : Function.Bijective (lowPart z) := by
  have hinj : Function.Injective (lowPart z) := by
    intro u v h
    unfold lowPart at h
    push_cast at h
    have h2 : ((u : ℕ) : ZMod 256) = ((v : ℕ) : ZMod 256) := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    exact Fin.ext (by rw [Nat.mod_eq_of_lt u.2, Nat.mod_eq_of_lt v.2] at h2; exact h2)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The low digits of any family of response coefficients are exactly uniform, whatever the
coefficients are. -/
theorem sum_lowPart {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ)
    (G : (ι → Fin 256) → ℝ) :
    ∑ u : ι → Fin 256, G (fun i => lowPart (z i) (u i)) = ∑ v : ι → Fin 256, G v :=
  Equiv.sum_comp (Equiv.piCongrRight fun i => Equiv.ofBijective _ (lowPart_bijective (z i))) G

/-- **hr.md Lemma 3.1, the conditioning statement.** `ω` is every answer that the top rows read
(the L2 masks, the L2 offsets of the two top elements, the L3 masks of the top rows) together
with anything else that the low rows' coefficients `z ω` depend on, and `u` is the L2 offsets of
the elements whose low digits sit under the position. The full L2 range test `full` may read
both. Keeping from it only a condition `top` on `ω`, the low digits are exactly uniform given
`ω`, so the expectation factors: the term `F` of the top rows against the exact law of the low
digits, here the sum of `G ω` over all digit vectors. -/
theorem low_digits_unbiased {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (z : Ω → ι → ℤ) (full : Ω → (ι → Fin 256) → Prop) [∀ ω u, Decidable (full ω u)]
    (top : Ω → Prop) [DecidablePred top] (himp : ∀ ω u, full ω u → top ω)
    (F : Ω → ℝ) (hF : ∀ ω, 0 ≤ F ω) (G : Ω → (ι → Fin 256) → ℝ) (hG : ∀ ω v, 0 ≤ G ω v) :
    ∑ ω, ∑ u : ι → Fin 256,
        (if full ω u then F ω * G ω (fun i => lowPart (z ω i) (u i)) else 0) ≤
      ∑ ω, (if top ω then F ω else 0) * ∑ v : ι → Fin 256, G ω v := by
  refine sum_le_sum fun ω _ => ?_
  rw [← sum_lowPart (z ω) (G ω), mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases h1 : full ω u
  · simp [h1, himp ω u h1]
  · simp only [h1, ite_false]
    split_ifs
    · exact mul_nonneg (hF ω) (hG ω _)
    · simp

end Conditioning

section BinaryRow

/-- `Bin_k(h)` of hr.md Lemma 3.5 for cells bounded entrywise by `M`. -/
noncomputable def BinF (M : Fin 128 → ℝ) (k : Fin 128) (h : ℝ) : ℝ :=
  (cyls.map fun c => ((c.a.choose c.kk : ℕ) : ℝ) *
    ((∏ f ∈ c.fixed, Real.cosh (h * M (k - f))) *
      ((∑ i ∈ c.free, Real.cosh (h * M (k - i))) / c.a) ^ c.kk)).sum / 2 ^ 98

/-- **hr.md Lemma 3.5.** For a cell `s` with `|s x| ≤ M x`, one mask row has
`E exp (h (c s)_k) ≤ Bin_k(h)`. -/
theorem bounded_row_mgf (h : ℝ) (s : Fin 128 → ℤ) (k : Fin 128) (M : Fin 128 → ℝ)
    (hs : ∀ x, |(s x : ℝ)| ≤ M x) :
    maskE (fun c => Real.exp (h * (nega c s k : ℤ))) ≤ BinF M k h := by
  unfold maskE suppE BinF
  simp_rw [sign_mgf]
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun c hc => ?_) (by positivity)
  obtain ⟨-, -, h3, -, -, h4⟩ := cyls_valid c hc
  have hcosh : ∀ i, Real.cosh (h * (aligned s k i : ℤ)) ≤ Real.cosh (h * M (k - i)) := by
    intro i
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    have habs : |((aligned s k i : ℤ) : ℝ)| = |(s (k - i) : ℝ)| := by
      unfold aligned
      split_ifs
      · rfl
      · push_cast; exact abs_neg _
    rw [habs]
    exact (hs _).trans (le_abs_self _)
  have h1 : ∑ A ∈ c.free.powersetCard c.kk, ∏ i ∈ c.fixed ∪ A,
      Real.cosh (h * (aligned s k i : ℤ)) ≤
        ∑ A ∈ c.free.powersetCard c.kk, ∏ i ∈ c.fixed ∪ A, Real.cosh (h * M (k - i)) :=
    sum_le_sum fun A _ => Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
      fun i _ => hcosh i
  have h2 := cyl_sum_le (x := fun i => Real.cosh (h * M (k - i)))
    (fun i => (Real.cosh_pos _).le) (Cyl.disjoint fun f hf => (h4 f hf).1) c.kk
  rw [Cyl.card_free h3] at h2
  refine (h1.trans h2).trans (le_of_eq ?_)
  ring

/-- The entry bound of a packed binary cell: 2 on the `a + b` coordinates `[16, 64)`, 1
elsewhere. -/
def binM (x : Fin 128) : ℝ := if 16 ≤ x.val ∧ x.val < 64 then 2 else 1

theorem packN_binary {T : ℕ → ℤ} (hT : ∀ n, T n = 0 ∨ T n = -1) (x : Fin 128) :
    |((packN T x.val : ℤ) : ℝ)| ≤ binM x := by
  have hone : ∀ n, |T n| ≤ 1 := fun n => by rcases hT n with h | h <;> simp [h]
  have hsum : ∀ m n, |T m + T n| ≤ 2 := fun m n => by
    rcases hT m with h | h <;> rcases hT n with h' | h' <;> simp [h, h']
  have hdiff : ∀ m n, |T m - T n| ≤ 1 := fun m n => by
    rcases hT m with h | h <;> rcases hT n with h' | h' <;> simp [h, h']
  have hge : (1 : ℤ) ≤ if 16 ≤ x.val ∧ x.val < 64 then 2 else 1 := by split_ifs <;> norm_num
  have key : |packN T x.val| ≤ if 16 ≤ x.val ∧ x.val < 64 then 2 else 1 := by
    unfold packN
    simp only
    have hx := x.2
    by_cases ha : x.val / 16 = 0
    · rw [ite_eq_left ha]
      exact (hone _).trans hge
    rw [ite_eq_right ha]
    by_cases hc : x.val / 16 < 4
    · rw [ite_eq_left hc, ite_eq_left ⟨by omega, by omega⟩]
      exact hsum _ _
    rw [ite_eq_right hc]
    by_cases he : x.val / 16 = 4
    · rw [ite_eq_left he]
      exact (hone _).trans hge
    rw [ite_eq_right he]
    exact (hdiff _ _).trans hge
  unfold binM
  have := (Int.cast_le (R := ℝ)).mpr key
  push_cast at this
  split_ifs at this ⊢ <;> simpa using this

/-- **hr.md Lemma 3.5 for the code's packing.** For every binary cell, with logical digits in
`{-1, 0}`, the binary row has `E exp (h (c s)_k) ≤ Bin_k(h)`. -/
theorem binary_row_mgf (h : ℝ) (b : Fin 128 → ℤ) (hb : ∀ j, b j = 0 ∨ b j = -1) (k : Fin 128) :
    maskE (fun c => Real.exp (h * (nega c (pack128.pack b) k : ℤ))) ≤ BinF binM k h := by
  refine bounded_row_mgf h _ k binM fun x => packN_binary (fun n => ?_) x
  unfold ext
  split_ifs
  · exact hb _
  · exact Or.inl rfl

end BinaryRow

section BinaryNumerics

/-- The even Taylor polynomial of `cosh` of degree 10 with the remainder bound of
`Real.exp_bound` at order 12. -/
def c12 (x : ℚ) : ℚ :=
  1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 + x ^ 10 / 3628800 +
    x ^ 12 * 13 / 5748019200

theorem cosh_le_c12 {x : ℚ} (hx : |x| ≤ 1) : Real.cosh (x : ℝ) ≤ ((c12 x : ℚ) : ℝ) := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h1 := Real.exp_bound hx' (n := 12) (by norm_num)
  have h2 := Real.exp_bound (x := -(x : ℝ)) (by simpa using hx') (n := 12) (by norm_num)
  have e12 : |(x : ℝ)| ^ 12 = (x : ℝ) ^ 12 := by
    rw [pow_abs]
    exact abs_of_nonneg (by positivity)
  rw [abs_neg, e12] at h2
  rw [e12] at h1
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1' h2'
  rw [Real.cosh_eq]
  unfold c12
  push_cast at h1' h2' ⊢
  linarith

/-- Whether mask index `f` meets an `a + b` coordinate of the cell at coefficient `k`. -/
def kind1 (k f : ℕ) : Bool := decide (16 ≤ (k + 128 - f) % 128 ∧ (k + 128 - f) % 128 < 64)

/-- A rational upper bound of `Bin_k(h)` from upper bounds `ch1`, `ch2` of `cosh h`,
`cosh (2h)` (`mkparams.bin_factor`). -/
def BinQ (ch1 ch2 : ℚ) (k : ℕ) : ℚ :=
  (cyls.map fun c => chooseQ c.a c.kk *
    ((c.fx.map fun f => if kind1 k f then ch2 else ch1).prod *
      ((((List.range c.a).filter (kind1 k)).length * ch2 +
        ((List.range c.a).filter fun i => !kind1 k i).length * ch1) / c.a) ^ c.kk)).sum / 2 ^ 98

theorem list_sum_ite (l : List ℕ) (p : ℕ → Bool) (x y : ℝ) :
    (l.map fun n => if p n then x else y).sum =
      (l.filter p).length * x + (l.filter fun i => !p i).length * y := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases hp : p n <;> simp [hp] <;> ring

theorem prod_fixed_eq (c : Cyl) (hnd : c.fx.Nodup) (hlt : ∀ f ∈ c.fx, f < 128) (G : ℕ → ℝ) :
    ∏ f ∈ c.fixed, G f.val = (c.fx.map G).prod := by
  have h1 := Fin.prod_univ_eq_prod_range (fun n => if n ∈ c.fx then G n else 1) 128
  rw [prod_ite, prod_const_one, mul_one, prod_ite, prod_const_one, mul_one] at h1
  have h2 : (range 128).filter (fun n => n ∈ c.fx) = c.fx.toFinset := by
    ext n
    simp only [mem_filter, mem_range, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hlt n h, h⟩⟩
  rw [h2, List.prod_toFinset _ hnd] at h1
  exact h1

theorem sum_free_eq (c : Cyl) (ha : c.a ≤ 128) (G : ℕ → ℝ) :
    ∑ i ∈ c.free, G i.val = ((List.range c.a).map G).sum := by
  have h1 := Fin.sum_univ_eq_sum_range (fun n => if n < c.a then G n else 0) 128
  rw [sum_ite, sum_const_zero, add_zero, sum_ite, sum_const_zero, add_zero] at h1
  have h2 : (range 128).filter (fun n => n < c.a) = (List.range c.a).toFinset := by
    ext n
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h ha, h⟩⟩
  rw [h2, List.sum_toFinset _ List.nodup_range] at h1
  exact h1

/-- The bound of `cosh (h · M)` at mask index `n` for coefficient `k`. -/
def coshK (ch1 ch2 : ℚ) (k n : ℕ) : ℚ := if kind1 k n then ch2 else ch1

theorem BinQ_term_cast (ch1 ch2 : ℚ) (k : ℕ) (c : Cyl) :
    ((chooseQ c.a c.kk *
      ((c.fx.map fun f => if kind1 k f then ch2 else ch1).prod *
        ((((List.range c.a).filter (kind1 k)).length * ch2 +
          ((List.range c.a).filter fun i => !kind1 k i).length * ch1) / c.a) ^ c.kk) : ℚ) : ℝ) =
      ((c.a.choose c.kk : ℕ) : ℝ) * ((c.fx.map fun n => ((coshK ch1 ch2 k n : ℚ) : ℝ)).prod *
        (((List.range c.a).map fun n => ((coshK ch1 ch2 k n : ℚ) : ℝ)).sum / c.a) ^ c.kk) := by
  have hsum : ((List.range c.a).map fun n => ((coshK ch1 ch2 k n : ℚ) : ℝ)).sum =
      ((List.range c.a).filter (kind1 k)).length * (ch2 : ℝ) +
        ((List.range c.a).filter fun i => !kind1 k i).length * (ch1 : ℝ) := by
    rw [← list_sum_ite]
    refine congrArg List.sum (List.map_congr_left fun n _ => ?_)
    unfold coshK
    split_ifs <;> rfl
  rw [hsum, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_mul, chooseQ_eq, Rat.cast_list_prod, List.map_map]
  simp only [Rat.cast_natCast]
  rfl

theorem BinF_le_BinQ {h : ℝ} {ch1 ch2 : ℚ} (h1 : Real.cosh h ≤ ch1) (h2 : Real.cosh (2 * h) ≤ ch2)
    (k : Fin 128) : BinF binM k h ≤ ((BinQ ch1 ch2 k.val : ℚ) : ℝ) := by
  have hcosh : ∀ i : Fin 128,
      Real.cosh (h * binM (k - i)) ≤ ((coshK ch1 ch2 k.val i.val : ℚ) : ℝ) := by
    intro i
    have hv : (k - i).val = (k.val + 128 - i.val) % 128 := by
      rw [Fin.val_sub]
      congr 1
      omega
    simp only [coshK, binM, kind1, hv, decide_eq_true_eq]
    split_ifs
    · rw [mul_comm]; exact h2
    · rw [mul_one]; exact h1
  have hg0 : ∀ n, (0 : ℝ) ≤ ((coshK ch1 ch2 k.val n : ℚ) : ℝ) := by
    intro n
    unfold coshK
    split_ifs
    · exact (Real.cosh_pos _).le.trans h2
    · exact (Real.cosh_pos _).le.trans h1
  unfold BinF BinQ
  rw [Rat.cast_div, Rat.cast_list_sum, List.map_map, Rat.cast_pow, Rat.cast_ofNat]
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun c hc => ?_) (by positivity)
  obtain ⟨-, -, h3, -, hnd, h4⟩ := cyls_valid c hc
  rw [Function.comp_apply, BinQ_term_cast,
    ← prod_fixed_eq c hnd (fun f hf => (h4 f hf).2) fun n => ((coshK ch1 ch2 k.val n : ℚ) : ℝ),
    ← sum_free_eq c h3 fun n => ((coshK ch1 ch2 k.val n : ℚ) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul ?_ ?_ (by positivity) (prod_nonneg fun i _ => hg0 _)
  · exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => hcosh i
  · refine pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => (Real.cosh_pos _).le)
      (Nat.cast_nonneg _)) ?_ _
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hcosh i) (Nat.cast_nonneg _)

theorem BinF_neg (M : Fin 128 → ℝ) (k : Fin 128) (h : ℝ) : BinF M k (-h) = BinF M k h := by
  unfold BinF
  simp_rw [neg_mul, Real.cosh_neg]

end BinaryNumerics

section BinaryTables

/-- `Bin_k(h)` for `h = 43/1000`, the doubles of `hr/params.txt`. -/
def binTable43 : List ℚ :=
  [4788597313698765 / 4503599627370496, 4788597235361831 / 4503599627370496,
  4788593920220617 / 4503599627370496, 4788590305603821 / 4503599627370496,
  4788586693360477 / 4503599627370496, 2394291541744543 / 2251799813685248,
  4788579475988147 / 4503599627370496, 4788575870856161 / 4503599627370496,
  2394286134045815 / 2251799813685248, 4788509571847069 / 4503599627370496,
  299277919929179 / 281474976710656, 2394030746070115 / 2251799813685248,
  149614891178221 / 140737488355328, 2393645897697943 / 2251799813685248,
  598200567485281 / 562949953421312, 2391173022262943 / 2251799813685248,
  4782346044525943 / 4503599627370496, 298896627782875 / 281474976710656,
  2391173022263275 / 2251799813685248, 1195586511131775 / 1125899906842624,
  4782346044527651 / 4503599627370496, 1195586511132515 / 1125899906842624,
  4782346044534513 / 4503599627370496, 4782346044538969 / 4503599627370496,
  1195586511135857 / 1125899906842624, 4782346044547891 / 4503599627370496,
  1195586511138089 / 1125899906842624, 4782346044606013 / 4503599627370496,
  4782346044659625 / 4503599627370496, 4782346044978439 / 4503599627370496,
  4782346045297483 / 4503599627370496, 4782346045616755 / 4503599627370496,
  4782346045936257 / 4503599627370496, 4782346046255989 / 4503599627370496,
  2391173023287975 / 2251799813685248, 4782346046896141 / 4503599627370496,
  2391173026809063 / 2251799813685248, 4782346061529197 / 4503599627370496,
  37362078667545 / 35184372088832, 2391173038683909 / 2251799813685248,
  1195586531360819 / 1125899906842624, 4782346203943453 / 4503599627370496,
  4782346282498041 / 4503599627370496, 1195586590276769 / 1125899906842624,
  2391173219885297 / 2251799813685248, 597793314811079 / 562949953421312,
  2391173298630613 / 2251799813685248, 1195586669022103 / 1125899906842624,
  4782346754970227 / 4503599627370496, 2391173416953353 / 2251799813685248,
  1195587536721335 / 1125899906842624, 4782353765741701 / 4503599627370496,
  2391178693488217 / 2251799813685248, 2391180505295523 / 2251799813685248,
  2391182318293521 / 2251799813685248, 2391184132482965 / 2251799813685248,
  4782371895729217 / 4503599627370496, 4782434646817055 / 4503599627370496,
  4782497294964327 / 4503599627370496, 597860334203145 / 562949953421312,
  1195817076213125 / 1125899906842624, 2391827094403069 / 2251799813685248,
  4785337595197883 / 4503599627370496, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 2394299011821461 / 2251799813685248,
  2394299011821461 / 2251799813685248, 4788598023642921 / 4503599627370496,
  4788598023642921 / 4503599627370496, 2394299011821459 / 2251799813685248,
  4788598023642915 / 4503599627370496, 4788598023642907 / 4503599627370496,
  598574752955361 / 562949953421312, 2394299011821435 / 2251799813685248,
  1197149505910703 / 1125899906842624, 4788598023642755 / 4503599627370496,
  4788598023642201 / 4503599627370496, 299287376477603 / 281474976710656,
  4788598023641095 / 4503599627370496, 2394299011819333 / 2251799813685248,
  4788598023634183 / 4503599627370496, 598574752953713 / 562949953421312,
  4788598023625229 / 4503599627370496, 1197149505905189 / 1125899906842624,
  4788598023616287 / 4503599627370496, 299287376472643 / 281474976710656,
  4788598023508179 / 4503599627370496, 4788598023186961 / 4503599627370496,
  1197149505716493 / 1125899906842624, 2394299011272607 / 2251799813685248,
  4788598022224687 / 4503599627370496, 4788598021904389 / 4503599627370496,
  4788598021584321 / 4503599627370496, 2394299010632241 / 2251799813685248,
  1197149503626615 / 1125899906842624, 2394299003284253 / 2251799813685248,
  4788597998636055 / 4503599627370496, 4788597990709103 / 4503599627370496,
  4788597942351339 / 4503599627370496, 1197149465894789 / 1125899906842624,
  2394298892430753 / 2251799813685248, 299287356637397 / 281474976710656,
  4788597627589659 / 4503599627370496, 2394298774517695 / 2251799813685248,
  1197149367633877 / 1125899906842624, 4788597392089979 / 4503599627370496]

/-- `Bin_k(h)` for `h = 46/1000`, the doubles of `hr/params.txt`. -/
def binTable46 : List ℚ :=
  [2415595422224947 / 2251799813685248, 2415595377042149 / 2251799813685248,
  4831186927252879 / 4503599627370496, 4831182755325077 / 4503599627370496,
  4831178586531525 / 4503599627370496, 4831174420869957 / 4503599627370496,
  603896282292263 / 562949953421312, 4831166098933705 / 4503599627370496,
  2415580971327247 / 2251799813685248, 4831089574117059 / 4503599627370496,
  4831016998557133 / 4503599627370496, 4830572349617975 / 4503599627370496,
  603766004232743 / 562949953421312, 603710506381003 / 562949953421312,
  2413868047376067 / 2251799813685248, 2411987527547685 / 2251799813685248,
  4823975055095435 / 4503599627370496, 4823975055095501 / 4503599627370496,
  4823975055096135 / 4503599627370496, 2411987527548385 / 2251799813685248,
  2411987527548703 / 2251799813685248, 4823975055100185 / 4503599627370496,
  4823975055105321 / 4503599627370496, 2411987527555231 / 2251799813685248,
  4823975055115607 / 4503599627370496, 4823975055120757 / 4503599627370496,
  2411987527562955 / 2251799813685248, 4823975055187813 / 4503599627370496,
  602996881906207 / 562949953421312, 1205993763904351 / 1125899906842624,
  301498440999091 / 281474976710656, 4823975056353809 / 4503599627370496,
  2411987528361233 / 2251799813685248, 2411987528545713 / 2251799813685248,
  4823975057460689 / 4503599627370496, 301498441114391 / 281474976710656,
  2411987532792909 / 2251799813685248, 1205993768678597 / 1125899906842624,
  4823975083850209 / 4503599627370496, 4823975092993287 / 4503599627370496,
  4823975148460073 / 4503599627370496, 4823975239041085 / 4503599627370496,
  2411987664846971 / 2251799813685248, 4823975420418699 / 4503599627370496,
  4823975511215411 / 4503599627370496, 4823975602084133 / 4503599627370496,
  602996961628115 / 562949953421312, 2411987892018913 / 2251799813685248,
  4823975875122907 / 4503599627370496, 2411987983140109 / 2251799813685248,
  4823979790253695 / 4503599627370496, 2411991983889317 / 2251799813685248,
  602998518555657 / 562949953421312, 2411996166127919 / 2251799813685248,
  4823996519212655 / 4503599627370496, 2412000354658993 / 2251799813685248,
  150750153205441 / 140737488355328, 4824077343533865 / 4503599627370496,
  4824149648554087 / 4503599627370496, 1206148624523657 / 1125899906842624,
  4825039681236899 / 4503599627370496, 4825485198222403 / 4503599627370496,
  4827428070994571 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 4831191663817499 / 4503599627370496,
  4831191663817499 / 4503599627370496, 2415595831908749 / 2251799813685248,
  4831191663817497 / 4503599627370496, 2415595831908747 / 2251799813685248,
  4831191663817491 / 4503599627370496, 2415595831908741 / 2251799813685248,
  1207797915954365 / 1125899906842624, 2415595831908719 / 2251799813685248,
  1207797915954343 / 1125899906842624, 2415595831908653 / 2251799813685248,
  4831191663816667 / 4503599627370496, 1207797915954007 / 1125899906842624,
  4831191663815389 / 4503599627370496, 4831191663812583 / 4503599627370496,
  301949478987963 / 281474976710656, 4831191663802237 / 4503599627370496,
  2415595831898535 / 2251799813685248, 4831191663791907 / 4503599627370496,
  4831191663786749 / 4503599627370496, 4831191663724395 / 4503599627370496,
  603898957957737 / 562949953421312, 4831191663290971 / 4503599627370496,
  4831191662920351 / 4503599627370496, 4831191662550035 / 4503599627370496,
  603898957772503 / 562949953421312, 1207797915452579 / 1125899906842624,
  4831191661440911 / 4503599627370496, 2415595830535905 / 2251799813685248,
  2415595826634323 / 2251799813685248, 4831191644104565 / 4503599627370496,
  603898954368469 / 562949953421312, 4831191625798201 / 4503599627370496,
  4831191569958543 / 4503599627370496, 18871841714915 / 17592186044416,
  4831191388149967 / 4503599627370496, 2415595648676835 / 2251799813685248,
  4831191206629293 / 4503599627370496, 2415595557988391 / 2251799813685248,
  4831191025396081 / 4503599627370496, 4831190934887137 / 4503599627370496]

/-- `Bin_k(h)` for `h = 47/1000`, the doubles of `hr/params.txt`. -/
def binTable47 : List ℚ :=
  [2423057053989617 / 2251799813685248, 1211528503345009 / 1125899906842624,
  4846110006296445 / 4503599627370496, 4846105638081527 / 4503599627370496,
  1211525318323071 / 1125899906842624, 4846096911926127 / 4503599627370496,
  4846092553980471 / 4503599627370496, 2423044099726367 / 2251799813685248,
  2423041924170167 / 2251799813685248, 4846008072849345 / 4503599627370496,
  605741508883661 / 562949953421312, 4845466491786751 / 4503599627370496,
  4845001276675833 / 4503599627370496, 605567053182693 / 562949953421312,
  4842496616261235 / 4503599627370496, 2419279285045747 / 2251799813685248,
  4838558570091563 / 4503599627370496, 4838558570091631 / 4503599627370496,
  4838558570092295 / 4503599627370496, 151204955315405 / 140737488355328,
  4838558570093625 / 4503599627370496, 2419279285048267 / 2251799813685248,
  604819821262739 / 562949953421312, 2419279285053647 / 2251799813685248,
  604819821264085 / 562949953421312, 604819821264759 / 562949953421312,
  1209639642530867 / 1125899906842624, 4838558570188273 / 4503599627370496,
  1209639642563253 / 1125899906842624, 4838558570637983 / 4503599627370496,
  1209639642755821 / 1125899906842624, 4838558571408915 / 4503599627370496,
  2419279285897439 / 2251799813685248, 1209639643045293 / 1125899906842624,
  2419279286283899 / 2251799813685248, 1209639643238689 / 1125899906842624,
  2419279290537089 / 2251799813685248, 2419279295315711 / 2251799813685248,
  2419279300098295 / 2251799813685248, 2419279304884845 / 2251799813685248,
  4838558667838477 / 4503599627370496, 2419279381336531 / 2251799813685248,
  2419279428793085 / 2251799813685248, 604819869072233 / 562949953421312,
  2419279523824103 / 2251799813685248, 4838559142797259 / 4503599627370496,
  4838559238025085 / 4503599627370496, 4838559333331747 / 4503599627370496,
  1209639857179327 / 1125899906842624, 4838559524181831 / 4503599627370496,
  2419281764070463 / 2251799813685248, 4838567902472873 / 4503599627370496,
  4838572280238975 / 4503599627370496, 1209644165360457 / 1125899906842624,
  4838581046084031 / 4503599627370496, 4838585434168183 / 4503599627370496,
  2419294912848443 / 2251799813685248, 4838665680343793 / 4503599627370496,
  4838741386410727 / 4503599627370496, 302450449058345 / 281474976710656,
  1209918337026385 / 1125899906842624, 2420069938101181 / 2251799813685248,
  4842174128987549 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 4846114965883977 / 4503599627370496,
  4846114965883977 / 4503599627370496, 605764370735497 / 562949953421312,
  4846114965883975 / 4503599627370496, 1211528741470993 / 1125899906842624,
  75720546341937 / 70368744177664, 4846114965883959 / 4503599627370496,
  151441092683873 / 140737488355328, 2423057482941957 / 2251799813685248,
  1211528741470961 / 1125899906842624, 4846114965883775 / 4503599627370496,
  2423057482941553 / 2251799813685248, 4846114965882437 / 4503599627370496,
  605764370735221 / 562949953421312, 4846114965878829 / 4503599627370496,
  2423057482936705 / 2251799813685248, 4846114965867995 / 4503599627370496,
  605764370732823 / 562949953421312, 2423057482928589 / 2251799813685248,
  4846114965851777 / 4503599627370496, 4846114965786479 / 4503599627370496,
  2423057482860511 / 2251799813685248, 1211528741333145 / 1125899906842624,
  4846114964944471 / 4503599627370496, 4846114964556695 / 4503599627370496,
  4846114964169251 / 4503599627370496, 4846114963782139 / 4503599627370496,
  2423057481697679 / 2251799813685248, 4846114963008909 / 4503599627370496,
  4846114954837455 / 4503599627370496, 2423057472620697 / 2251799813685248,
  2423057467826639 / 2251799813685248, 4846114926073099 / 4503599627370496,
  2423057433798371 / 2251799813685248, 4846114772369423 / 4503599627370496,
  4846114677220837 / 4503599627370496, 4846114582150923 / 4503599627370496,
  2423057243579809 / 2251799813685248, 4846114392246859 / 4503599627370496,
  4846114297412583 / 4503599627370496, 4846114202656729 / 4503599627370496]

/-- The decidable check that the table bounds `BinQ` at every `k`. -/
def BinCert (h : ℚ) (tbl : List ℚ) : Bool :=
  decide (|h| ≤ 1 ∧ |2 * h| ≤ 1) &&
    (List.range 128).all fun k => decide (BinQ (rnd (c12 h)) (rnd (c12 (2 * h))) k ≤ tbl.getD k 0)

theorem binCert_43 : BinCert (43 / 1000) binTable43 = true := by decide +kernel

theorem binCert_46 : BinCert (46 / 1000) binTable46 = true := by decide +kernel

theorem binCert_47 : BinCert (47 / 1000) binTable47 = true := by decide +kernel

theorem BinF_le_of_cert {h : ℚ} {tbl : List ℚ} (hc : BinCert h tbl = true) (k : Fin 128) :
    BinF binM k (h : ℝ) ≤ ((tbl.getD k.val 0 : ℚ) : ℝ) := by
  unfold BinCert at hc
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨ha, hb⟩, hall⟩ := hc
  have hk := hall k.val (List.mem_range.mpr k.2)
  rw [decide_eq_true_eq] at hk
  have h1 : Real.cosh (h : ℝ) ≤ ((rnd (c12 h) : ℚ) : ℝ) :=
    (cosh_le_c12 ha).trans (by exact_mod_cast le_rnd _)
  have h2 : Real.cosh (2 * (h : ℝ)) ≤ ((rnd (c12 (2 * h)) : ℚ) : ℝ) := by
    have := (cosh_le_c12 hb).trans
      (show ((c12 (2 * h) : ℚ) : ℝ) ≤ ((rnd (c12 (2 * h)) : ℚ) : ℝ) by exact_mod_cast le_rnd _)
    push_cast at this
    exact this
  exact (BinF_le_BinQ h1 h2 k).trans (by exact_mod_cast hk)

/-- **The binary-row moment bound in the form the hazard sum consumes.** For the code's packing,
every binary cell, every coefficient `k` and either sign, `E exp (± h (c s)_k)` is at most the
value `Bin_k(h)` of `hr/params.txt`, for the three `h` that the L3 hazard sum uses. -/
theorem binary_row_bound {h : ℚ} {tbl : List ℚ}
    (hh : (h, tbl) = (43 / 1000, binTable43) ∨ (h, tbl) = (46 / 1000, binTable46) ∨
      (h, tbl) = (47 / 1000, binTable47))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (b : Fin 128 → ℤ) (hb : ∀ j, b j = 0 ∨ b j = -1)
    (k : Fin 128) :
    maskE (fun c => Real.exp (σ * (h : ℝ) * (nega c (pack128.pack b) k : ℤ))) ≤
      ((tbl.getD k.val 0 : ℚ) : ℝ) := by
  have hcert : BinCert h tbl = true := by
    rcases hh with hh | hh | hh <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    · exact binCert_43
    · exact binCert_46
    · exact binCert_47
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact (binary_row_mgf (h : ℝ) b hb k).trans (BinF_le_of_cert hcert k)
  · rw [neg_one_mul]
    exact (binary_row_mgf (-(h : ℝ)) b hb k).trans
      ((BinF_neg _ _ _).le.trans (BinF_le_of_cert hcert k))

end BinaryTables

end TopRows

end TopBlock

section ColexBlock

open Finset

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

end ColexBlock

section FieldBlock

open Finset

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

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_sq_sum : ∑ a : Fin 128, wLog a.val ^ 2 = 416 := by decide +kernel

theorem wPhys_sum : ∑ p : Fin 128, wPhys p.val = 224 := by decide +kernel

theorem wPhys_sq_sum : ∑ p : Fin 128, wPhys p.val ^ 2 = 416 := by decide +kernel

theorem wLog_pos (j : ℕ) : 1 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem wLog_le (j : ℕ) : wLog j ≤ 2 := by
  unfold wLog
  split_ifs <;> norm_num

/-- The model's `energy` is the weighted sum of squared logical digits. -/
theorem energy_eq (n : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy n c = ((∑ m ∈ range n, ∑ a : Fin 128, wLog a.val * c m a ^ 2 : ℤ) : ℝ) := by
  unfold energy
  simp only [pack_sq_sum]

/-! ### `TopRows.pack128` is the model's `pack` -/

theorem ext_add (l m : Fin 128 → ℤ) (n : ℕ) :
    TopRows.ext (l + m) n = TopRows.ext l n + TopRows.ext m n := by
  unfold TopRows.ext
  split_ifs <;> simp

theorem ext_smul (c : ℤ) (l : Fin 128 → ℤ) (n : ℕ) :
    TopRows.ext (c • l) n = c * TopRows.ext l n := by
  unfold TopRows.ext
  split_ifs <;> simp

/-- `l ↦ packN (ext l) x` as a linear form. -/
def packNLin (x : ℕ) : (Fin 128 → ℤ) →ₗ[ℤ] ℤ where
  toFun l := TopRows.packN (TopRows.ext l) x
  map_add' l m := by
    unfold TopRows.packN
    simp only [ext_add]
    split_ifs <;> ring
  map_smul' c l := by
    unfold TopRows.packN
    simp only [ext_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem packN_basis : ∀ a p : Fin 128,
    TopRows.packN (TopRows.ext fun j => if a = j then 1 else 0) p.val = pc a p := by
  decide +kernel

/-- `TopRows.pack128` packs with the model's `pack`. -/
theorem pack128_pack (l : Fin 128 → ℤ) (p : Fin 128) : TopRows.pack128.pack l p = pack l p := by
  have h := LinearMap.pi_apply_eq_sum_univ (packNLin p.val) l
  rw [pack_eq]
  refine Eq.trans h (sum_congr rfl fun a _ => ?_)
  rw [smul_eq_mul, mul_comm]
  exact congrArg (· * l a) (packN_basis a p)

/-- `TopRows.pack128` weighs logical digit `j` by the model's `wLog j`. -/
theorem pack128_w (j : Fin 128) : TopRows.pack128.w j = (wLog j.val : ℝ) := rfl

end C1

end AkitaOffset

end

end FieldBlock

section Pi3Block

open Finset Polynomial

set_option exponentiation.threshold 2048

namespace Pi3

section Kernels

variable {R : Type*} [Semiring R] (cnt : ℕ → ℕ) (tot : ℕ) (x : R)

def W : ℕ := 772

def L : ℕ := 1024

def NL : ℕ := 32

def W2 : ℕ := 640

def RS : ℕ := 678

def ksum {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => ksum f n + f n

/-- A hit single: `∑ d, cnt d * (x^(16 + d) + x^(16 - d))`, digit index `j` is the digit `j - 8`. -/
def kS : R := ksum (fun j => (cnt j : R) * (x ^ (8 + j) + x ^ (24 - j))) 16

/-- A pair hit at its first coordinate, value `±(a + b)`. -/
def kA : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) * (x ^ (j + i) + x ^ (32 - j - i))) 16) 16

/-- A pair hit at its second coordinate, value `±(b - a)`. -/
def kB : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) *
    (x ^ (16 + i - j) + x ^ (16 + j - i))) 16) 16

/-- A pair hit at both coordinates, value `±(a + b) ± (b - a)`, shifted by 32. -/
def kT : R :=
  ksum (fun j => ksum (fun i => ((cnt j * cnt i : ℕ) : R) *
    (x ^ (16 + 2 * i) + x ^ (48 - 2 * i) + x ^ (16 + 2 * j) + x ^ (48 - 2 * j))) 16) 16

def fac (u s1 s2 : ℕ) : R × R × R :=
  if u < 32 then
    (if s1 = 2 then 0 else ((2 * tot : ℕ) : R), if s1 = 0 then 0 else kS cnt x, 0)
  else
    (if s1 = 2 ∨ s2 = 2 then 0 else ((4 * tot ^ 2 : ℕ) : R),
      (if s1 = 0 ∨ s2 = 2 then 0 else 2 * kA cnt x) + (if s2 = 0 ∨ s1 = 2 then 0 else 2 * kB cnt x),
      if s1 = 0 ∨ s2 = 0 then 0 else kT cnt x)

end Kernels

/-- Uniform digits on `[-8, 7]` (`U16`). -/
def cntU : ℕ → ℕ := fun _ => 1

/-- The first eight colex cylinders of the first `2^98` supports: cylinder `c` fixes the indices
`cylFixed c` and takes `31 - c` of the indices below `cylA c`. -/
def cylA : ℕ → ℕ
  | 0 => 126 | 1 => 122 | 2 => 121 | 3 => 114 | 4 => 104 | 5 => 100 | 6 => 92 | _ => 91

def cylFixed (c : ℕ) : List ℕ := [126, 122, 121, 114, 104, 100, 92].take c

/-- Status of coordinate `x` for coefficient `k` under cylinder `c`: the support index that hits
`x` is `k - x mod 128`. -/
def status (c k x : ℕ) : ℕ :=
  if (k + 128 - x) % 128 ∈ cylFixed c then 2 else if (k + 128 - x) % 128 < cylA c then 1 else 0

def unitX1 (u : ℕ) : ℕ := if u < 16 then u else if u < 32 then u + 48 else u - 16

def unitX2 (u : ℕ) : ℕ := if u < 48 then u + 80 else if u < 64 then u + 48 else u + 16

/-- The unit factor as a polynomial in the hit marker (outer variable) over value polynomials. -/
noncomputable def ufacY (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) : ℕ[X][X] :=
  C (fac cnt tot (X : ℕ[X]) u s1 s2).1 + C (fac cnt tot (X : ℕ[X]) u s1 s2).2.1 * X +
    C (fac cnt tot (X : ℕ[X]) u s1 s2).2.2 * X ^ 2

noncomputable def cylY (cnt : ℕ → ℕ) (tot c k n : ℕ) : ℕ[X][X] :=
  ∏ u ∈ range n, ufacY cnt tot u (status c k (unitX1 u)) (status c k (unitX2 u))

/-- Weighted count of the supports of cylinder `c` (31 hits), digits and signs with row value
`v`, at exponent `v + 496`. The total weight of one support is `(2 * tot) ^ 128`. -/
noncomputable def cylGF (cnt : ℕ → ℕ) (tot c k : ℕ) : ℕ[X] := (cylY cnt tot c k 80).coeff 31

/-- The row law on cylinders `0..7`: `P(row = v) = (rowGF).coeff (v + 496) / (2^98 (2 tot)^128)`. -/
noncomputable def rowGF (cnt : ℕ → ℕ) (tot k : ℕ) : ℕ[X] := ∑ c ∈ range 8, cylGF cnt tot c k

/-- The rounded-up digit of the row law: `⌈rowGF_i / 2^678⌉`, so the scale is `2^60`. -/
noncomputable def rowDig (k i : ℕ) : ℕ := ((rowGF cntU 16 k).coeff i + (2 ^ RS - 1)) / 2 ^ RS

/-- Upper and lower tail weights of a polynomial with natural coefficients. -/
noncomputable def upN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => s ≤ id i), q.coeff i

noncomputable def loN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => id i < s + 1), q.coeff i

/-- The rounded-up row law as a polynomial: coefficient `i` is `⌈rowGF_i / 2^678⌉`. -/
noncomputable def rowP (k : ℕ) : ℕ[X] := ∑ i ∈ range L, monomial i (rowDig k i)

/-- The uniform offset on `[-16, 15]`, shifted by 16. -/
noncomputable def uP : ℕ[X] := ksum (fun j => X ^ j) 32

/-- The rounded-up law of `rows` rows plus the offset: value `v` at exponent
`v + 496 rows + 16`, scale `2^(60 rows) * 32`. -/
noncomputable def xP (k rows : ℕ) : ℕ[X] := rowP k ^ rows * uP

def consts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (46, 3092935619531050956152320, 781234966178435755795584, 955521802865818175502336, 219259855607003257387008, 930074275993469978968832, 206699169673316266897152),
  (46, 3092932177863375676792832, 781234096858326319065856, 955520709491381121746304, 219259604714641900000160, 930073168363482379858688, 206698923514267659222496),
  (46, 3092784739607653651303936, 781196855888939945342208, 955473746227798655878272, 219248828237997475908160, 930025544711863528448768, 206688339661450298466912),
  (46, 3092624529910646936014336, 781156389021012417751168, 955422749520152149681152, 219237126222698898001888, 929973844390821626792576, 206676849811975573277568),
  (46, 3092464922099140862262272, 781116074181467710858112, 955371973812313896872960, 219225474919363490566592, 929922379586162994306816, 206665412303526266430688),
  (46, 3092305914522554838630912, 781075910953390401502336, 955321418395288542126464, 219213874165300186749184, 929871149489739371415680, 206654026956499257236832),
  (46, 3092147505532876666595840, 781035898920514009856896, 955271082561434719845760, 219202323798129540003744, 929820153295145048967808, 206642693591679650155040),
  (46, 3091989693484706563981824, 780996037667231736857088, 955220965604484918408960, 219190823655787180201312, 929769390197733511250432, 206631412030243358486560),
  (46, 3091832476735244280048640, 780956326778594450932608, 955171066819535816482560, 219179373576521397708480, 929718859394608711828736, 206620182093754923334688),
  (46, 3089064458356439055313920, 780257161645349522391680, 954290364875815228117760, 218977282341728147316448, 928826176961585146282240, 206421792865657191755712),
  (46, 3086264855431430995845120, 779550018670042397463424, 953397963135417456407936, 218772506400293816034496, 927921019273022393159424, 206220631143977179941024),
  (46, 3069227632118179595529728, 775246639545415044893952, 947990047611064502418688, 217531573149531622547936, 922422311776013584290560, 204998601567152015577440),
  (46, 3052322407157140619858432, 770976601473081088355456, 942633390783168610760832, 216302402031616778321152, 916972284186349575276288, 203787390584806816135680),
  (46, 3035576949390925707385344, 766746918498427852275072, 937321664822279234304640, 215083541024242968615392, 911572064503483506781952, 202587248882887855418240),
  (47, 2962386794992090949231616, 748260045562792173072256, 887946809578524782352128, 197336785879711302845088, 887946809578524782352128, 197336785879711302845088),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202141642603773283328, 713861588517106468390912, 844135774000770726564608, 187600246648178358293056, 844135774000770726564608, 187600246648178358293056),
  (47, 2826202144314228987463168, 713861589191923783559168, 844135774856885495081984, 187600246838440826224768, 844135774856885495081984, 187600246838440826224768),
  (47, 2826202146954984631634432, 713861589858943712383104, 844135775700997697608704, 187600247026035781377408, 844135775700997697608704, 187600247026035781377408),
  (47, 2826202159732231391036928, 713861593086309367848704, 844135779793775795130368, 187600247935612642504736, 844135779793775795130368, 187600247935612642504736),
  (47, 2826202172561679232737792, 713861596326859645962752, 844135783906869778425472, 187600248849704189654336, 844135783906869778425472, 187600248849704189654336),
  (47, 2826202185443516061735424, 713861599580641925628416, 844135788040363802089728, 187600249768329481761760, 844135788040363802089728, 187600249768329481761760),
  (47, 2826202198377887907057152, 713861602847694861588224, 844135792194331149072512, 187600250691504826296512, 844135792194331149072512, 187600250691504826296512),
  (47, 2826202211364917175387648, 713861606128047713334784, 844135796368837183469696, 187600251619244584569184, 844135796368837183469696, 187600251619244584569184),
  (47, 2826202224404807340996608, 713861609421753496921216, 844135800563972368116224, 187600252551568922812640, 844135800563972368116224, 187600252551568922812640),
  (47, 2826202237497672757497344, 713861612728838519047296, 844135804779799919622272, 187600253488491933901760, 844135804779799919622272, 187600253488491933901760),
  (47, 2826202511033143057087488, 713861681820310952283904, 844135892417058144728320, 187600272964945715008224, 844135892417058144728320, 187600272964945715008224),
  (47, 2826202834152278885418496, 713861763435966403970688, 844135996093755365541632, 187600296005995165198080, 844135996093755365541632, 187600296005995165198080),
  (47, 2826203158543278686476800, 713861845372877662707712, 844136100266105438341632, 187600319157197880896416, 844136100266105438341632, 187600319157197880896416),
  (47, 2826203484209760973660160, 713861927631958617876480, 844136204935869704052608, 187600342418945711133824, 844136204935869704052608, 187600342418945711133824),
  (47, 2826205432680230871805952, 713862419790041372411520, 844136828855367485168384, 187600481078454630568768, 844136828855367485168384, 187600481078454630568768),
  (47, 2826208639756714212281344, 713863229855492157230464, 844137857827868695031680, 187600709756708551964576, 844137857827868695031680, 187600709756708551964576),
  (47, 2826211859437421389632512, 713864043104605384551424, 844138891711762973056896, 187600939526467846641280, 844138891711762973056896, 187600939526467846641280),
  (47, 2826215089141917485403136, 713864858885595523295744, 844139929681589701076352, 187601170204282508829696, 844139929681589701076352, 187601170204282508829696),
  (47, 2826218331471788541540864, 713865677855589840993024, 844140972578016111906816, 187601401976981545932736, 844140972578016111906816, 187601401976981545932736),
  (47, 2826221576448598926911488, 713866497494166249140224, 844142017185490405767808, 187601634129943122990720, 844142017185490405767808, 187601634129943122990720),
  (47, 2826224834578579885226496, 713867320455061406069504, 844143066933153041328256, 187601867425257065233248, 844143066933153041328256, 187601867425257065233248),
  (47, 2826228104977293727559680, 713868146514877609322368, 844144121478383950091264, 187602101786780005891712, 844144121478383950091264, 187602101786780005891712),
  (47, 2826231388261121462062592, 713868975829304082194560, 844145181065962544283264, 187602337268911045983264, 844145181065962544283264, 187602337268911045983264),
  (47, 2826234684344992053502464, 713869808376854156554752, 844146245666120914057728, 187602573865035090702624, 844146245666120914057728, 187602573865035090702624),
  (47, 2826369964839032605544960, 713903978455117975403392, 844189664296406343412480, 187612223196341095265472, 844189664296406343412480, 187612223196341095265472),
  (47, 2826518505197763663063040, 713941497801268817700992, 844237400160626003799424, 187622831987222480474016, 844237400160626003799424, 187622831987222480474016),
  (47, 2826667345444586093423104, 713979092895215805303424, 844285270190324890714496, 187633470594961689224128, 844285270190324890714496, 187633470594961689224128),
  (47, 2826816697211964135544320, 714016817192547753514496, 844333342891345350666624, 187644154244258891155168, 844333342891345350666624, 187644154244258891155168),
  (47, 2826966608386136400035328, 714054682788696524428032, 844381633940499394597248, 187654886419118945705504, 844381633940499394597248, 187654886419118945705504),
  (47, 2827117080485037044971008, 714092690067073811554304, 844430144079360004277632, 187665667284348696455744, 844430144079360004277632, 187665667284348696455744),
  (47, 2827266471227934532832256, 714130424209110208845440, 844478341393886935753088, 187676378627679483225504, 844478341393886935753088, 187676378627679483225504),
  (47, 2829828690943998343036928, 714777607299692558648192, 845301005011283632764288, 187859206914651210547680, 845301005011283632764288, 187859206914651210547680),
  (47, 2832362088057579686819328, 715417510178965824907392, 846112366193273708526208, 188039523354909044967296, 846112366193273708526208, 188039523354909044967296),
  (47, 2848203108549117585459200, 719418744161914452650496, 851202258038860837479808, 189170697977587562482272, 851202258038860837479808, 189170697977587562482272),
  (47, 2864194288007228441695232, 723457906330121069785984, 856358639753097802315904, 190316649270254914241792, 856358639753097802315904, 190316649270254914241792),
  (47, 2880348981596231549275136, 727538370022910046770944, 861561175957335726583040, 191472857910110929283104, 861561175957335726583040, 191472857910110929283104),
  (47, 2950756709941806704322560, 745322438635724193524992, 884188004214160731507072, 196501431147480447997472, 884188004214160731507072, 196501431147480447997472),
  (46, 3092940361542930751943168, 781236163948432948247424, 955523311539972563595008, 219260201796568086388064, 930075805190262681330304, 206699509521127833027328),
  (46, 3092937060973786639195136, 781235330267962970523264, 955522262229557208893568, 219259961015405965665664, 930074741904255633083776, 206699273217060131686304),
  (46, 3092933772785528924681728, 781234499714741522938624, 955521217464755562804352, 219259721277308081389312, 930073683459739651415808, 206699037988962422338816),
  (46, 3092793154984339419638272, 781198981502702974566144, 955476432648413904604160, 219249444680442307538816, 930028271201697789705472, 206688945594975670502720),
  (46, 3092640307498051457057792, 781160374232630404119552, 955427783437337017658368, 219238281336011895278240, 929978952323864284629120, 206677984996063737145632),
  (46, 3092488007924985027757056, 781121905358249410423936, 955379335376506042537216, 219227164148742625335904, 929929847792805940049024, 206667072033455291668224),
  (46, 3092336254830727061092864, 781083574517248286457216, 955331087849894306228992, 219216092977277426178848, 929880956906435727904128, 206656206551118955905344),
  (46, 3092185046783027541389312, 781045381347857162681984, 955283040242611826744448, 219205067680519608914752, 929832278964125031356672, 206645388393347152269440),
  (46, 3092034382351743673309696, 781007325488842638331264, 955235191940887730577664, 219194088117629948053568, 929783813266684317420928, 206634617404752781858624),
  (46, 3091884260108960141055488, 780969406579530598444032, 955187542332106625745024, 219183154148033761499424, 929735559116399644220032, 206623893430276203785184),
  (46, 3089244461997711696476160, 780302628203953409478784, 954347759316216851750656, 218990452419770784289696, 928884399122801688785408, 206434732125123586080192),
  (46, 3086575918514165100306944, 779628589124397568076928, 953497330438494635560960, 218795307827178503246464, 928021888755279304402304, 206243048319428670112576),
  (46, 3070321055478084782486528, 775522823943241557265280, 948337543368326085798016, 217611311643549065407296, 922776361181360604949376, 205077285302416731277632),
  (46, 3054186374330257920033792, 771447415130583478937856, 943225377670564455723776, 216438242950225319900192, 917575145788301339963520, 203921370198874128097248),
  (46, 3038189248478061491050496, 767406750981231415486976, 938154128700775062865920, 215274563258638759595104, 912417893169792187240320, 202775225356944508870624),
  (47, 2968311634126019350311424, 749756582209460070861568, 889862987715658157756672, 197762636201685959573728, 889862987715658157756672, 197762636201685959573728),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057474171776, 188446731042870977459264, 847944658970057474171776, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057742607488, 188446731042870977459264, 847944658970057742607488, 188446731042870977459264),
  (47, 2838023921694755026835968, 716847615087106285300352, 847944658970057205736064, 188446731042870977459264, 847944658970057205736064, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106285300352, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023921694755563707392, 716847615087106151082496, 847944658970057339953920, 188446731042870977459264, 847944658970057339953920, 188446731042870977459264),
  (47, 2838023924254899963565056, 716847615733765231151232, 847944659790812951179520, 188446731225275023476640, 847944659790812951179520, 188446731225275023476640),
  (47, 2838023926786829085734400, 716847616373298282591360, 847944660600593970973568, 188446731405240700149600, 847944660600593970973568, 188446731405240700149600),
  (47, 2838023939037000177139200, 716847619467530293897728, 847944664526707448460800, 188446732277777828655712, 847944664526707448460800, 188446732277777828655712),
  (47, 2838023951334863704623616, 716847622573809297305088, 847944668471387147750656, 188446733154441082490976, 847944668471387147750656, 188446733154441082490976),
  (47, 2838023963680573213414912, 716847625692173544902400, 847944672434702191038976, 188446734035245963817760, 847944672434702191038976, 188446734035245963817760),
  (47, 2838023976074239299026432, 716847628822651222439424, 847944676416713110578816, 188446734920205693094880, 847944676416713110578816, 188446734920205693094880),
  (47, 2838023988515980610042880, 716847631965271992062336, 847944680417479096444672, 188446735809333658553472, 847944680417479096444672, 188446735809333658553472),
  (47, 2838024001005988272691200, 716847635120083769545728, 847944684437082289964416, 188446736702647878940704, 847944684437082289964416, 188446736702647878940704),
  (47, 2838024013544340670199296, 716847638287106687568000, 847944688475572620180480, 188446737600159595002016, 847944688475572620180480, 188446737600159595002016),
  (47, 2838024275580472281605632, 716847704473996805808384, 847944772459772992620672, 188446756264759831291008, 847944772459772992620672, 188446756264759831291008),
  (47, 2838024585074627413381120, 716847782648161071717120, 847944871798735133462400, 188446778341793490187616, 847944871798735133462400, 188446778341793490187616),
  (47, 2838024895729709017442816, 716847861115559006482560, 847944971590179892433408, 188446800519386488691360, 847944971590179892433408, 188446800519386488691360),
  (47, 2838025207548856181006848, 716847939876985985119360, 847945071835640037449216, 188446822797879639493088, 847945071835640037449216, 188446822797879639493088),
  (47, 2838027074035669828181504, 716848411327070734406784, 847945669719777423661696, 188446955671304501215840, 847945669719777423661696, 188446955671304501215840),
  (47, 2838030145827588946925568, 716849187221416128433536, 847946655620113334306944, 188447174777225691267712, 847946655620113334306944, 188447174777225691267712),
  (47, 2838033229124239627307520, 716849966021704806516352, 847947646004075242077952, 188447394879585076106400, 847947646004075242077952, 188447394879585076106400),
  (47, 2838036321204733870152704, 716850747040678800414336, 847948639999751205241856, 188447615784609954657760, 847948639999751205241856, 188447615784609954657760),
  (47, 2838039424798967303387648, 716851530967869191977600, 847949638488582230653952, 188447837688190482446656, 847949638488582230653952, 188447837688190482446656),
  (47, 2838042529410535577845760, 716852315152027990359936, 847950638085859607131264, 188448059838112080771008, 847950638085859607131264, 188448059838112080771008),
  (47, 2838045646063244054774272, 716853102377619374548224, 847951642388897693167872, 188448283033838778378784, 847951642388897693167872, 188448283033838778378784),
  (47, 2838048773865573711164416, 716853892419459873509888, 847952651051720436995456, 188448507198481796083616, 847952651051720436995456, 188448507198481796083616),
  (47, 2838051913430757341137408, 716854685432441724911744, 847953664317486838664960, 188448732386080161949472, 847953664317486838664960, 188448732386080161949472),
  (47, 2838055064668843748216320, 716855481393846274922240, 847954682154043937028736, 188448958589488553530944, 847954682154043937028736, 188448958589488553530944),
  (47, 2838184502877456253618176, 716888175787448028692480, 847996230298807024639744, 188458192225173136190752, 847996230298807024639744, 188458192225173136190752),
  (47, 2838326605544869360984576, 716924069057216721834752, 848041900796839162830336, 188468342010265852908352, 848041900796839162830336, 188468342010265852908352),
  (47, 2838468945733855541640192, 716960022321819035470976, 848087681992401758316544, 188478516396713815504896, 848087681992401758316544, 188478516396713815504896),
  (47, 2838611745952739274311168, 716996091783939833731456, 848133645912123984274432, 188488731391673773190208, 848133645912123984274432, 188488731391673773190208),
  (47, 2838755056230148882049536, 717032290080152812234368, 848179808892866236593024, 188498990625839662592000, 848179808892866236593024, 188498990625839662592000),
  (47, 2838898877886230795357184, 717068617543911496783232, 848226171579468809174400, 188509294242520519077504, 848226171579468809174400, 188509294242520519077504),
  (47, 2839041484342561129104896, 717104638064152530238080, 848272174526501930274176, 188519517910887439823552, 848272174526501930274176, 188519517910887439823552),
  (47, 2841491490668447465121280, 717723477524325780817408, 849058808462696484214144, 188694338982327767403904, 849058808462696484214144, 188694338982327767403904),
  (47, 2843915210050848530685440, 718335677247391221345920, 849835134136894080905344, 188866869151578254802080, 849835134136894080905344, 188866869151578254802080),
  (47, 2859074413735824997625344, 722164693248675042522112, 854719000214260743325824, 189952256726575034630048, 854719000214260743325824, 189952256726575034630048),
  (47, 2874401788059447859291136, 726036186947317318387968, 859649675483894917254656, 191048047149413579985312, 859649675483894917254656, 191048047149413579985312),
  (47, 2889843425864329293683200, 729936542102482669782656, 864622413512016393788928, 192153185575393350331616, 864622413512016393788928, 192153185575393350331616),
  (47, 2957179694699355705941504, 746944800332536634469248, 886263940569526089477120, 196962786043561705191744, 886263940569526089477120, 196962786043561705191744),
  (46, 3092939074787282890306048, 781235838930835207403136, 955522901229295474601984, 219260107644179676289216, 930075388937251616235904, 206699417013299034879616)]

def cst (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := consts.getD k (0, 0, 0, 0, 0, 0, 0)

def psiN : ℕ → ℕ
  | 43 => 6490547275211954 | 46 => 7034040918126361 | _ => 7254530164122609

def binN (hn k : ℕ) : ℕ :=
  if hn = 46 then [4831190844449894, 4831190754084298, 4831186927252879, 4831182755325077, 4831178586531525, 4831174420869957, 4831170258338104, 4831166098933705, 4831161942654494, 4831089574117059, 4831016998557133, 4830572349617975, 4830128033861944, 4829684051048024, 4827736094752134, 4823975055095370, 4823975055095435, 4823975055095501, 4823975055096135, 4823975055096770, 4823975055097406, 4823975055100185, 4823975055105321, 4823975055110462, 4823975055115607, 4823975055120757, 4823975055125910, 4823975055187813, 4823975055249656, 4823975055617404, 4823975055985456, 4823975056353809, 4823975056722466, 4823975057091426, 4823975057460689, 4823975057830256, 4823975065585818, 4823975074714388, 4823975083850209, 4823975092993287, 4823975148460073, 4823975239041085, 4823975329693942, 4823975420418699, 4823975511215411, 4823975602084133, 4823975693024920, 4823975784037826, 4823975875122907, 4823975966280218, 4823979790253695, 4823983967778634, 4823988148445256, 4823992332255838, 4823996519212655, 4824000709317986, 4824004902574112, 4824077343533865, 4824149648554087, 4824594498094628, 4825039681236899, 4825485198222403, 4827428070994571, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817499, 4831191663817498, 4831191663817497, 4831191663817494, 4831191663817491, 4831191663817482, 4831191663817460, 4831191663817438, 4831191663817372, 4831191663817306, 4831191663816667, 4831191663816028, 4831191663815389, 4831191663812583, 4831191663807408, 4831191663802237, 4831191663797070, 4831191663791907, 4831191663786749, 4831191663724395, 4831191663661896, 4831191663290971, 4831191662920351, 4831191662550035, 4831191662180024, 4831191661810316, 4831191661440911, 4831191661071810, 4831191653268646, 4831191644104565, 4831191634947752, 4831191625798201, 4831191569958543, 4831191479018240, 4831191388149967, 4831191297353670, 4831191206629293, 4831191115976782, 4831191025396081, 4831190934887137].getD k 0
  else [4846114107979234, 4846114013380036, 4846110006296445, 4846105638081527, 4846101273292284, 4846096911926127, 4846092553980471, 4846088199452734, 4846083848340334, 4846008072849345, 4845932071069288, 4845466491786751, 4845001276675833, 4844536425461544, 4842496616261235, 4838558570091494, 4838558570091563, 4838558570091631, 4838558570092295, 4838558570092960, 4838558570093625, 4838558570096534, 4838558570101912, 4838558570107294, 4838558570112680, 4838558570118072, 4838558570123468, 4838558570188273, 4838558570253012, 4838558570637983, 4838558571023284, 4838558571408915, 4838558571794878, 4838558572181172, 4838558572567798, 4838558572954756, 4838558581074178, 4838558590631422, 4838558600196590, 4838558609769690, 4838558667838477, 4838558762673062, 4838558857586170, 4838558952577864, 4838559047648206, 4838559142797259, 4838559238025085, 4838559333331747, 4838559428717308, 4838559524181831, 4838563528140926, 4838567902472873, 4838572280238975, 4838576661441828, 4838581046084031, 4838585434168183, 4838589825696886, 4838665680343793, 4838741386410727, 4839207184933520, 4839673348105540, 4840139876202362, 4842174128987549, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883977, 4846114965883976, 4846114965883975, 4846114965883972, 4846114965883968, 4846114965883959, 4846114965883936, 4846114965883914, 4846114965883844, 4846114965883775, 4846114965883106, 4846114965882437, 4846114965881768, 4846114965878829, 4846114965873410, 4846114965867995, 4846114965862584, 4846114965857178, 4846114965851777, 4846114965786479, 4846114965721022, 4846114965332580, 4846114964944471, 4846114964556695, 4846114964169251, 4846114963782139, 4846114963395358, 4846114963008909, 4846114954837455, 4846114945241394, 4846114935653278, 4846114926073099, 4846114867596742, 4846114772369423, 4846114677220837, 4846114582150923, 4846114487159618, 4846114392246859, 4846114297412583, 4846114202656729].getD k 0

/-- The field modulus of the fp32 schedule. -/
def Q : ℕ := 2 ^ 32 - 99

/-- `(2^32 / Q)^372 ≤ r6 / 10^8` and `(2^32 / Q)^310 ≤ r5 / 10^8`: the cost of replacing the exact
field-digit laws of six or five rows (at most 62 digits per row, each at most `2^28 / Q`) by
uniform digits. -/
def r6 : ℕ := 100000858

def r5 : ℕ := 100000715

def chooseK (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- The number of supports in colex cylinders `8..29`, out of `2^98`. -/
def lateW : ℕ := 2 ^ 98 - (chooseK 126 31 + chooseK 122 30 + chooseK 121 29 + chooseK 114 28 +
  chooseK 104 27 + chooseK 100 26 + chooseK 92 25 + chooseK 91 24)

/-- The contribution of coefficient `k`, over `2^204 * 10^8`: 80 positions with six field rows,
192 with five field rows and the binary row, 240 with five field rows. -/
def term (k : ℕ) : ℕ :=
  match cst k with
  | (h1, cp0, cm0, cp1, cm1, cp2, cm2) =>
    80 * psiN 43 * r6 * (cp0 + cm0) * 2 ^ 52 + 192 * psiN h1 * binN h1 k * r5 * (cp1 + cm1) +
      240 * psiN 47 * r5 * (cp2 + cm2) * 2 ^ 52

/-- The final facts of `Pi3Rows.lean` that the L3 row uses, with the text of that file: the
fields are `fun k hk s => coeff_sound k hk (chk_all k hk) s`, `total_le`, `rowGF_le_rowP`,
`r6_spec`, `r5_spec` and `h1_spec`. -/
structure Pi3Kernel : Prop where
  coeff_sound : ∀ (k : ℕ), k < 128 → ∀ (s : ℕ),
    ((upN (xP k 10) s : ℝ) * Real.exp (((43 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 10 + 512 : ℕ))) ≤
        (cst k).2.1 / 2 ^ 100 * (2 ^ (60 * 10) * 32 : ℕ) ∧
      (loN (xP k 10) s : ℝ) * Real.exp (-(((43 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 10 - 513 : ℕ))) ≤
        (cst k).2.2.1 / 2 ^ 100 * (2 ^ (60 * 10) * 32 : ℕ)) ∧
    ((upN (xP k 9) s : ℝ) *
          Real.exp ((((cst k).1 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 9 + 512 : ℕ))) ≤
        (cst k).2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ) ∧
      (loN (xP k 9) s : ℝ) *
          Real.exp (-((((cst k).1 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 9 - 513 : ℕ))) ≤
        (cst k).2.2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ)) ∧
    ((upN (xP k 9) s : ℝ) * Real.exp (((47 : ℕ) : ℝ) / 1000 * ((s : ℝ) - (496 * 9 + 512 : ℕ))) ≤
        (cst k).2.2.2.2.2.1 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ) ∧
      (loN (xP k 9) s : ℝ) * Real.exp (-(((47 : ℕ) : ℝ) / 1000) * ((s : ℝ) - (496 * 9 - 513 : ℕ))) ≤
        (cst k).2.2.2.2.2.2 / 2 ^ 100 * (2 ^ (60 * 9) * 32 : ℕ))
  total_le : ksum term 128 * 10 ^ 6 + 12 * lateW * 2 ^ 106 * 10 ^ 14 ≤ 119194 * 2 ^ 204 * 10 ^ 8
  rowGF_le_rowP : ∀ (k i : ℕ), i < L →
    (rowGF cntU 16 k).coeff i ≤ 2 ^ RS * (rowP k).coeff i
  r6_spec : 2 ^ (32 * 372) * 10 ^ 8 ≤ r6 * Q ^ 372
  r5_spec : 2 ^ (32 * 310) * 10 ^ 8 ≤ r5 * Q ^ 310
  h1_spec : ∀ k < 128, (cst k).1 = 46 ∨ (cst k).1 = 47

end Pi3

end Pi3Block


/-! ## Tools: tails of polynomials, the hazard step (hr.md Lemma 3.3), joint laws, domination -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

theorem coeff_smul_r (c : ℝ) (P : ℝ[X]) (n : ℕ) : (c • P).coeff n = c * P.coeff n := by simp

theorem coeff_fsum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by simp

/-! ### Upper and lower tails of a polynomial with real coefficients

A law on the integers is a polynomial: the weight of the value `v` is the coefficient of
`X ^ (v + shift)`. Sums of independent values are products. -/

/-- The weight of the exponents `≥ t`. -/
def upR (P : ℝ[X]) (t : ℕ) : ℝ := ∑ n ∈ P.support with t ≤ n, P.coeff n

/-- The weight of the exponents `≤ t`. -/
def loR (P : ℝ[X]) (t : ℕ) : ℝ := ∑ n ∈ P.support with n ≤ t, P.coeff n

theorem upR_eq (P : ℝ[X]) (t : ℕ) {s : Finset ℕ} (hs : P.support ⊆ s) :
    upR P t = ∑ n ∈ s with t ≤ n, P.coeff n := by
  unfold upR
  refine sum_subset (filter_subset_filter _ hs) fun n hn hn' => ?_
  rw [mem_filter] at hn hn'
  exact notMem_support_iff.mp fun h => hn' ⟨h, hn.2⟩

theorem loR_eq (P : ℝ[X]) (t : ℕ) {s : Finset ℕ} (hs : P.support ⊆ s) :
    loR P t = ∑ n ∈ s with n ≤ t, P.coeff n := by
  unfold loR
  refine sum_subset (filter_subset_filter _ hs) fun n hn hn' => ?_
  rw [mem_filter] at hn hn'
  exact notMem_support_iff.mp fun h => hn' ⟨h, hn.2⟩

theorem upR_add (P Q : ℝ[X]) (t : ℕ) : upR (P + Q) t = upR P t + upR Q t := by
  rw [upR_eq (P + Q) t (s := P.support ∪ Q.support) support_add,
    upR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    upR_eq Q t (s := P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  simp only [coeff_add]

theorem loR_add (P Q : ℝ[X]) (t : ℕ) : loR (P + Q) t = loR P t + loR Q t := by
  rw [loR_eq (P + Q) t (s := P.support ∪ Q.support) support_add,
    loR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    loR_eq Q t (s := P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  simp only [coeff_add]

theorem upR_zero (t : ℕ) : upR 0 t = 0 := by simp [upR]

theorem loR_zero (t : ℕ) : loR 0 t = 0 := by simp [loR]

/-- `upR · t` as an additive map. -/
def upHom (t : ℕ) : ℝ[X] →+ ℝ := AddMonoidHom.mk' (fun P => upR P t) fun P Q => upR_add P Q t

/-- `loR · t` as an additive map. -/
def loHom (t : ℕ) : ℝ[X] →+ ℝ := AddMonoidHom.mk' (fun P => loR P t) fun P Q => loR_add P Q t

theorem upR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℕ) :
    upR (∑ i ∈ s, f i) t = ∑ i ∈ s, upR (f i) t := map_sum (upHom t) f s

theorem loR_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℕ) :
    loR (∑ i ∈ s, f i) t = ∑ i ∈ s, loR (f i) t := map_sum (loHom t) f s

theorem upR_smul (c : ℝ) (P : ℝ[X]) (t : ℕ) : upR (c • P) t = c * upR P t := by
  rw [upR_eq (c • P) t (support_smul c P), upR, mul_sum]
  simp only [coeff_smul_r]

theorem loR_smul (c : ℝ) (P : ℝ[X]) (t : ℕ) : loR (c • P) t = c * loR P t := by
  rw [loR_eq (c • P) t (support_smul c P), loR, mul_sum]
  simp only [coeff_smul_r]

theorem support_X_pow_sub (n : ℕ) : ((X : ℝ[X]) ^ n).support ⊆ {n} := by
  rw [support_X_pow]

theorem upR_X_pow (n t : ℕ) : upR ((X : ℝ[X]) ^ n) t = if t ≤ n then 1 else 0 := by
  rw [upR_eq _ t (support_X_pow_sub n), sum_filter, sum_singleton, coeff_X_pow_self]

theorem loR_X_pow (n t : ℕ) : loR ((X : ℝ[X]) ^ n) t = if n ≤ t then 1 else 0 := by
  rw [loR_eq _ t (support_X_pow_sub n), sum_filter, sum_singleton, coeff_X_pow_self]

theorem support_mul_X_pow_sub (P : ℝ[X]) (j : ℕ) :
    (P * X ^ j).support ⊆ P.support.image (· + j) := by
  intro n hn
  rw [mem_support_iff, coeff_mul_X_pow'] at hn
  split_ifs at hn with h
  · exact mem_image.mpr ⟨n - j, mem_support_iff.mpr hn, Nat.sub_add_cancel h⟩
  · exact absurd rfl hn

theorem upR_mul_X_pow (P : ℝ[X]) (j t : ℕ) : upR (P * X ^ j) t = upR P (t - j) := by
  rw [upR_eq _ t (support_mul_X_pow_sub P j), sum_filter,
    sum_image fun a _ b _ h => Nat.add_right_cancel h, upR, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_mul_X_pow]
  simp only [Nat.sub_le_iff_le_add]

theorem loR_mul_X_pow (P : ℝ[X]) (j t : ℕ) :
    loR (P * X ^ j) t = if j ≤ t then loR P (t - j) else 0 := by
  rw [loR_eq _ t (support_mul_X_pow_sub P j), sum_filter,
    sum_image fun a _ b _ h => Nat.add_right_cancel h]
  split_ifs with h
  · rw [loR, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_mul_X_pow]
    simp only [Nat.le_sub_iff_add_le h]
  · refine sum_eq_zero fun m _ => ?_
    have hm : ¬ m + j ≤ t := by omega
    simp only [hm, ↓reduceIte]

/-- The tail of a product, by the value of the second factor. -/
theorem upR_mul (P Y : ℝ[X]) (t : ℕ) : upR (P * Y) t = Y.sum fun j a => a * upR P (t - j) := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, upR_add, hp, hq, sum_add_index] <;> intros <;> ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm P, mul_assoc, ← smul_eq_C_mul, upR_smul,
      upR_mul_X_pow, C_mul_X_pow_eq_monomial, sum_monomial_index]
    ring

theorem loR_mul (P Y : ℝ[X]) (t : ℕ) :
    loR (P * Y) t = Y.sum fun j a => if j ≤ t then a * loR P (t - j) else 0 := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, loR_add, hp, hq, sum_add_index]
    · intro i
      split_ifs <;> ring
    · intro a b₁ b₂
      split_ifs <;> ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm P, mul_assoc, ← smul_eq_C_mul, loR_smul,
      loR_mul_X_pow, C_mul_X_pow_eq_monomial, sum_monomial_index]
    · split_ifs <;> ring
    · split_ifs <;> ring

/-! ### Coefficientwise order -/

/-- Nonnegative coefficients. -/
def CN (P : ℝ[X]) : Prop := ∀ n, 0 ≤ P.coeff n

/-- Coefficientwise `≤`. -/
def CLE (P Q : ℝ[X]) : Prop := ∀ n, P.coeff n ≤ Q.coeff n

theorem CLE.refl (P : ℝ[X]) : CLE P P := fun _ => le_rfl

theorem CLE.trans {P Q R : ℝ[X]} (h1 : CLE P Q) (h2 : CLE Q R) : CLE P R :=
  fun n => (h1 n).trans (h2 n)

theorem CN.of_le {P Q : ℝ[X]} (hP : CN P) (h : CLE P Q) : CN Q := fun n => (hP n).trans (h n)

theorem CN.zero : CN 0 := fun n => by simp

theorem CN.one : CN 1 := fun n => by
  rw [coeff_one]
  split_ifs <;> norm_num

theorem CN.X_pow (n : ℕ) : CN ((X : ℝ[X]) ^ n) := fun m => by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

theorem CN.add {P Q : ℝ[X]} (hP : CN P) (hQ : CN Q) : CN (P + Q) := fun n => by
  rw [coeff_add]
  exact add_nonneg (hP n) (hQ n)

theorem CN.mul {P Q : ℝ[X]} (hP : CN P) (hQ : CN Q) : CN (P * Q) := fun n => by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _)

theorem CN.smul {c : ℝ} (hc : 0 ≤ c) {P : ℝ[X]} (hP : CN P) : CN (c • P) := fun n => by
  rw [coeff_smul_r]
  exact mul_nonneg hc (hP n)

theorem CN.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, CN (f i)) :
    CN (∑ i ∈ s, f i) := fun n => by
  rw [coeff_fsum]
  exact sum_nonneg fun i hi => h i hi n

theorem CN.prod {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} (h : ∀ i ∈ s, CN (f i)) :
    CN (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using CN.one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem CN.pow {P : ℝ[X]} (hP : CN P) (n : ℕ) : CN (P ^ n) := by
  induction n with
  | zero => simpa using CN.one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

theorem CN.ite {P : ℝ[X]} (hP : CN P) (c : Prop) [Decidable c] : CN (if c then P else 0) := by
  split_ifs
  · exact hP
  · exact CN.zero

theorem CN.natMap (q : ℕ[X]) : CN (q.map (Nat.castRingHom ℝ)) := fun n => by
  rw [coeff_map]
  exact Nat.cast_nonneg _

theorem CLE.add {P P' Q Q' : ℝ[X]} (h1 : CLE P P') (h2 : CLE Q Q') : CLE (P + Q) (P' + Q') :=
  fun n => by
    rw [coeff_add, coeff_add]
    exact add_le_add (h1 n) (h2 n)

theorem CLE.mul {P P' Q Q' : ℝ[X]} (hP : CN P) (hQ : CN Q) (h1 : CLE P P') (h2 : CLE Q Q') :
    CLE (P * Q) (P' * Q') := fun n => by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun x _ => mul_le_mul (h1 _) (h2 _) (hQ _) ((hP _).trans (h1 _))

theorem CLE.smul {c : ℝ} (hc : 0 ≤ c) {P Q : ℝ[X]} (h : CLE P Q) : CLE (c • P) (c • Q) :=
  fun n => by
    rw [coeff_smul_r, coeff_smul_r]
    exact mul_le_mul_of_nonneg_left (h n) hc

theorem CLE.sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ[X]} (h : ∀ i ∈ s, CLE (f i) (g i)) :
    CLE (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun n => by
  rw [coeff_fsum, coeff_fsum]
  exact sum_le_sum fun i hi => h i hi n

theorem CLE.prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ[X]} (hf : ∀ i ∈ s, CN (f i))
    (h : ∀ i ∈ s, CLE (f i) (g i)) : CLE (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using CLE.refl 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact CLE.mul (hf a (mem_insert_self a s)) (CN.prod fun i hi => hf i (mem_insert_of_mem hi))
      (h a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi))

theorem CLE.pow {P Q : ℝ[X]} (hP : CN P) (h : CLE P Q) (n : ℕ) : CLE (P ^ n) (Q ^ n) := by
  induction n with
  | zero => simpa using CLE.refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact CLE.mul (hP.pow n) hP ih h

theorem upR_mono {P Q : ℝ[X]} (h : CLE P Q) (t : ℕ) : upR P t ≤ upR Q t := by
  rw [upR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    upR_eq Q t (s := P.support ∪ Q.support) subset_union_right]
  exact sum_le_sum fun n _ => h n

theorem loR_mono {P Q : ℝ[X]} (h : CLE P Q) (t : ℕ) : loR P t ≤ loR Q t := by
  rw [loR_eq P t (s := P.support ∪ Q.support) subset_union_left,
    loR_eq Q t (s := P.support ∪ Q.support) subset_union_right]
  exact sum_le_sum fun n _ => h n

theorem upR_nonneg {P : ℝ[X]} (h : CN P) (t : ℕ) : 0 ≤ upR P t :=
  sum_nonneg fun n _ => h n

theorem loR_nonneg {P : ℝ[X]} (h : CN P) (t : ℕ) : 0 ≤ loR P t :=
  sum_nonneg fun n _ => h n

theorem eval_mono {P Q : ℝ[X]} (h : CLE P Q) {x : ℝ} (hx : 0 ≤ x) : P.eval x ≤ Q.eval x := by
  have hs : ∀ R : ℝ[X], R.support ⊆ P.support ∪ Q.support → R.eval x =
      ∑ n ∈ P.support ∪ Q.support, R.coeff n * x ^ n := by
    intro R hR
    rw [eval_eq_sum, Polynomial.sum]
    exact sum_subset hR fun n _ hn => by rw [notMem_support_iff.mp hn, zero_mul]
  rw [hs P subset_union_left, hs Q subset_union_right]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (h n) (pow_nonneg hx n)

theorem eval_nonneg {P : ℝ[X]} (h : CN P) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.eval x := by
  rw [eval_eq_sum, Polynomial.sum]
  exact sum_nonneg fun n _ => mul_nonneg (h n) (pow_nonneg hx n)

/-- The tails of a polynomial with natural coefficients are `Pi3.upN` and `Pi3.loN`. -/
theorem upR_natMap (q : ℕ[X]) (s : ℕ) : upR (q.map (Nat.castRingHom ℝ)) s = (Pi3.upN q s : ℝ) := by
  have hs : (q.map (Nat.castRingHom ℝ)).support ⊆ range (q.natDegree + 1) := fun n hn => by
    rw [mem_support_iff, coeff_map] at hn
    have h : q.coeff n ≠ 0 := fun h => hn (by rw [h]; simp)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h))
  rw [upR_eq _ s hs]
  unfold Pi3.upN
  push_cast
  exact sum_congr rfl fun n _ => by rw [coeff_map]; rfl

theorem loR_natMap (q : ℕ[X]) (s : ℕ) : loR (q.map (Nat.castRingHom ℝ)) s = (Pi3.loN q s : ℝ) := by
  have hs : (q.map (Nat.castRingHom ℝ)).support ⊆ range (q.natDegree + 1) := fun n hn => by
    rw [mem_support_iff, coeff_map] at hn
    have h : q.coeff n ≠ 0 := fun h => hn (by rw [h]; simp)
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h))
  rw [loR_eq _ s hs]
  unfold Pi3.loN
  push_cast
  refine sum_congr (filter_congr fun n _ => ?_) fun n _ => by rw [coeff_map]; rfl
  simp only [id, Nat.lt_succ_iff]

/-! ### The hazard step (hr.md Lemma 3.3) -/

/-- **hr.md Lemma 3.3, upper tail.** `P` is the law of `X + U` and `Y` the (sub-probability) law
of the other rows. If the tail of `P` at every `s` is at most `C e^{-h (s - τ)}`, then the tail
of the sum at `t` is at most `C e^{-h (t - τ)} E e^{h Y}`. -/
theorem hazard_up (P Y : ℝ[X]) (hY : CN Y) {h C : ℝ} {τ : ℕ} (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hP : ∀ s : ℕ, upR P s * Real.exp (h * ((s : ℝ) - τ)) ≤ C) (t : ℕ) :
    upR (P * Y) t ≤ C * Real.exp (-(h * ((t : ℝ) - τ))) * Y.eval (Real.exp h) := by
  rw [upR_mul, eval_eq_sum, Polynomial.sum, Polynomial.sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 : upR P (t - j) ≤ C * Real.exp (-(h * (((t - j : ℕ) : ℝ) - τ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hP _
  have h2 : (t : ℝ) - j ≤ ((t - j : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    have h0 : t ≤ t - j + j := by omega
    exact_mod_cast h0
  have h3 : Real.exp (-(h * (((t - j : ℕ) : ℝ) - τ))) ≤
      Real.exp (-(h * ((t : ℝ) - τ))) * Real.exp h ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc Y.coeff j * upR P (t - j)
      ≤ Y.coeff j * (C * (Real.exp (-(h * ((t : ℝ) - τ))) * Real.exp h ^ j)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC)) (hY j)
    _ = C * Real.exp (-(h * ((t : ℝ) - τ))) * (Y.coeff j * Real.exp h ^ j) := by ring

/-- **hr.md Lemma 3.3, lower tail.** -/
theorem hazard_lo (P Y : ℝ[X]) (hY : CN Y) {h C : ℝ} {τ : ℕ} (hC : 0 ≤ C)
    (hP : ∀ s : ℕ, loR P s * Real.exp (-h * ((s : ℝ) - τ)) ≤ C) (t : ℕ) :
    loR (P * Y) t ≤ C * Real.exp (h * ((t : ℝ) - τ)) * Y.eval (Real.exp (-h)) := by
  rw [loR_mul, eval_eq_sum, Polynomial.sum, Polynomial.sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hpos : 0 ≤ C * Real.exp (h * ((t : ℝ) - τ)) * (Y.coeff j * Real.exp (-h) ^ j) :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg (hY j) (pow_pos (Real.exp_pos _) j).le)
  split_ifs with hj
  · have h1 : loR P (t - j) ≤ C * Real.exp (h * (((t - j : ℕ) : ℝ) - τ)) := by
      have := hP (t - j)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
      exact this
    have h3 : Real.exp (h * (((t - j : ℕ) : ℝ) - τ)) =
        Real.exp (h * ((t : ℝ) - τ)) * Real.exp (-h) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hj]
      congr 1
      ring
    calc Y.coeff j * loR P (t - j)
        ≤ Y.coeff j * (C * (Real.exp (h * ((t : ℝ) - τ)) * Real.exp (-h) ^ j)) := by
          rw [← h3]
          exact mul_le_mul_of_nonneg_left h1 (hY j)
      _ = C * Real.exp (h * ((t : ℝ) - τ)) * (Y.coeff j * Real.exp (-h) ^ j) := by ring
  · exact hpos

/-! ### Joint laws of independent rows -/

/-- If each row has the same law under two parametrisations, so has the family of rows. -/
theorem joint_law {ι α β X : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (f : ι → α → X) (g : ι → β → X) (ca cb : ℝ)
    (h : ∀ r (F : X → ℝ), ca * ∑ a, F (f r a) = cb * ∑ b, F (g r b)) (G : (ι → X) → ℝ) :
    ca ^ Fintype.card ι * ∑ a : ι → α, G (fun r => f r (a r)) =
      cb ^ Fintype.card ι * ∑ b : ι → β, G (fun r => g r (b r)) := by
  let T : Finset (ι → X) := Fintype.piFinset fun r => univ.image (f r) ∪ univ.image (g r)
  have hG : ∀ x ∈ T, G x = ∑ t ∈ T, G t * ∏ r, (if x r = t r then (1 : ℝ) else 0) := by
    intro x hx
    rw [sum_eq_single x]
    · simp
    · intro t _ ht
      have : ∃ r, x r ≠ t r := by
        by_contra hc
        push Not at hc
        exact ht (funext fun r => (hc r).symm)
      obtain ⟨r, hr⟩ := this
      rw [prod_eq_zero (mem_univ r) (by simp only [hr, ↓reduceIte]), mul_zero]
    · exact fun hx' => absurd hx hx'
  have hf : ∀ a : ι → α, (fun r => f r (a r)) ∈ T := fun a =>
    Fintype.mem_piFinset.mpr fun r => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hg : ∀ b : ι → β, (fun r => g r (b r)) ∈ T := fun b =>
    Fintype.mem_piFinset.mpr fun r => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have key : ∀ t : ι → X,
      ca ^ Fintype.card ι * ∑ a : ι → α, ∏ r, (if f r (a r) = t r then (1 : ℝ) else 0) =
        cb ^ Fintype.card ι * ∑ b : ι → β, ∏ r, (if g r (b r) = t r then (1 : ℝ) else 0) := by
    intro t
    have e1 := prod_univ_sum (fun _ : ι => (univ : Finset α))
      (fun r a => if f r a = t r then (1 : ℝ) else 0)
    have e2 := prod_univ_sum (fun _ : ι => (univ : Finset β))
      (fun r b => if g r b = t r then (1 : ℝ) else 0)
    rw [Fintype.piFinset_univ] at e1 e2
    rw [← e1, ← e2, ← card_univ, ← prod_const, ← prod_const, ← prod_mul_distrib,
      ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => h r fun x => if x = t r then 1 else 0
  calc ca ^ Fintype.card ι * ∑ a : ι → α, G (fun r => f r (a r))
      = ∑ t ∈ T, G t * (ca ^ Fintype.card ι *
          ∑ a : ι → α, ∏ r, (if f r (a r) = t r then (1 : ℝ) else 0)) := by
        rw [sum_congr rfl fun a _ => hG _ (hf a), sum_comm, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]
        ring
    _ = ∑ t ∈ T, G t * (cb ^ Fintype.card ι *
          ∑ b : ι → β, ∏ r, (if g r (b r) = t r then (1 : ℝ) else 0)) := by
        simp only [key]
    _ = cb ^ Fintype.card ι * ∑ b : ι → β, G (fun r => g r (b r)) := by
        rw [sum_congr rfl fun b _ => hG _ (hg b), sum_comm, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]
        ring

/-! ### Domination of a law with bounded fibres by the uniform law -/

/-- A function of the coordinates in `R` only, summed over all coordinates. -/
theorem sum_restrict {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] (R : Finset ι)
    (H : ({i // i ∈ R} → γ) → ℝ) :
    ∑ v : ι → γ, H (fun i => v i.1) =
      (Fintype.card γ : ℝ) ^ (Fintype.card ι - #R) * ∑ v1 : {i // i ∈ R} → γ, H v1 := by
  have hcard : Fintype.card {i // i ∉ R} = Fintype.card ι - #R := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ R) fun _ => γ).symm,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v1 _ => ?_
  have : ∀ v2 : {i // i ∉ R} → γ,
      H (fun i : {i // i ∈ R} =>
        (Equiv.piEquivPiSubtypeProd (· ∈ R) fun _ => γ).symm (v1, v2) i.1) = H v1 := by
    intro v2
    congr 1
    funext i
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  rw [sum_congr rfl fun v2 _ => this v2, sum_const, card_univ, Fintype.card_fun, hcard,
    nsmul_eq_mul]
  push_cast
  rfl

/-- A function of `ι` digits that reads only the digits in `R`: under digits `φ ∘ v` of a
uniform `v`, where every digit value has at most `M` preimages, its sum is at most
`(M / card α)^#R` times the count of all digit vectors, up to the cardinalities. -/
theorem dom_sum {ι α δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype δ] [Nonempty δ]
    (φ : α → δ) (M : ℕ) (hM : ∀ e, #(univ.filter fun a => φ a = e) ≤ M)
    (F : (ι → δ) → ℝ) (hF : ∀ d, 0 ≤ F d) (R : Finset ι)
    (hR : ∀ d d' : ι → δ, (∀ i ∈ R, d i = d' i) → F d = F d') :
    (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ∑ v : ι → α, F (fun i => φ (v i)) ≤
      (M : ℝ) ^ #R * (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) * ∑ d : ι → δ, F d := by
  let d0 : δ := Classical.arbitrary δ
  let ext : ({i // i ∈ R} → δ) → ι → δ := fun d1 i => if h : i ∈ R then d1 ⟨i, h⟩ else d0
  let F' : ({i // i ∈ R} → δ) → ℝ := fun d1 => F (ext d1)
  have hF' : ∀ d : ι → δ, F d = F' fun i => d i.1 := fun d =>
    hR _ _ fun i hi => by simp [ext, hi]
  have hcard : Fintype.card {i // i ∉ R} = Fintype.card ι - #R := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have h1 : ∑ v : ι → α, F (fun i => φ (v i)) =
      (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ∑ v1 : {i // i ∈ R} → α, F' fun i => φ (v1 i) := by
    rw [← sum_restrict R fun v1 : {i // i ∈ R} → α => F' fun i => φ (v1 i)]
    exact sum_congr rfl fun v _ => hF' _
  have h2 : ∑ d : ι → δ, F d =
      (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ∑ d1 : {i // i ∈ R} → δ, F' d1 := by
    rw [← sum_restrict R F']
    exact sum_congr rfl fun d _ => hF' _
  have h3 : ∑ v1 : {i // i ∈ R} → α, F' (fun i => φ (v1 i)) ≤
      (M : ℝ) ^ #R * ∑ d1 : {i // i ∈ R} → δ, F' d1 := by
    rw [← sum_fiberwise (s := univ) (g := fun v1 : {i // i ∈ R} → α => fun i => φ (v1 i)), mul_sum]
    refine sum_le_sum fun d1 _ => ?_
    have hfib : (univ.filter fun v1 : {i // i ∈ R} → α => (fun i => φ (v1 i)) = d1) =
        Fintype.piFinset fun i => univ.filter fun a => φ a = d1 i := by
      ext v1
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
    rw [sum_congr rfl fun v1 hv => by rw [(mem_filter.mp hv).2], sum_const, hfib,
      Fintype.card_piFinset, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hF _)
    have : (∏ i : {i // i ∈ R}, #(univ.filter fun a => φ a = d1 i)) ≤ M ^ #R := by
      refine (prod_le_prod fun i _ => hM (d1 i)).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_coe]
    exact_mod_cast this
  rw [h1, h2]
  have hδ : (0 : ℝ) ≤ (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) := by positivity
  have hα : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ (Fintype.card ι - #R) := by positivity
  calc (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ((Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ∑ v1 : {i // i ∈ R} → α, F' fun i => φ (v1 i))
      ≤ (Fintype.card δ : ℝ) ^ (Fintype.card ι - #R) * ((Fintype.card α : ℝ) ^ (Fintype.card ι - #R) *
        ((M : ℝ) ^ #R * ∑ d1 : {i // i ∈ R} → δ, F' d1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hα) hδ
    _ = _ := by ring

end L3Row


/-! ## The row law as a count over supports, signs and digits (hr.md Lemma 3.2), first half:
the product over the 80 packing units is a sum over hit patterns, signs and digits. -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The packing units as a partition of the physical coordinates -/

/-- The coordinate of single unit `u`. -/
def xs (u : Fin 32) : Fin 128 := ⟨Pi3.unitX1 u.val, by unfold Pi3.unitX1; split_ifs <;> omega⟩

/-- The first coordinate of pair unit `32 + v`, holding `a + b`. -/
def xa (v : Fin 48) : Fin 128 := ⟨Pi3.unitX1 (32 + v.val), by unfold Pi3.unitX1; split_ifs <;> omega⟩

/-- The second coordinate of pair unit `32 + v`, holding `b - a`. -/
def xb (v : Fin 48) : Fin 128 := ⟨Pi3.unitX2 (32 + v.val), by unfold Pi3.unitX2; split_ifs <;> omega⟩

def unitMap : Fin 32 ⊕ (Fin 48 ⊕ Fin 48) → Fin 128
  | .inl u => xs u
  | .inr (.inl v) => xa v
  | .inr (.inr v) => xb v

theorem unitMap_bij : Function.Bijective unitMap := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by simp⟩

/-- The 128 physical coordinates are the 32 singles and the two coordinates of the 48 pairs. -/
def unitE : Fin 32 ⊕ (Fin 48 ⊕ Fin 48) ≃ Fin 128 := Equiv.ofBijective unitMap unitMap_bij

theorem sum_by_units {M : Type*} [AddCommMonoid M] (f : Fin 128 → M) :
    ∑ x, f x = ∑ u, f (xs u) + (∑ v, f (xa v) + ∑ v, f (xb v)) := by
  rw [← Equiv.sum_comp unitE, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem forall_units (p : Fin 128 → Prop) :
    (∀ x, p x) ↔ (∀ u, p (xs u)) ∧ (∀ v, p (xa v)) ∧ ∀ v, p (xb v) := by
  constructor
  · exact fun h => ⟨fun u => h _, fun v => h _, fun v => h _⟩
  · rintro ⟨h1, h2, h3⟩ x
    obtain ⟨y, rfl⟩ := unitE.surjective x
    rcases y with u | v | v
    · exact h1 u
    · exact h2 v
    · exact h3 v

/-- A sum over all assignments of local data to the coordinates, of a product over the units, is
the product of the sums over the local data of each unit. -/
theorem sum_units {M Ω : Type*} [CommSemiring M] [Fintype Ω] (gS : Fin 32 → Ω → M)
    (gP : Fin 48 → Ω → Ω → M) :
    ∑ τ : Fin 128 → Ω, (∏ u, gS u (τ (xs u))) * ∏ v, gP v (τ (xa v)) (τ (xb v)) =
      (∏ u, ∑ ω, gS u ω) * ∏ v, ∑ ω, ∑ ω', gP v ω ω' := by
  have e1 := prod_univ_sum (fun _ : Fin 32 => (univ : Finset Ω)) gS
  have e2 := prod_univ_sum (fun _ : Fin 48 => (univ : Finset (Ω × Ω))) fun v p => gP v p.1 p.2
  rw [Fintype.piFinset_univ] at e1 e2
  simp only [← Fintype.sum_prod_type'] at *
  rw [e1, e2, sum_mul_sum, ← Equiv.sum_comp (Equiv.arrowCongr unitE (Equiv.refl Ω)),
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _)]
  refine sum_congr rfl fun f _ => ?_
  have hs : ∀ u, unitE.symm (xs u) = Sum.inl u := fun u => unitE.symm_apply_apply (Sum.inl u)
  have ha : ∀ v, unitE.symm (xa v) = Sum.inr (Sum.inl v) := fun v =>
    unitE.symm_apply_apply (Sum.inr (Sum.inl v))
  have hb : ∀ v, unitE.symm (xb v) = Sum.inr (Sum.inr v) := fun v =>
    unitE.symm_apply_apply (Sum.inr (Sum.inr v))
  simp [Equiv.arrowCongr, hs, ha, hb, Equiv.sumArrowEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-! ### The local data of a coordinate and the unit factors -/

/-- Hit, sign (`true` is `+`) and digit code (the digit is the code minus 8). -/
abbrev Om : Type := Bool × Bool × Fin 16

/-- The hit pattern is allowed by the status: a fixed coordinate (2) is hit, an excluded one (0)
is not. -/
def okH (st : ℕ) (h : Bool) : Prop := (h = true → st ≠ 0) ∧ (h = false → st ≠ 2)

def hN (ω : Om) : ℕ := if ω.1 then 1 else 0

/-- Exponent of a hit single: `16 ± d`. -/
def e1 (ω : Om) : ℕ := if ω.2.1 then 8 + ω.2.2.val else 24 - ω.2.2.val

/-- Exponent of a pair hit at its first coordinate: `16 ± (a + b)`. -/
def eA (ω ω' : Om) : ℕ :=
  if ω.2.1 then ω.2.2.val + ω'.2.2.val else 32 - ω.2.2.val - ω'.2.2.val

/-- Exponent of a pair hit at its second coordinate: `16 ± (b - a)`. -/
def eB (ω ω' : Om) : ℕ :=
  if ω'.2.1 then 16 + ω'.2.2.val - ω.2.2.val else 16 + ω.2.2.val - ω'.2.2.val

def gS (st : ℕ) (ω : Om) : ℕ[X][X] :=
  if okH st ω.1 then X ^ hN ω * C (X ^ (hN ω * e1 ω)) else 0

def gP (st st' : ℕ) (ω ω' : Om) : ℕ[X][X] :=
  if okH st ω.1 ∧ okH st' ω'.1 then
    X ^ (hN ω + hN ω') * C (X ^ (hN ω * eA ω ω' + hN ω' * eB ω ω'))
  else 0

theorem sum_Om {M : Type*} [AddCommMonoid M] (F : Om → M) :
    ∑ ω, F ω = ∑ d : Fin 16, F (false, true, d) + ∑ d : Fin 16, F (false, false, d) +
      (∑ d : Fin 16, F (true, true, d) + ∑ d : Fin 16, F (true, false, d)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem ksum_eq_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    Pi3.ksum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Pi3.ksum]
  | succ n ih => rw [Pi3.ksum, ih, sum_range_succ]

theorem ksum_fin {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    Pi3.ksum f n = ∑ i : Fin n, f i.val := by
  rw [ksum_eq_sum, Fin.sum_univ_eq_sum_range]

theorem kS_eq : Pi3.kS Pi3.cntU (X : ℕ[X]) = ∑ d : Fin 16, (X ^ (8 + d.val) + X ^ (24 - d.val)) := by
  unfold Pi3.kS
  rw [ksum_fin]
  simp [Pi3.cntU]

theorem kA_eq : Pi3.kA Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (d.val + d'.val) + X ^ (32 - d.val - d'.val)) := by
  unfold Pi3.kA
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

theorem kB_eq : Pi3.kB Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (16 + d'.val - d.val) + X ^ (16 + d.val - d'.val)) := by
  unfold Pi3.kB
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

theorem kT_eq : Pi3.kT Pi3.cntU (X : ℕ[X]) =
    ∑ d : Fin 16, ∑ d' : Fin 16, (X ^ (16 + 2 * d'.val) + X ^ (48 - 2 * d'.val) +
      X ^ (16 + 2 * d.val) + X ^ (48 - 2 * d.val)) := by
  unfold Pi3.kT
  rw [ksum_fin]
  simp [Pi3.cntU, ksum_fin]

/-- The factor of a single unit is the sum over its local data. -/
theorem sum_gS (u st st' : ℕ) (hu : u < 32) :
    ∑ ω, gS st ω = Pi3.ufacY Pi3.cntU 16 u st st' := by
  unfold Pi3.ufacY Pi3.fac
  simp only [hu, ↓reduceIte]
  rw [sum_Om, kS_eq]
  by_cases h0 : st = 0
  · subst h0
    simp [gS, okH, hN]
    rw [map_ofNat C 32]
    norm_num
  · by_cases h2 : st = 2
    · subst h2
      simp [gS, okH, hN, e1, sum_add_distrib]
      rw [← mul_sum, ← mul_sum, ← mul_add]
      ring
    · simp [gS, okH, hN, e1, h0, h2, sum_add_distrib]
      rw [map_ofNat C 32, ← mul_sum, ← mul_sum, ← mul_add]
      ring

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The factor of a pair unit is the sum over the local data of its two coordinates. -/
theorem sum_gP (u st st' : ℕ) (hu : ¬ u < 32) :
    ∑ ω, ∑ ω', gP st st' ω ω' = Pi3.ufacY Pi3.cntU 16 u st st' := by
  have e1 : ∀ x y : Fin 16, x.val + y.val + (16 + y.val - x.val) = 16 + 2 * y.val := by
    intro x y; omega
  have e2 : ∀ x y : Fin 16, x.val + y.val + (16 + x.val - y.val) = 16 + 2 * x.val := by
    intro x y; omega
  have e3 : ∀ x y : Fin 16, 32 - x.val - y.val + (16 + y.val - x.val) = 48 - 2 * x.val := by
    intro x y; omega
  have e4 : ∀ x y : Fin 16, 32 - x.val - y.val + (16 + x.val - y.val) = 48 - 2 * y.val := by
    intro x y; omega
  unfold Pi3.ufacY Pi3.fac
  simp only [hu, ↓reduceIte]
  rw [kA_eq, kB_eq, kT_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have c : (st = 0 ∨ st = 2 ∨ (st ≠ 0 ∧ st ≠ 2)) := by omega
  have c' : (st' = 0 ∨ st' = 2 ∨ (st' ≠ 0 ∧ st' ≠ 2)) := by omega
  rcases c with rfl | rfl | ⟨h0, h2⟩ <;> rcases c' with rfl | rfl | ⟨h0', h2'⟩ <;>
    simp [gP, okH, hN, eA, eB, *] <;>
    simp only [e1, e2, e3, e4, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      map_ofNat C, nsmul_eq_mul] <;>
    norm_num <;> ring

end L3Row


/-! ## The row law as a count over supports, signs and digits (hr.md Lemma 3.2), second half:
`Pi3.rowGF` counts the supports of the cylinders `0..7`, the signs and the digits by row value. -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The product over the units as a sum over the local data -/

/-- Every coordinate's hit is allowed by its status under cylinder `c` for coefficient `k`. -/
def okT (c k : ℕ) (τ : Fin 128 → Om) : Prop := ∀ x : Fin 128, okH (Pi3.status c k x.val) (τ x).1

/-- The number of hits. -/
def hitsT (τ : Fin 128 → Om) : ℕ := ∑ x, hN (τ x)

/-- The exponent: the row value plus 16 per hit. -/
def expT (τ : Fin 128 → Om) : ℕ :=
  ∑ u, hN (τ (xs u)) * e1 (τ (xs u)) +
    ∑ v, (hN (τ (xa v)) * eA (τ (xa v)) (τ (xb v)) + hN (τ (xb v)) * eB (τ (xa v)) (τ (xb v)))

/-- `1` if the hit pattern is allowed, else `0`. -/
def okN (c k : ℕ) (τ : Fin 128 → Om) : ℕ := if okT c k τ then 1 else 0

theorem okN_eq (c k : ℕ) (τ : Fin 128 → Om) :
    (∏ u, (if okH (Pi3.status c k (xs u).val) (τ (xs u)).1 then 1 else 0 : ℕ)) *
      ∏ v, (if okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
        okH (Pi3.status c k (xb v).val) (τ (xb v)).1 then 1 else 0 : ℕ) = okN c k τ := by
  unfold okN
  rw [prod_ite_zero, prod_ite_zero]
  simp only [prod_const_one, mem_univ, forall_const]
  have h := forall_units fun x => okH (Pi3.status c k x.val) (τ x).1
  by_cases hok : okT c k τ
  · obtain ⟨h1, h2, h3⟩ := h.mp hok
    have h23 : ∀ v, okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
        okH (Pi3.status c k (xb v).val) (τ (xb v)).1 := fun v => ⟨h2 v, h3 v⟩
    simp [hok, h1, h23]
  · rw [ite_eq_right hok]
    by_cases h1 : ∀ u, okH (Pi3.status c k (xs u).val) (τ (xs u)).1
    · have h23 : ¬ ∀ v, okH (Pi3.status c k (xa v).val) (τ (xa v)).1 ∧
          okH (Pi3.status c k (xb v).val) (τ (xb v)).1 := fun hc =>
        hok (h.mpr ⟨h1, fun v => (hc v).1, fun v => (hc v).2⟩)
      rw [ite_eq_right h23, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem gS_eq (st : ℕ) (ω : Om) : gS st ω =
    C (((if okH st ω.1 then 1 else 0 : ℕ) : ℕ[X])) * (X ^ hN ω * C (X ^ (hN ω * e1 ω))) := by
  unfold gS
  split_ifs <;> simp

theorem gP_eq (st st' : ℕ) (ω ω' : Om) : gP st st' ω ω' =
    C (((if okH st ω.1 ∧ okH st' ω'.1 then 1 else 0 : ℕ) : ℕ[X])) *
      (X ^ (hN ω + hN ω') * C (X ^ (hN ω * eA ω ω' + hN ω' * eB ω ω'))) := by
  unfold gP
  split_ifs <;> simp

/-- The term of the assignment `τ`: `z ^ hits * x ^ exponent` if the hit pattern is allowed. -/
def termY (c k : ℕ) (τ : Fin 128 → Om) : ℕ[X][X] :=
  C ((okN c k τ : ℕ) : ℕ[X]) * (X ^ hitsT τ * C (X ^ expT τ))

theorem W_eq (c k : ℕ) (τ : Fin 128 → Om) :
    (∏ u, gS (Pi3.status c k (xs u).val) (τ (xs u))) *
        ∏ v, gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) (τ (xa v)) (τ (xb v)) =
      termY c k τ := by
  unfold termY
  have hh : hitsT τ = ∑ u, hN (τ (xs u)) + ∑ v, (hN (τ (xa v)) + hN (τ (xb v))) := by
    rw [hitsT, sum_by_units, sum_add_distrib]
  simp only [gS_eq, gP_eq]
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, ← map_prod, ← map_prod, ← map_prod, ← map_prod, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod, ← okN_eq, hh, expT, pow_add, pow_add,
    Nat.cast_mul, map_mul, map_mul]
  ring

theorem prod_range_80 {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ u ∈ range 80, f u = (∏ u : Fin 32, f u.val) * ∏ v : Fin 48, f (32 + v.val) := by
  have h : range 80 = range (32 + 48) := rfl
  rw [h, prod_range_add, Fin.prod_univ_eq_prod_range f 32,
    Fin.prod_univ_eq_prod_range (fun v => f (32 + v)) 48]

theorem cylY_eq (c k : ℕ) :
    Pi3.cylY Pi3.cntU 16 c k 80 =
      ∑ τ : Fin 128 → Om, termY c k τ := by
  have hS : ∀ u : Fin 32, Pi3.ufacY Pi3.cntU 16 u.val (Pi3.status c k (Pi3.unitX1 u.val))
      (Pi3.status c k (Pi3.unitX2 u.val)) = ∑ ω, gS (Pi3.status c k (xs u).val) ω := fun u =>
    (sum_gS _ _ _ u.2).symm
  have hP : ∀ v : Fin 48, Pi3.ufacY Pi3.cntU 16 (32 + v.val)
      (Pi3.status c k (Pi3.unitX1 (32 + v.val))) (Pi3.status c k (Pi3.unitX2 (32 + v.val))) =
      ∑ ω, ∑ ω', gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) ω ω' := fun v =>
    (sum_gP _ _ _ (by omega)).symm
  unfold Pi3.cylY
  rw [prod_range_80, prod_congr rfl fun u _ => hS u, prod_congr rfl fun v _ => hP v]
  exact (sum_units (fun u ω => gS (Pi3.status c k (xs u).val) ω)
    (fun v ω ω' => gP (Pi3.status c k (xa v).val) (Pi3.status c k (xb v).val) ω ω')).symm.trans
    (sum_congr rfl fun τ _ => W_eq c k τ)

theorem coeff_fsum2 {ι : Type*} (s : Finset ι) (f : ι → ℕ[X][X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by simp

theorem coeff_term (o n e m : ℕ) :
    (C ((o : ℕ) : ℕ[X]) * (X ^ n * C (X ^ e)) : ℕ[X][X]).coeff m =
      if n = m then (o : ℕ[X]) * X ^ e else 0 := by
  have hm : (X : ℕ[X][X]) ^ n * C (X ^ e) = monomial n (X ^ e) := by
    rw [X_pow_mul_C, C_mul_X_pow_eq_monomial]
  rw [hm, coeff_C_mul]
  by_cases h : n = m
  · subst h
    simp
  · simp [coeff_monomial, h]

theorem term_ite (p : Prop) (n m e : ℕ) :
    (if n = m then (((if p then 1 else 0 : ℕ) : ℕ) : ℕ[X]) * X ^ e else 0) =
      if p ∧ n = m then X ^ e else 0 := by
  by_cases h : p <;> by_cases h2 : n = m <;> simp [h, h2]

theorem termY_coeff (c k : ℕ) (τ : Fin 128 → Om) :
    (termY c k τ).coeff 31 = if okT c k τ ∧ hitsT τ = 31 then X ^ expT τ else 0 :=
  (coeff_term _ _ _ _).trans (term_ite _ _ _ _)

theorem cylGF_eq (c k : ℕ) :
    Pi3.cylGF Pi3.cntU 16 c k =
      ∑ τ : Fin 128 → Om, if okT c k τ ∧ hitsT τ = 31 then X ^ expT τ else 0 := by
  have h1 : Pi3.cylGF Pi3.cntU 16 c k = (∑ τ : Fin 128 → Om, termY c k τ).coeff 31 :=
    congrArg (fun p : ℕ[X][X] => p.coeff 31) (cylY_eq c k)
  exact h1.trans ((coeff_fsum2 univ (termY c k) 31).trans
    (sum_congr rfl fun τ _ => termY_coeff c k τ))

end L3Row


/-! ## hr.md Lemma 3.2: `Pi3.rowGF` is the count over the supports of the colex cylinders `0..7`,
the signs and the digits, by row value -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows

/-! ### The packing map on the units -/

/-- The logical digit that physical coordinate `x` owns: the digit of a single, `a` for the
first coordinate of a pair and `b` for the second. -/
def lam (x : Fin 128) : Fin 128 :=
  ⟨if x.val / 16 = 0 then 4 * (x.val % 16)
    else if x.val / 16 < 4 then 4 * (x.val % 16) + x.val / 16
    else if x.val / 16 = 4 then 64 + 4 * (x.val % 16)
    else 64 + 4 * (x.val % 16) + x.val / 16 - 4, by split_ifs <;> omega⟩

theorem lam_bij : Function.Bijective lam := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, rfl⟩

theorem packN_xs (T : ℕ → ℤ) (u : Fin 32) : packN T (xs u).val = T (lam (xs u)).val := by
  fin_cases u <;> rfl

theorem packN_xa (T : ℕ → ℤ) (v : Fin 48) :
    packN T (xa v).val = T (lam (xa v)).val + T (lam (xb v)).val := by
  fin_cases v <;> rfl

theorem packN_xb (T : ℕ → ℤ) (v : Fin 48) :
    packN T (xb v).val = T (lam (xb v)).val - T (lam (xa v)).val := by
  fin_cases v <;> rfl

/-! ### The row value in physical coordinates -/

def sgnZ (b : Bool) : ℤ := if b then 1 else -1

/-- The signs of the mask from the signs of the physical coordinates. -/
def fsig (k : Fin 128) (σ : Fin 128 → Bool) (i : Fin 128) : Bool := σ (k - i) == decide (i ≤ k)

theorem fsig_bij (k : Fin 128) : Function.Bijective (fsig k) := by
  refine Finite.injective_iff_bijective.mp fun σ σ' h => funext fun x => ?_
  have h1 := congrFun h (k - x)
  simp only [fsig, sub_sub_cancel] at h1
  by_cases hd : k - x ≤ k <;> simpa [hd] using h1

theorem nega_fsig (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool) (s : Fin 128 → ℤ) :
    nega (maskOf A (fsig k σ)) s k = ∑ x, if k - x ∈ A then sgnZ (σ x) * s x else 0 := by
  unfold nega
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.subLeft_apply, maskOf, aligned, fsig, sub_sub_cancel, sgnZ]
  by_cases hA : k - x ∈ A <;> by_cases hd : k - x ≤ k <;> cases σ x <;> simp [hA, hd]

/-- The local data of the coordinates from hits, signs and logical digit codes. -/
def mkT (h σ : Fin 128 → Bool) (d : Fin 128 → Fin 16) (x : Fin 128) : Om := (h x, σ x, d (lam x))

theorem mkT_bij : Function.Bijective fun p : (Fin 128 → Bool) × (Fin 128 → Bool) ×
    (Fin 128 → Fin 16) => mkT p.1 p.2.1 p.2.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨h, σ, d⟩ ⟨h', σ', d'⟩ e
    have e1 : ∀ x, mkT h σ d x = mkT h' σ' d' x := fun x => congrFun e x
    simp only [mkT, Prod.mk.injEq] at e1
    refine Prod.ext (funext fun x => (e1 x).1) (Prod.ext (funext fun x => (e1 x).2.1)
      (funext fun j => ?_))
    obtain ⟨x, rfl⟩ := lam_bij.2 j
    exact (e1 x).2.2
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow]

/-- Row value plus 16 per hit, in physical coordinates. -/
theorem expT_mkT (h σ : Fin 128 → Bool) (d : Fin 128 → Fin 16) :
    (expT (mkT h σ d) : ℤ) = ∑ x, if h x then
      16 + sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0 := by
  have hp : ∀ x : Fin 128, pack128.pack (fun j => ((d j).val : ℤ) - 8) x =
      packN (ext fun j => ((d j).val : ℤ) - 8) x.val := fun _ => rfl
  simp only [hp]
  rw [sum_by_units, expT]
  push_cast
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    rw [packN_xs, ext_val]
    have hd := (d (lam (xs u))).isLt
    simp only [mkT, hN, e1, sgnZ]
    by_cases hh : h (xs u) = true <;> by_cases hs : σ (xs u) = true <;> simp [hh, hs] <;> omega
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [packN_xa, packN_xb, ext_val, ext_val]
    have hd := (d (lam (xa v))).isLt
    have hd' := (d (lam (xb v))).isLt
    simp only [mkT, hN, eA, eB, sgnZ]
    by_cases hh : h (xa v) = true <;> by_cases hs : σ (xa v) = true <;>
      by_cases hh' : h (xb v) = true <;> by_cases hs' : σ (xb v) = true <;>
      simp [hh, hs, hh', hs'] <;> omega

/-- The hits of the support `A` for coefficient `k`: coordinate `x` is hit by index `k - x`. -/
def hOf (k : Fin 128) (A : Finset (Fin 128)) (x : Fin 128) : Bool := decide (k - x ∈ A)

theorem hOf_bij (k : Fin 128) : Function.Bijective (hOf k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun A A' h => Finset.ext fun i => ?_, by simp⟩
  have h1 := congrFun h (k - i)
  simp only [hOf, sub_sub_cancel, decide_eq_decide] at h1
  exact h1

theorem sum_hOf {M : Type*} [AddCommMonoid M] (k : Fin 128) (A : Finset (Fin 128))
    (f : Fin 128 → M) : ∑ x, (if hOf k A x then f x else 0) = ∑ i ∈ A, f (k - i) := by
  rw [← Equiv.sum_comp (Equiv.subLeft k), ← sum_filter]
  simp only [hOf, Equiv.subLeft_apply, sub_sub_cancel, decide_eq_true_eq, filter_mem_eq_inter,
    univ_inter]

theorem hitsT_mkT (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : hitsT (mkT (hOf k A) σ d) = #A := by
  have h := sum_hOf k A fun _ => (1 : ℕ)
  rw [sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact sum_congr rfl fun x _ => rfl

/-- The exponent of a row value: the value plus 496. -/
def vexp (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool) (d : Fin 128 → Fin 16) : ℕ :=
  (nega (maskOf A e) (pack128.pack fun j => ((d j).val : ℤ) - 8) k + 496).toNat

theorem expT_eq_vexp (k : Fin 128) (A : Finset (Fin 128)) (hA : #A = 31) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : expT (mkT (hOf k A) σ d) = vexp k A (fsig k σ) d := by
  have h1 := expT_mkT (hOf k A) σ d
  have h2 : ∀ x, (if hOf k A x then
      16 + sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0) =
      (if hOf k A x then (16 : ℤ) else 0) +
        (if k - x ∈ A then sgnZ (σ x) * pack128.pack (fun j => ((d j).val : ℤ) - 8) x else 0) := by
    intro x
    by_cases hx : k - x ∈ A <;> simp [hOf, hx]
  have h16 : (#A • (16 : ℤ)) = 496 := by rw [hA]; rfl
  rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, ← nega_fsig, sum_hOf, sum_const, h16] at h1
  unfold vexp
  omega

/-! ### The cylinders -/

/-- Cylinder `c` of `Pi3`. -/
def cylN (c : ℕ) : Cyl := ⟨Pi3.cylFixed c, Pi3.cylA c, 31 - c⟩

theorem cylN_eq : (List.range 8).map cylN = cyls.take 8 := rfl

theorem cylN_card : ∀ c : Fin 8, #(cylN c.val).fixed = c.val := by decide +kernel

theorem cylN_ge : ∀ c : Fin 8, ∀ f ∈ Pi3.cylFixed c.val, Pi3.cylA c.val ≤ f := by decide +kernel

theorem mem_fixed (c : ℕ) (i : Fin 128) : i ∈ (cylN c).fixed ↔ i.val ∈ Pi3.cylFixed c := by
  unfold Cyl.fixed cylN
  rw [mem_filter]
  simp

theorem mem_free (c : ℕ) (i : Fin 128) : i ∈ (cylN c).free ↔ i.val < Pi3.cylA c := by
  unfold Cyl.free cylN
  rw [mem_filter]
  simp

theorem cyl_disj (c : Fin 8) {i : Fin 128} (hi : i ∈ (cylN c.val).fixed)
    (hi' : i ∈ (cylN c.val).free) : False := by
  rw [mem_fixed] at hi
  rw [mem_free] at hi'
  have := cylN_ge c i.val hi
  omega

theorem status_eq (c : ℕ) (k x : Fin 128) : Pi3.status c k.val x.val =
    if k - x ∈ (cylN c).fixed then 2 else if k - x ∈ (cylN c).free then 1 else 0 := by
  have hv : (k - x).val = (k.val + 128 - x.val) % 128 := by
    rw [Fin.val_sub]
    have := k.isLt
    have := x.isLt
    omega
  simp only [Pi3.status, mem_fixed, mem_free, hv]

theorem okT_iff (c : Fin 8) (k : Fin 128) (A : Finset (Fin 128)) (σ : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) :
    (okT c.val k.val (mkT (hOf k A) σ d) ∧ hitsT (mkT (hOf k A) σ d) = 31) ↔
      ∃ B ∈ (cylN c.val).free.powersetCard (cylN c.val).kk, (cylN c.val).fixed ∪ B = A := by
  have hdis : Disjoint (cylN c.val).fixed (cylN c.val).free := by
    rw [disjoint_left]
    exact fun i hi hi' => cyl_disj c hi hi'
  have hok : okT c.val k.val (mkT (hOf k A) σ d) ↔
      (cylN c.val).fixed ⊆ A ∧ A ⊆ (cylN c.val).fixed ∪ (cylN c.val).free := by
    unfold okT
    simp only [status_eq, mkT, okH, hOf, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_contra hn
        have := (h (k - i)).2
        simp only [sub_sub_cancel] at this
        exact this hn (by simp [hi])
      · have := (h (k - i)).1
        simp only [sub_sub_cancel] at this
        have h3 := this hi
        rw [mem_union]
        by_contra hn
        push Not at hn
        simp [hn.1, hn.2] at h3
    · rintro ⟨h1, h2⟩ x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases mem_union.mp (h2 hx) with h3 | h3
        · simp [h3]
        · by_cases h4 : k - x ∈ (cylN c.val).fixed <;> simp [h3, h4]
      · have h3 : k - x ∉ (cylN c.val).fixed := fun h3 => hx (h1 h3)
        by_cases h4 : k - x ∈ (cylN c.val).free <;> simp [h3, h4]
  rw [hok, hitsT_mkT]
  have hc := c.isLt
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨A \ (cylN c.val).fixed, mem_powersetCard.mpr ⟨fun i hi => ?_, ?_⟩,
      union_sdiff_of_subset h1⟩
    · rw [mem_sdiff] at hi
      rcases mem_union.mp (h2 hi.1) with h4 | h4
      · exact absurd h4 hi.2
      · exact h4
    · rw [card_sdiff_of_subset h1, h3, cylN_card]
      rfl
  · rintro ⟨B, hB, rfl⟩
    rw [mem_powersetCard] at hB
    refine ⟨⟨subset_union_left, union_subset_union_right hB.1⟩, ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hB.1), cylN_card, hB.2]
    show c.val + (31 - c.val) = 31
    omega

/-- **hr.md Lemma 3.2, the count.** The coefficient of `X^n` in `Pi3.rowGF` is the number of
supports in the colex cylinders `0..7`, sign patterns and digit vectors of a uniform-digit row
whose value at coefficient `k` is `n - 496`. -/
theorem rowGF_count (k : Fin 128) :
    Pi3.rowGF Pi3.cntU 16 k.val = ∑ c ∈ range 8,
      ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
        ∑ d : Fin 128 → Fin 16, X ^ vexp k ((cylN c).fixed ∪ B) e d := by
  unfold Pi3.rowGF
  refine sum_congr rfl fun c hc => ?_
  have hc8 : c < 8 := mem_range.mp hc
  rw [cylGF_eq, ← mkT_bij.sum_comp, Fintype.sum_prod_type, ← (hOf_bij k).sum_comp]
  have hinj : Set.InjOn (fun B => (cylN c).fixed ∪ B)
      ((cylN c).free.powersetCard (cylN c).kk : Set (Finset (Fin 128))) := by
    intro B hB B' hB' h
    have hdis : ∀ B ∈ (cylN c).free.powersetCard (cylN c).kk, Disjoint (cylN c).fixed B := by
      intro B hB
      rw [disjoint_left]
      exact fun i hi hi' => cyl_disj ⟨c, hc8⟩ hi ((mem_powersetCard.mp hB).1 hi')
    have e1 := (hdis B hB).sdiff_eq_right
    have e2 := (hdis B' hB').sdiff_eq_right
    have e3 := congrArg (· \ (cylN c).fixed) h
    simp only [union_sdiff_left] at e3
    rw [← e1, ← e2]
    exact e3
  refine Eq.trans ?_ (sum_image (f := fun A => ∑ e : Fin 128 → Bool, ∑ d : Fin 128 → Fin 16,
    (X : ℕ[X]) ^ vexp k A e d) hinj)
  have hfil : ((cylN c).free.powersetCard (cylN c).kk).image (fun B => (cylN c).fixed ∪ B) =
      univ.filter fun A : Finset (Fin 128) => ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk,
        (cylN c).fixed ∪ B = A := by
    ext A
    simp only [mem_image, mem_filter, mem_univ, true_and]
  rw [hfil, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  by_cases hA : ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk, (cylN c).fixed ∪ B = A
  · have hcard : #A = 31 := by
      have := (okT_iff ⟨c, hc8⟩ k A (fun _ => true) fun _ => 0).mpr hA
      rw [hitsT_mkT] at this
      exact this.2
    rw [ite_eq_left hA]
    refine Eq.trans ?_ ((fsig_bij k).sum_comp fun e => ∑ d : Fin 128 → Fin 16,
      (X : ℕ[X]) ^ vexp k A e d)
    refine sum_congr rfl fun σ _ => sum_congr rfl fun d _ => ?_
    rw [ite_eq_left ((okT_iff ⟨c, hc8⟩ k A σ d).mpr hA), expT_eq_vexp k A hcard]
  · rw [ite_eq_right hA]
    refine sum_eq_zero fun σ _ => sum_eq_zero fun d _ => ?_
    exact ite_eq_right fun h => hA ((okT_iff ⟨c, hc8⟩ k A σ d).mp h)

end L3Row


/-! ## The colex mask law on the cylinders `0..7`, the late cylinders, and the range of a row -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset.C1 ColexLaw

/-- The support of a mask. -/
def suppM (m : Fin 128 → ℤ) : Finset (Fin 128) := univ.filter fun i => m i ≠ 0

theorem suppM_maskOf (A : Finset (Fin 128)) (e : Fin 128 → Bool) : suppM (maskOf A e) = A := by
  ext i
  unfold suppM
  rw [mem_filter]
  by_cases hi : i ∈ A <;> by_cases he : e i = true <;> simp [maskOf, hi, he]

/-- The support lies in one of the colex cylinders `0..7`. -/
def earlyS (A : Finset (Fin 128)) : Prop :=
  ∃ c ∈ range 8, ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk, (cylN c).fixed ∪ B = A

/-- The mask's support lies in one of the colex cylinders `0..7`. -/
def earlyM (m : Fin 128 → ℤ) : Prop := earlyS (suppM m)

theorem earlyS_card {A : Finset (Fin 128)} (h : earlyS A) : #A = 31 := by
  obtain ⟨c, hc, hB⟩ := h
  have hc8 : c < 8 := mem_range.mp hc
  have := (okT_iff ⟨c, hc8⟩ 0 A (fun _ => true) fun _ => 0).mpr hB
  rw [hitsT_mkT] at this
  exact this.2

/-- The law of `mask31` on a uniform 129-bit candidate, as a sum over the first `2^98` colex
ranks and the sign patterns. -/
theorem mask31_sum (F : (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin (2 ^ 129), F (mask31 c.val) =
      (∑ r ∈ range (2 ^ 98), ∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e)) / 2 ^ 97 := by
  have h := mask31_law F
  unfold maskE at h
  rw [← colex_first_ranks_suppE, ← sum_div, div_eq_iff (by positivity)] at h
  rw [h]
  have e1 : (2 : ℝ) ^ 129 = 2 ^ 32 * 2 ^ 97 := by rw [← pow_add]
  have e2 : (2 : ℝ) ^ 128 = 2 ^ 31 * 2 ^ 97 := by rw [← pow_add]
  have e3 : (2 : ℝ) ^ 98 = 2 * 2 ^ 97 := by rw [← pow_succ']
  rw [e1, e2, e3]
  generalize (2 : ℝ) ^ 97 = a
  have ha : a ≠ 0 ∨ a = 0 := (em _).symm
  rcases ha with ha | ha
  · field_simp
  · subst ha
    simp

theorem sum_image_le' {α β : Type*} [DecidableEq β] (T : Finset α) (g : α → β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ T.image g, f b ≤ ∑ t ∈ T, f (g t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [sum_insert hmem]
      linarith

/-- **The mask law on the cylinders `0..7`.** For a nonnegative function of the mask, the sum over
the candidates whose support is in the cylinders `0..7` is at most the sum over those cylinders'
supports and all sign patterns, over `2^97`. -/
theorem early_mask_sum (H : (Fin 128 → ℤ) → ℝ) (hH : ∀ m, 0 ≤ H m) :
    ∑ c : Fin (2 ^ 129), (if earlyM (mask31 c.val) then H (mask31 c.val) else 0) ≤
      (∑ c ∈ range 8, ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
        H (maskOf ((cylN c).fixed ∪ B) e)) / 2 ^ 97 := by
  rw [mask31_sum fun m => if earlyM m then H m else 0]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let G₀ : Finset (Fin 128) → ℝ := fun A => ∑ e : Fin 128 → Bool, H (maskOf A e)
  have hG₀ : ∀ A, 0 ≤ G₀ A := fun A => sum_nonneg fun e _ => hH _
  let T : Finset (Σ _ : ℕ, Finset (Fin 128)) :=
    (range 8).sigma fun c => (cylN c).free.powersetCard (cylN c).kk
  let g : (Σ _ : ℕ, Finset (Fin 128)) → Finset (Fin 128) := fun t => (cylN t.1).fixed ∪ t.2
  have h1 : ∀ r ∈ range (2 ^ 98), (∑ e : Fin 128 → Bool,
      if earlyM (maskOf (colexSet 128 31 r) e) then H (maskOf (colexSet 128 31 r) e) else 0) =
      if earlyS (colexSet 128 31 r) then G₀ (colexSet 128 31 r) else 0 := by
    intro r _
    simp only [earlyM, suppM_maskOf]
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl h1, ← sum_filter]
  have hinj : Set.InjOn (colexSet 128 31)
      ((range (2 ^ 98)).filter fun r => earlyS (colexSet 128 31 r) : Set ℕ) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    exact colexSet_injOn_first (mem_range.mp ha.1) (mem_range.mp hb.1) hab
  rw [← sum_image (f := G₀) hinj]
  have hsub : ((range (2 ^ 98)).filter fun r => earlyS (colexSet 128 31 r)).image
      (colexSet 128 31) ⊆ T.image g := by
    intro A hA
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hA
    obtain ⟨c, hc, B, hB, hcB⟩ := (mem_filter.mp hr).2
    exact mem_image.mpr ⟨⟨c, B⟩, mem_sigma.mpr ⟨hc, hB⟩, hcB⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => hG₀ A).trans ?_
  refine (sum_image_le' T g G₀ hG₀).trans_eq ?_
  exact sum_sigma (range 8) (fun c => (cylN c).free.powersetCard (cylN c).kk) fun t => G₀ (g t)

/-! ### The late cylinders -/

theorem late_count : ((cyls.drop 8).map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum =
    Pi3.lateW := by decide +kernel

/-- A uniform 129-bit candidate has its support outside the cylinders `0..7` with probability at
most `lateW / 2^98`. -/
theorem late_mask :
    ∑ c : Fin (2 ^ 129), (if earlyM (mask31 c.val) then (0 : ℝ) else 1) ≤
      2 ^ 31 * (Pi3.lateW : ℝ) := by
  rw [mask31_sum fun m => if earlyM m then 0 else 1]
  have h1 : ∀ r ∈ range (2 ^ 98), (∑ e : Fin 128 → Bool,
      if earlyM (maskOf (colexSet 128 31 r) e) then (0 : ℝ) else 1) =
      2 ^ 128 * if earlyS (colexSet 128 31 r) then 0 else 1 := by
    intro r _
    simp only [earlyM, suppM_maskOf]
    by_cases he : earlyS (colexSet 128 31 r)
    · simp [he]
    · simp only [he, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
  rw [sum_congr rfl h1, ← mul_sum,
    colex_first_ranks fun A => if earlyS A then (0 : ℝ) else 1]
  have hsplit : cyls = (List.range 8).map cylN ++ cyls.drop 8 := by
    rw [cylN_eq, List.take_append_drop]
  have h2 : (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk,
      if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum ≤ (Pi3.lateW : ℝ) := by
    have hlate : ((cyls.drop 8).map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum ≤
        ((cyls.drop 8).map fun c => ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ)).sum := by
      refine List.sum_le_sum fun c hc => ?_
      have hc' : c ∈ cyls := List.mem_of_mem_drop hc
      refine (sum_le_sum fun A _ => (by split_ifs <;> norm_num :
        (if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1) ≤ 1)).trans_eq ?_
      rw [sum_const, card_powersetCard, card_free c hc', nsmul_eq_mul, mul_one,
        Nat.choose_eq_descFactorial_div_factorial]
    have hearly : (((List.range 8).map cylN).map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      refine sum_eq_zero fun A hA => ?_
      have : earlyS ((cylN c).fixed ∪ A) := ⟨c, mem_range.mpr (List.mem_range.mp hc), A, hA, rfl⟩
      simp only [this, ↓reduceIte]
    have hcast : ((cyls.drop 8).map fun c => ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ)).sum =
        (Pi3.lateW : ℝ) := by
      rw [← late_count, Nat.cast_list_sum, List.map_map]
      rfl
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.sum_append, hearly, zero_add]
    exact hlate.trans_eq hcast
  have e : (2 : ℝ) ^ 128 = 2 ^ 31 * 2 ^ 97 := by rw [← pow_add]
  rw [e, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The range of a row value -/

/-- The value of a row at coefficient `k`: mask times packed cell. -/
def rv (k : Fin 128) (m l : Fin 128 → ℤ) : ℤ := nega m (pack128.pack l) k

theorem abs_aligned (s : Fin 128 → ℤ) (k i : Fin 128) : |aligned s k i| = |s (k - i)| := by
  unfold aligned
  split_ifs
  · rfl
  · exact abs_neg _

/-- A row with a mask of entries `0, ±1` on a support of 31 positions and digits in `[-8, 7]` has
value in `[-496, 496]`. -/
theorem rv_abs_le (k : Fin 128) (m l : Fin 128 → ℤ) (hm : ∀ i, |m i| ≤ 1) (hs : #(suppM m) = 31)
    (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) : |rv k m l| ≤ 496 := by
  unfold rv nega
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i, |m i * aligned (pack128.pack l) k i| ≤ if i ∈ suppM m then 16 else 0 := by
    intro i
    rw [abs_mul, abs_aligned]
    have hb : |pack128.pack l (k - i)| ≤ 16 := by
      have := pack128.bound l hl (k - i)
      exact abs_le_of_sq_le_sq (by simpa using this) (by norm_num)
    by_cases hi : i ∈ suppM m
    · simp only [hi, ↓reduceIte]
      calc |m i| * |pack128.pack l (k - i)| ≤ 1 * 16 :=
            mul_le_mul (hm i) hb (abs_nonneg _) (by norm_num)
        _ = 16 := by norm_num
    · simp only [hi, ↓reduceIte]
      have : m i = 0 := by
        unfold suppM at hi
        rw [mem_filter] at hi
        by_contra hne
        exact hi ⟨mem_univ _, hne⟩
      rw [this]
      simp
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hs]
  rfl

theorem maskOf_abs (A : Finset (Fin 128)) (e : Fin 128 → Bool) (i : Fin 128) :
    |maskOf A e i| ≤ 1 := by
  unfold maskOf
  split_ifs <;> simp

theorem mask31_abs (c : ℕ) (i : Fin 128) : |mask31 c i| ≤ 1 := by
  unfold mask31 signedMask
  split_ifs <;> simp

/-- The exponent of a row value: the value plus 496. -/
def ex (v : ℤ) : ℕ := (v + 496).toNat

theorem ex_eq_vexp (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : ex (rv k (maskOf A e) fun j => ((d j).val : ℤ) - 8) = vexp k A e d :=
  rfl

end L3Row


/-! ## The law of one offset row on the cylinders `0..7`: uniform digits, low digits of `y_2`,
field digits (field-digit domination) -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset.C1 ColexLaw OffsetDigit

/-- The uniform-digit row law on the cylinders `0..7`, with real coefficients. -/
def rowU (k : Fin 128) : ℝ[X] := (Pi3.rowGF Pi3.cntU 16 k.val).map (Nat.castRingHom ℝ)

/-- The rounded-up row law of `Pi3Rows.lean`, with real coefficients. -/
def rowPR (k : Fin 128) : ℝ[X] := (Pi3.rowP k.val).map (Nat.castRingHom ℝ)

/-- The cell of digit codes `d`: digit `d j - 8`. -/
def cellU (d : Fin 128 → Fin 16) (j : Fin 128) : ℤ := ((d j).val : ℤ) - 8

theorem cellU_mem (d : Fin 128 → Fin 16) (j : Fin 128) : -8 ≤ cellU d j ∧ cellU d j ≤ 7 := by
  have := (d j).isLt
  unfold cellU
  constructor <;> omega

theorem coeff_ite_pow (c : Prop) (m n : ℕ) :
    (if c then (X : ℝ[X]) ^ m else 0).coeff n = if c ∧ m = n then 1 else 0 := by
  by_cases hc : c <;> by_cases hm : m = n <;> simp [hc, hm, coeff_X_pow, eq_comm]

/-- The real value of a coefficient of a polynomial with natural coefficients. -/
def cz (p : ℕ[X]) (n : ℕ) : ℝ := ((p.coeff n : ℕ) : ℝ)

theorem cz_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ[X]) (n : ℕ) :
    cz (∑ i ∈ s, f i) n = ∑ i ∈ s, cz (f i) n := by simp [cz]

theorem cz_X (m n : ℕ) : cz ((X : ℕ[X]) ^ m) n = if m = n then 1 else 0 := by
  by_cases h : m = n <;> simp [cz, coeff_X_pow, h, eq_comm]

theorem natmap_coeff (p : ℕ[X]) (n : ℕ) : (p.map (Nat.castRingHom ℝ)).coeff n = cz p n := by
  simp [cz]

theorem rowU_coeff (k : Fin 128) (n : ℕ) : (rowU k).coeff n =
    ∑ c ∈ range 8, ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
      ∑ d : Fin 128 → Fin 16,
        if ex (rv k (maskOf ((cylN c).fixed ∪ B) e) (cellU d)) = n then (1 : ℝ) else 0 := by
  unfold rowU
  rw [natmap_coeff, rowGF_count, cz_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [cz_X]
  rfl

theorem rowU_coeff_high (k : Fin 128) {n : ℕ} (hn : 993 ≤ n) : (rowU k).coeff n = 0 := by
  rw [rowU_coeff]
  refine sum_eq_zero fun c hc => sum_eq_zero fun B hB => sum_eq_zero fun e _ =>
    sum_eq_zero fun d _ => ?_
  have hcard : #(suppM (maskOf ((cylN c).fixed ∪ B) e)) = 31 := by
    rw [suppM_maskOf]
    exact earlyS_card ⟨c, hc, B, hB, rfl⟩
  have h := rv_abs_le k _ (cellU d) (maskOf_abs _ e) hcard (cellU_mem d)
  rw [abs_le] at h
  have hne : ex (rv k (maskOf ((cylN c).fixed ∪ B) e) (cellU d)) ≠ n := by
    unfold ex
    omega
  simp only [hne, ↓reduceIte]

theorem cle_of_window (c : ℝ) (hc : 0 ≤ c) (U : ℝ[X]) (p : ℕ[X])
    (h1 : ∀ n, n < 1024 → U.coeff n ≤ c * cz p n) (h2 : ∀ n, 993 ≤ n → U.coeff n = 0) :
    CLE U (c • p.map (Nat.castRingHom ℝ)) := by
  intro n
  rw [coeff_smul_r, natmap_coeff]
  by_cases hn : n < 1024
  · exact h1 n hn
  · rw [h2 n (by omega)]
    exact mul_nonneg hc (Nat.cast_nonneg _)

/-- `rowU ≤ 2^678 rowPR` coefficientwise. -/
theorem rowU_le (K : Pi3.Pi3Kernel) (k : Fin 128) : CLE (rowU k) ((2 : ℝ) ^ 678 • rowPR k) := by
  refine cle_of_window _ (pow_nonneg zero_le_two _) _ _ (fun n hn => ?_)
    fun n hn => rowU_coeff_high k hn
  have h := K.rowGF_le_rowP k.val n hn
  unfold rowU
  rw [natmap_coeff]
  have h3 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  exact h3

/-! ### A row with any digit source -/

/-- The monomial `X^m`. -/
def mono (m : ℕ) : ℝ[X] := X ^ m

theorem coeff_mono (m n : ℕ) : (mono m).coeff n = if m = n then 1 else 0 := by
  by_cases h : m = n <;> simp [mono, coeff_X_pow, h, eq_comm]

/-- A coefficient of a real polynomial. -/
def cf (P : ℝ[X]) (n : ℕ) : ℝ := P.coeff n

theorem cf_eq (P : ℝ[X]) (n : ℕ) : P.coeff n = cf P n := rfl

theorem cf_sum_ite_mono {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (m : ι → ℕ) (n : ℕ) : cf (∑ i ∈ s, if P i then mono (m i) else 0) n =
      ∑ i ∈ s, if P i then (if m i = n then (1 : ℝ) else 0) else 0 := by
  unfold cf
  rw [coeff_fsum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · simp only [h, ↓reduceIte, coeff_mono]
  · simp only [h, ↓reduceIte, coeff_zero]

/-- The law of one row on the cylinders `0..7`: the sum over the candidates with an early support
and the digit sources `δ` of `X^(value + 496)`. -/
def rowPoly {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) : ℝ[X] :=
  ∑ p : Fin (2 ^ 129) × D,
    if earlyM (mask31 p.1.val) then mono (ex (rv k (mask31 p.1.val) (cell p.2))) else 0

theorem rowPoly_coeff {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) (n : ℕ) :
    (rowPoly k cell).coeff n = ∑ c : Fin (2 ^ 129), if earlyM (mask31 c.val) then
      ∑ δ : D, (if ex (rv k (mask31 c.val) (cell δ)) = n then (1 : ℝ) else 0) else 0 := by
  rw [cf_eq]
  unfold rowPoly
  rw [cf_sum_ite_mono, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  by_cases he : earlyM (mask31 c.val)
  · simp only [he, ↓reduceIte]
  · simp only [he, ↓reduceIte, sum_const_zero]

theorem rowPoly_le {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) (κ : ℝ)
    (h : ∀ (A : Finset (Fin 128)) (e : Fin 128 → Bool) (n : ℕ), #A = 31 →
      (∑ δ : D, if ex (rv k (maskOf A e) (cell δ)) = n then (1 : ℝ) else 0) ≤
        κ * ∑ d : Fin 128 → Fin 16, if ex (rv k (maskOf A e) (cellU d)) = n then (1 : ℝ) else 0) :
    CLE (rowPoly k cell) ((κ / 2 ^ 97) • rowU k) := by
  intro n
  rw [coeff_smul_r, rowU_coeff, rowPoly_coeff]
  refine (early_mask_sum (fun m => ∑ δ : D, if ex (rv k m (cell δ)) = n then (1 : ℝ) else 0)
    fun m => sum_nonneg fun δ _ => by split_ifs <;> norm_num).trans ?_
  rw [div_mul_eq_mul_div, mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  refine sum_le_sum fun B hB => ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => h _ e n (earlyS_card ⟨c, hc, B, hB, rfl⟩)

/-! ### Digit sources given by codes -/

/-- If every code value has exactly `M` preimages in each coordinate, the code vector of a uniform
source is uniform. -/
theorem sum_codes_eq {ι α δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype δ]
    (ψ : ι → α → δ) (M : ℕ) (hM : ∀ i e, #(univ.filter fun a => ψ i a = e) = M)
    (F : (ι → δ) → ℝ) :
    ∑ v : ι → α, F (fun i => ψ i (v i)) = (M : ℝ) ^ Fintype.card ι * ∑ d : ι → δ, F d := by
  rw [← sum_fiberwise (s := univ) (g := fun v : ι → α => fun i => ψ i (v i)), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hfib : (univ.filter fun v : ι → α => (fun i => ψ i (v i)) = d) =
      Fintype.piFinset fun i => univ.filter fun a => ψ i a = d i := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, hfib,
    Fintype.card_piFinset, nsmul_eq_mul]
  simp only [hM, prod_const, card_univ]
  push_cast
  rfl

/-- The code of low digit `δ` (0 or 1) of `y_2 = z + u - 136`: the digit is the code minus 8. -/
def lowCode (δ : Fin 2) (z : ℤ) (u : Fin 256) : Fin 16 :=
  if δ = 0 then ⟨(lowPart z u).val % 16, Nat.mod_lt _ (by norm_num)⟩
  else ⟨(lowPart z u).val / 16, by have := (lowPart z u).isLt; omega⟩

theorem card_low0 : ∀ e : Fin 16, #(univ.filter fun w : Fin 256 =>
    (⟨w.val % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = e) = 16 := by decide +kernel

theorem card_low1 : ∀ e : Fin 16, #(univ.filter fun w : Fin 256 =>
    (⟨w.val / 16, by have := w.isLt; omega⟩ : Fin 16) = e) = 16 := by decide +kernel

theorem lowCode_card (δ : Fin 2) (z : ℤ) (e : Fin 16) :
    #(univ.filter fun u : Fin 256 => lowCode δ z u = e) = 16 := by
  by_cases hδ : δ = 0
  · refine Eq.trans (Finset.card_bijective (lowPart z) (lowPart_bijective z) fun u => ?_)
      (card_low0 e)
    simp [lowCode, hδ]
  · refine Eq.trans (Finset.card_bijective (lowPart z) (lowPart_bijective z) fun u => ?_)
      (card_low1 e)
    simp [lowCode, hδ]

/-- The cell of low digits `δ` of the response coefficients `z j + u j - 136`. -/
def lowCell (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) : Fin 128 → ℤ :=
  cellU fun j => lowCode δ (z j) (u j)

theorem lowRow_le (k : Fin 128) (δ : Fin 2) (z : Fin 128 → ℤ) :
    CLE (rowPoly k (lowCell δ z)) (((16 : ℝ) ^ 128 / 2 ^ 97) • rowU k) := by
  refine rowPoly_le k _ _ fun A e n _ => le_of_eq ?_
  have h := sum_codes_eq (fun j : Fin 128 => lowCode δ (z j)) 16
    (fun j e => by convert lowCode_card δ (z j) e)
    fun d => if ex (rv k (maskOf A e) (cellU d)) = n then (1 : ℝ) else 0
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- The code of base-16 digit `i` of a field element. -/
def fCode (i : Fin 8) (v : Zq) : Fin 16 :=
  ⟨(digit 16 8 (fieldRep 16 8 v) i.val + 8).toNat, by
    have := FieldDigits.digit16_mem v i
    omega⟩

/-- The cell of digits `i` of 128 field elements. -/
def fCell (i : Fin 8) (v : Fin 128 → Zq) (j : Fin 128) : ℤ := digit 16 8 (fieldRep 16 8 (v j)) i.val

theorem fCell_eq (i : Fin 8) (v : Fin 128 → Zq) : fCell i v = cellU fun j => fCode i (v j) := by
  funext j
  have := FieldDigits.digit16_mem (v j) i
  simp only [fCell, cellU, fCode]
  omega

theorem law16_le : ∀ i : Fin 8, ∀ e : Fin 16,
    (FieldDigits.law16.getD i.val []).getD e.val 0 ≤ 2 ^ 28 := by decide +kernel

/-- Each value of a base-16 field digit is taken by at most `2^28` field elements. -/
theorem fCode_card (i : Fin 8) (e : Fin 16) : #(univ.filter fun v : Zq => fCode i v = e) ≤ 2 ^ 28 := by
  have h := FieldDigits.marginal16 i e
  have h2 := law16_le i e
  have h3 : (univ.filter fun v : Zq => fCode i v = e) =
      univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i.val = ((e : ℕ) : ℤ) - 8 := by
    ext v
    have := FieldDigits.digit16_mem v i
    simp only [mem_filter, mem_univ, true_and, fCode, Fin.ext_iff]
    omega
  rw [h3]
  have h4 : (#(univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i.val = ((e : ℕ) : ℤ) - 8) : ℤ)
      ≤ 2 ^ 28 := h ▸ h2
  exact_mod_cast h4

/-- The logical digits that the hit coordinates of the support `A` read at coefficient `k`. -/
def readS (k : Fin 128) (A : Finset (Fin 128)) : Finset (Fin 128) :=
  A.biUnion fun i => univ.filter fun a => pc a (k - i) ≠ 0

theorem pc_col_card : ∀ p : Fin 128, #(univ.filter fun a : Fin 128 => pc a p ≠ 0) ≤ 2 := by
  decide +kernel

theorem readS_card (k : Fin 128) (A : Finset (Fin 128)) (hA : #A = 31) : #(readS k A) ≤ 62 := by
  refine (card_biUnion_le_card_mul _ _ 2 fun i _ => pc_col_card (k - i)).trans ?_
  rw [hA]

theorem rv_congr (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool) (l l' : Fin 128 → ℤ)
    (h : ∀ a ∈ readS k A, l a = l' a) : rv k (maskOf A e) l = rv k (maskOf A e) l' := by
  unfold rv nega
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · have hp : pack128.pack l (k - i) = pack128.pack l' (k - i) := by
      rw [pack128_pack, pack128_pack, pack_eq, pack_eq]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : pc a (k - i) = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [h a (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)]
    unfold aligned
    rw [hp]
  · simp [maskOf, hi]

/-- `q = 2^32 - 99` as a real number. -/
def qR : ℝ := 4294967197

/-- **Field-digit domination.** A row of field digits has law at most `(2^32 / q)^62` times the
uniform-digit row, coefficientwise, after normalisation. -/
theorem fRow_le (k : Fin 128) (i : Fin 8) :
    CLE (rowPoly k (fCell i)) (((qR / 16) ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 97) • rowU k) := by
  refine rowPoly_le k _ _ fun A e n hA => ?_
  let F : (Fin 128 → Fin 16) → ℝ := fun d => if ex (rv k (maskOf A e) (cellU d)) = n then 1 else 0
  have hF : ∀ d, 0 ≤ F d := fun d => by
    simp only [F]
    split_ifs <;> norm_num
  have hR : ∀ d d' : Fin 128 → Fin 16, (∀ a ∈ readS k A, d a = d' a) → F d = F d' := by
    intro d d' hdd
    simp only [F]
    rw [rv_congr k A e (cellU d) (cellU d') fun a ha => by unfold cellU; rw [hdd a ha]]
  have h := dom_sum (ι := Fin 128) (fCode i) (2 ^ 28)
    (fun e => by convert fCode_card i e) F hF (readS k A) hR
  have hr := readS_card k A hA
  rw [Fintype.card_fin, Fintype.card_fin, ZMod.card] at h
  simp only [fCell_eq]
  set r := #(readS k A) with hr'
  set S := ∑ d : Fin 128 → Fin 16, F d with hS
  have hS0 : 0 ≤ S := sum_nonneg fun d _ => hF d
  set T := ∑ v : Fin 128 → Zq, F fun j => fCode i (v j) with hT
  have hq : ((q : ℕ) : ℝ) = qR := by norm_num [q, qR]
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have h28 : (((2 ^ 28 : ℕ) : ℕ) : ℝ) = 2 ^ 28 := by norm_num
  rw [hq, h16, h28] at h
  have hqpos : (0 : ℝ) < qR := by norm_num [qR]
  have hρ : (1 : ℝ) ≤ 2 ^ 32 / qR := by
    rw [le_div_iff₀ hqpos]
    norm_num [qR]
  have e1 : ((2 : ℝ) ^ 28) ^ r * qR ^ (128 - r) =
      (16 : ℝ) ^ (128 - r) * ((qR / 16) ^ 128 * (2 ^ 32 / qR) ^ r) := by
    have e128 : (qR / 16) ^ 128 = (qR / 16) ^ r * (qR / 16) ^ (128 - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ 128)]
    rw [e128, mul_assoc, mul_comm ((qR / 16) ^ (128 - r)), ← mul_assoc ((qR / 16) ^ r),
      ← mul_pow, ← mul_assoc, mul_comm ((16 : ℝ) ^ (128 - r)), mul_assoc, ← mul_pow]
    have a1 : qR / 16 * (2 ^ 32 / qR) = 2 ^ 28 := by
      field_simp
      norm_num
    have a2 : (16 : ℝ) * (qR / 16) = qR := by ring
    rw [a1, a2]
  rw [e1, mul_assoc] at h
  have h2 := le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < 16 ^ (128 - r))
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hS0)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hr) (by positivity)

end L3Row


/-! ## The law of the low rows, the field rows and the offset: counts of the tails -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_eq (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) = ind P := by
  unfold ind
  by_cases h : P <;> simp [h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  simp only [h, ↓reduceIte]

theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by
  unfold ind
  simp only [h, ↓reduceIte]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg Q

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [ind, hp, hq]

theorem uPr_eq_ind {α : Type} [Fintype α] (A : α → Prop) :
    uPr α A = (∑ x, ind (A x)) / Fintype.card α := by
  rw [uPr_def, Finset.natCast_card_filter]
  rfl

theorem mono_mul (a b : ℕ) : mono a * mono b = mono (a + b) := (pow_add _ _ _).symm

/-- A counting polynomial: the sum over the `x` with `E x` of `X^(m x)`. -/
def cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) : ℝ[X] :=
  ∑ x : α, if E x then mono (m x) else 0

theorem cpoly_CN {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) :
    CN (cpoly E m) :=
  CN.sum fun _ _ => CN.ite (CN.X_pow _) _

theorem cpoly_mul {α β : Type} [Fintype α] [Fintype β] (E : α → Prop)
    (m : α → ℕ) (E' : β → Prop) (m' : β → ℕ) :
    cpoly E m * cpoly E' m' =
      cpoly (fun p : α × β => E p.1 ∧ E' p.2) (fun p => m p.1 + m' p.2) := by
  unfold cpoly
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h1 : E a <;> by_cases h2 : E' b <;> simp [h1, h2, mono_mul]

theorem cpoly_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (E : ι → α → Prop) (m : ι → α → ℕ) :
    ∏ i, cpoly (E i) (m i) =
      cpoly (fun x : ι → α => ∀ i, E i (x i)) (fun x => ∑ i, m i (x i)) := by
  unfold cpoly
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, E i (x i)
  · have h1 : ∀ i ∈ (univ : Finset ι), (if E i (x i) then mono (m i (x i)) else 0) =
        (X : ℝ[X]) ^ m i (x i) := fun i _ => by
      simp only [h i, ↓reduceIte]
      rfl
    rw [prod_congr rfl h1, ite_eq_left_of_eq_true _ _ (eq_true h), prod_pow_eq_pow_sum]
    rfl
  · have h' := h
    push Not at h'
    obtain ⟨i, hi⟩ := h'
    rw [prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte]),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem upR_cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) (t : ℕ) :
    upR (cpoly E m) t = ∑ x : α, ind (E x ∧ t ≤ m x) := by
  unfold cpoly
  rw [upR_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simp only [h, ↓reduceIte, true_and]
    unfold mono
    rw [upR_X_pow, ind_eq]
  · simp only [h, ↓reduceIte, false_and]
    rw [upR_zero, ind_false not_false]

theorem loR_cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) (t : ℕ) :
    loR (cpoly E m) t = ∑ x : α, ind (E x ∧ m x ≤ t) := by
  unfold cpoly
  rw [loR_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simp only [h, ↓reduceIte, true_and]
    unfold mono
    rw [loR_X_pow, ind_eq]
  · simp only [h, ↓reduceIte, false_and]
    rw [loR_zero, ind_false not_false]

theorem rowPoly_cpoly {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) :
    rowPoly k cell = cpoly (fun p : Fin (2 ^ 129) × D => earlyM (mask31 p.1.val))
      (fun p => ex (rv k (mask31 p.1.val) (cell p.2))) := by
  unfold rowPoly cpoly
  refine sum_congr rfl fun p _ => ?_
  by_cases h : earlyM (mask31 p.1.val)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- The law of the offset on `[-16, 15]`, shifted by 16. -/
def uPR : ℝ[X] := cpoly (fun _ : Fin 32 => True) (fun u => u.val)

theorem uPR_eq : (Pi3.uP).map (Nat.castRingHom ℝ) = uPR := by
  unfold Pi3.uP uPR cpoly mono
  rw [ksum_fin, Polynomial.map_sum]
  simp

theorem xPR_eq (k : Fin 128) (n : ℕ) :
    (Pi3.xP k.val n).map (Nat.castRingHom ℝ) = rowPR k ^ n * uPR := by
  unfold Pi3.xP rowPR
  rw [Polynomial.map_mul, Polynomial.map_pow, uPR_eq]

/-- The answers a low row reads: its mask candidate and the L2 offsets of its element. -/
abbrev CL : Type := Fin (2 ^ 129) × (Fin 128 → Fin 256)

/-- The answers a field row reads: its mask candidate and its field element. -/
abbrev CF : Type := Fin (2 ^ 129) × (Fin 128 → Zq)

/-- The answers the four low rows, `nF` field rows and the offset read. -/
abbrev Xz (nF : ℕ) : Type := ((Fin 4 → CL) × (Fin nF → CF)) × Fin 32

/-- Every mask of the low and field rows has its support in the cylinders `0..7`. -/
def EX {nF : ℕ} (x : Xz nF) : Prop :=
  ((∀ i, earlyM (mask31 (x.1.1 i).1.val)) ∧ ∀ i, earlyM (mask31 (x.1.2 i).1.val)) ∧ True

/-- The exponent of the low rows, the field rows and the offset: their value plus
`496 (4 + nF) + 16`. -/
def mX {nF : ℕ} (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8)
    (x : Xz nF) : ℕ :=
  (∑ i, ex (rv k (mask31 (x.1.1 i).1.val) (lowCell (δ i) (z i) (x.1.1 i).2)) +
    ∑ i, ex (rv k (mask31 (x.1.2 i).1.val) (fCell d (x.1.2 i).2))) + x.2.val

/-- The generating polynomial of the low rows, the field rows and the offset. -/
def PX (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) : ℝ[X] :=
  (∏ i : Fin 4, rowPoly k (lowCell (δ i) (z i))) * (∏ _i : Fin nF, rowPoly k (fCell d)) * uPR

theorem PX_eq (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) :
    PX nF k δ z d = cpoly (EX (nF := nF)) (mX k δ z d) := by
  unfold PX uPR
  simp only [rowPoly_cpoly]
  have e1 := cpoly_prod (ι := Fin 4) (α := CL) (fun _ p => earlyM (mask31 p.1.val))
    (fun i p => ex (rv k (mask31 p.1.val) (lowCell (δ i) (z i) p.2)))
  have e2 := cpoly_prod (ι := Fin nF) (α := CF) (fun _ p => earlyM (mask31 p.1.val))
    (fun _ p => ex (rv k (mask31 p.1.val) (fCell d p.2)))
  rw [e1, e2, cpoly_mul]
  refine (cpoly_mul _ _ _ _).trans ?_
  unfold EX mX
  rfl

theorem rowPoly_CN {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) :
    CN (rowPoly k cell) := by
  rw [rowPoly_cpoly]
  exact cpoly_CN _ _

/-- The constant of a low row against the rounded-up uniform row. -/
def cLow : ℝ := 16 ^ 128 / 2 ^ 97 * 2 ^ 678

/-- The constant of a field row against the rounded-up uniform row. -/
def cFld : ℝ := (qR / 16) ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 97 * 2 ^ 678

theorem cLow_nonneg : 0 ≤ cLow := by
  unfold cLow
  exact mul_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg zero_le_two _))
    (pow_nonneg zero_le_two _)

theorem cFld_nonneg : 0 ≤ cFld := by
  unfold cFld qR
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg (by norm_num) _)) (pow_nonneg zero_le_two _)) (pow_nonneg zero_le_two _)

theorem lowRow_le' (K : Pi3.Pi3Kernel) (k : Fin 128) (δ : Fin 2) (z : Fin 128 → ℤ) :
    CLE (rowPoly k (lowCell δ z)) (cLow • rowPR k) := by
  have h := (lowRow_le k δ z).trans
    (CLE.smul (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg zero_le_two _)) (rowU_le K k))
  rw [smul_smul] at h
  exact h

theorem fRow_le' (K : Pi3.Pi3Kernel) (k : Fin 128) (d : Fin 8) :
    CLE (rowPoly k (fCell d)) (cFld • rowPR k) := by
  have h := (fRow_le k d).trans
    (CLE.smul (div_nonneg (mul_nonneg (pow_nonneg (by norm_num [qR]) _)
      (pow_nonneg (by norm_num [qR]) _)) (pow_nonneg zero_le_two _)) (rowU_le K k))
  rw [smul_smul] at h
  exact h

theorem PX_le (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) :
    CLE (PX nF k δ z d)
      ((cLow ^ 4 * cFld ^ nF) • (Pi3.xP k.val (4 + nF)).map (Nat.castRingHom ℝ)) := by
  have h1 : CLE (∏ i : Fin 4, rowPoly k (lowCell (δ i) (z i))) (∏ _i : Fin 4, cLow • rowPR k) :=
    CLE.prod (fun i _ => rowPoly_CN k _) fun i _ => lowRow_le' K k (δ i) (z i)
  have h2 : CLE (∏ _i : Fin nF, rowPoly k (fCell d)) (∏ _i : Fin nF, cFld • rowPR k) :=
    CLE.prod (fun i _ => rowPoly_CN k _) fun i _ => fRow_le' K k d
  have h3 := CLE.mul (CN.mul (CN.prod fun i _ => rowPoly_CN k (lowCell (δ i) (z i)))
    (CN.prod fun (_ : Fin nF) _ => rowPoly_CN k (fCell d))) (cpoly_CN _ _)
    (CLE.mul (CN.prod fun i _ => rowPoly_CN k (lowCell (δ i) (z i)))
      (CN.prod fun (_ : Fin nF) _ => rowPoly_CN k (fCell d)) h1 h2) (CLE.refl uPR)
  have e : (∏ _i : Fin 4, cLow • rowPR k) * (∏ _i : Fin nF, cFld • rowPR k) * uPR =
      (cLow ^ 4 * cFld ^ nF) • (Pi3.xP k.val (4 + nF)).map (Nat.castRingHom ℝ) := by
    rw [xPR_eq, prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
      _root_.smul_pow, _root_.smul_pow, smul_mul_smul_comm, smul_mul_assoc, pow_add]
  rw [e] at h3
  exact h3

theorem kappa_arith (A B r N : ℝ) (nF : ℕ) :
    (A / 2 ^ 60) ^ 4 * (B * r ^ 62 / 2 ^ 60) ^ nF * N =
      A ^ 4 * B ^ nF * 32 * (r ^ (62 * nF) * N / (2 ^ (60 * (4 + nF)) * 32)) := by
  have e : (2 : ℝ) ^ (60 * (4 + nF)) = 2 ^ (60 * 4) * 2 ^ (60 * nF) := by rw [← pow_add, mul_add]
  rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, e]
  field_simp

set_option exponentiation.threshold 2048 in
theorem cLow_eq : cLow = 2 ^ 129 * 256 ^ 128 / 2 ^ 60 := by
  unfold cLow
  norm_num

set_option exponentiation.threshold 2048 in
theorem cFld_eq : cFld = 2 ^ 129 * qR ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 60 := by
  unfold cFld
  generalize (2 ^ 32 / qR : ℝ) ^ 62 = r
  rw [div_pow]
  ring

theorem card_Xz (nF : ℕ) : (Fintype.card (Xz nF) : ℝ) =
    (2 ^ 129 * 256 ^ 128) ^ 4 * (2 ^ 129 * qR ^ 128) ^ nF * 32 := by
  have h : Fintype.card (Xz nF) = ((2 ^ 129 * 256 ^ 128) ^ 4 * (2 ^ 129 * q ^ 128) ^ nF) * 32 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hq : ((q : ℕ) : ℝ) = qR := by norm_num [q, qR]
  simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hq]

/-- The upper tail of the low rows, the field rows and the offset. -/
theorem X_up (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) (t : ℕ) :
    ∑ x : Xz nF, ind (EX x ∧ t ≤ mX k δ z d x) ≤
      Fintype.card (Xz nF) * ((2 ^ 32 / qR) ^ (62 * nF) *
        (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32)) := by
  rw [← upR_cpoly, ← PX_eq, card_Xz, ← kappa_arith, ← cLow_eq, ← cFld_eq, ← upR_natMap,
    ← upR_smul]
  exact upR_mono (PX_le K nF k δ z d) t

/-- The lower tail of the low rows, the field rows and the offset. -/
theorem X_lo (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) (t : ℕ) :
    ∑ x : Xz nF, ind (EX x ∧ mX k δ z d x ≤ t) ≤
      Fintype.card (Xz nF) * ((2 ^ 32 / qR) ^ (62 * nF) *
        (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32)) := by
  rw [← loR_cpoly, ← PX_eq, card_Xz, ← kappa_arith, ← cLow_eq, ← cFld_eq, ← loR_natMap,
    ← loR_smul]
  exact loR_mono (PX_le K nF k δ z d) t

end L3Row


/-! ## The moment of the two top rows over the model's answers -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The answers the two top rows read: the 30 L2 mask candidates, the L2 offsets of the two top
elements and the two L3 mask candidates. -/
abbrev Tp : Type :=
  ((Fin 30 → Fin (2 ^ 129)) × (Fin 2 → Fin 128 → Fin 256)) × (Fin 2 → Fin (2 ^ 129))

/-- The logical top digits of the two top elements, from the L2 masks `M` and the offsets `u`. -/
def tcM (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (m : Fin 2) (j : Fin 128) : ℤ :=
  topDigit (∑ r, nega (M r) (S m r) j) (u m j)

/-- The value of the two top rows at coefficient `k`. -/
def ytM (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) : ℤ :=
  rv k c₀ (tcM S M u 0) + rv k c₁ (tcM S M u 1)

/-- The integrand of the top-row moment. -/
def GY (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (c : ℝ) (M : Fin 30 → Fin 128 → ℤ)
    (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) : ℝ :=
  ind (Legal (tcM S M u)) * Real.exp (c * ((ytM k S M u c₀ c₁ : ℤ) : ℝ))

theorem mask31_sum' (F : (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * maskE F := by
  rw [← mask31_law F]
  field_simp

/-- A pair as a function on `Fin 2`. -/
def twoEquiv (α : Type) : α × α ≃ (Fin 2 → α) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun c := (c 0, c 1)
  left_inv _ := rfl
  right_inv c := by
    funext i
    fin_cases i <;> rfl

theorem twoEquiv_zero {α : Type} (a b : α) : twoEquiv α (a, b) 0 = a := rfl

theorem twoEquiv_one {α : Type} (a b : α) : twoEquiv α (a, b) 1 = b := rfl

theorem ytop_eq (k : Fin 128) (t : Fin 2 → Fin 128 → ℤ) (c₀ c₁ : Fin 128 → ℤ) :
    Ytop pack128 k t c₀ c₁ = rv k c₀ (t 0) + rv k c₁ (t 1) := rfl

theorem sum_two_masks (ME : ((Fin 128 → ℤ) → ℝ) → ℝ)
    (law : ∀ F : (Fin 128 → ℤ) → ℝ, ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * ME F)
    (H : (Fin 128 → ℤ) → (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin 2 → Fin (2 ^ 129), H (mask31 (c 0).val) (mask31 (c 1).val) =
      2 ^ 129 * 2 ^ 129 * ME fun c₀ => ME fun c₁ => H c₀ c₁ := by
  rw [← (twoEquiv (Fin (2 ^ 129))).sum_comp, Fintype.sum_prod_type]
  simp only [twoEquiv_zero, twoEquiv_one]
  rw [sum_congr rfl fun (a : Fin (2 ^ 129)) _ => law (H (mask31 a.val)), ← mul_sum,
    law fun c₀ => ME (H c₀)]
  ring

theorem sum_l2_masks (G : (Fin 30 → Fin 128 → ℤ) → ℝ) :
    (2 ^ 97) ^ 30 * ∑ c : Fin 30 → Fin (2 ^ 129), G (fun r => mask31 (c r).val) =
      ∑ ρ : Fin 30 → Fin (2 ^ 98), ∑ e : Fin 30 × Fin 128 → Bool,
        G (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) := by
  have hrow : ∀ (_ : Fin 30) (F : (Fin 128 → ℤ) → ℝ),
      (2 : ℝ) ^ 97 * ∑ a : Fin (2 ^ 129), F (mask31 a.val) =
        1 * ∑ b : Fin (2 ^ 98) × (Fin 128 → Bool), F (maskOf (colexSet 128 31 b.1.val) b.2) := by
    intro _ F
    rw [mask31_sum F, one_mul, Fintype.sum_prod_type,
      Fin.sum_univ_eq_sum_range (fun r => ∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e))
        (2 ^ 98)]
    field_simp
  have h := joint_law (ι := Fin 30) (fun _ (a : Fin (2 ^ 129)) => mask31 a.val)
    (fun _ (b : Fin (2 ^ 98) × (Fin 128 → Bool)) => maskOf (colexSet 128 31 b.1.val) b.2)
    ((2 : ℝ) ^ 97) 1 hrow G
  rw [Fintype.card_fin, one_pow, one_mul] at h
  rw [h, ← (Equiv.arrowProdEquivProdArrow (Fin 30) (fun _ => Fin (2 ^ 98))
    (fun _ => Fin 128 → Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← (Equiv.curry (Fin 30) (Fin 128) Bool).symm.sum_comp]
  rfl

theorem tcM_topCell (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (A : Fin 30 → Finset (Fin 128))
    (e : Fin 30 × Fin 128 → Bool) (u : Fin 2 × Fin 128 → Fin 256) :
    tcM S (fun r => maskOf (A r) fun i => e (r, i)) (fun m j => u (m, j)) = topCell S A e u := rfl

theorem card_Tp : (Fintype.card Tp : ℝ) = (2 ^ 129) ^ 30 * (256 ^ 128) ^ 2 * (2 ^ 129) ^ 2 := by
  have h : Fintype.card Tp = (2 ^ 129) ^ 30 * (256 ^ 128) ^ 2 * (2 ^ 129) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem top_aux (ME : ((Fin 128 → ℤ) → ℝ) → ℝ)
    (law : ∀ F : (Fin 128 → ℤ) → ℝ, ∑ c : Fin (2 ^ 129), F (mask31 c.val) = 2 ^ 129 * ME F)
    (G4 : (Fin 30 → Fin 128 → ℤ) → (Fin 2 → Fin 128 → Fin 256) → (Fin 128 → ℤ) →
      (Fin 128 → ℤ) → ℝ) (B : ℝ)
    (bound : ∀ ρ : Fin 30 → Fin (2 ^ 98), (∑ e : Fin 30 × Fin 128 → Bool,
      ∑ u : Fin 2 → Fin 128 → Fin 256, ME fun c₀ => ME fun c₁ =>
        G4 (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u c₀ c₁) ≤ B) :
    ∑ τ : Tp, G4 (fun r => mask31 (τ.1.1 r).val) τ.1.2 (mask31 (τ.2 0).val)
        (mask31 (τ.2 1).val) ≤ 2 ^ 129 * 2 ^ 129 / (2 ^ 97) ^ 30 * ((2 ^ 98) ^ 30 * B) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e1 : ∀ (c : Fin 30 → Fin (2 ^ 129)) (u : Fin 2 → Fin 128 → Fin 256),
      ∑ c3 : Fin 2 → Fin (2 ^ 129), G4 (fun r => mask31 (c r).val) u
        (mask31 (c3 0).val) (mask31 (c3 1).val) =
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ =>
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val) := fun c u =>
    sum_two_masks ME law (G4 (fun r => mask31 (c r).val) u)
  rw [sum_congr rfl fun c _ => sum_congr rfl fun u _ => e1 c u]
  have e2 : ∀ c : Fin 30 → Fin (2 ^ 129), (∑ u : Fin 2 → Fin 128 → Fin 256,
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ =>
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val)) =
      2 ^ 129 * 2 ^ 129 * (fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁) (fun r => mask31 (c r).val) := fun c =>
    (mul_sum _ _ _).symm
  rw [sum_congr rfl fun c _ => e2 c, ← mul_sum]
  have h3 := sum_l2_masks fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
    ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁
  have h6 : (∑ ρ : Fin 30 → Fin (2 ^ 98), ∑ e : Fin 30 × Fin 128 → Bool,
      (fun M : Fin 30 → Fin 128 → ℤ => ∑ u : Fin 2 → Fin 128 → Fin 256,
        ME fun c₀ => ME fun c₁ => G4 M u c₀ c₁)
        (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i))) ≤
      (2 ^ 98) ^ 30 * B := by
    refine (sum_le_sum fun ρ _ => bound ρ).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [← h3] at h6
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h6
    (by positivity : (0 : ℝ) ≤ 2 ^ 129 * 2 ^ 129 / (2 ^ 97) ^ 30))
  field_simp

set_option exponentiation.threshold 8192 in
/-- **The top-row moment over the model's answers.** -/
theorem top_moment {h Ψq : ℚ}
    (hh : (h, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
      (h, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
      (h, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : Fin 128)
    (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (hS : ∀ m r, ∑ x, S m r x ^ 2 ≤ 14336) :
    ∑ τ : Tp, GY k S (σ * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
        (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) ≤ Fintype.card Tp * ((Ψq : ℚ) : ℝ) := by
  have h4 : ∀ ρ : Fin 30 → Fin (2 ^ 98), (∑ e : Fin 30 × Fin 128 → Bool,
      ∑ u : Fin 2 → Fin 128 → Fin 256, maskE fun c₀ => maskE fun c₁ =>
        GY k S (σ * (h : ℝ)) (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u
          c₀ c₁) ≤ (256 ^ 128) ^ 2 * 2 ^ 3840 * ((Ψq : ℚ) : ℝ) := by
    intro ρ
    have hb := top_rows_bound hh hσ k S hS (fun r => colexSet 128 31 (ρ r).val) fun r =>
      (card_colexSet (rank_lt _ (ρ r).isLt)).le
    unfold topE at hb
    rw [← sum_div, div_div, div_le_iff₀ (by positivity)] at hb
    have e5 : ∀ e : Fin 30 × Fin 128 → Bool, (∑ u : Fin 2 → Fin 128 → Fin 256,
        maskE fun c₀ => maskE fun c₁ => GY k S (σ * (h : ℝ))
          (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) u c₀ c₁) =
        ∑ u : Fin 2 × Fin 128 → Fin 256, maskE fun c₀ => maskE fun c₁ =>
          if Legal (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) then
            Real.exp (σ * (h : ℝ) * (Ytop pack128 k
              (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) c₀ c₁ : ℤ))
          else 0 := by
      intro e
      refine ((Equiv.curry (Fin 2) (Fin 128) (Fin 256)).sum_comp _).symm.trans ?_
      refine sum_congr rfl fun u _ => ?_
      have key : ∀ c₀ c₁ : Fin 128 → ℤ, GY k S (σ * (h : ℝ))
          (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i)) (Function.curry u)
          c₀ c₁ =
          if Legal (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) then
            Real.exp (σ * (h : ℝ) * (Ytop pack128 k
              (topCell S (fun r => colexSet 128 31 (ρ r).val) e u) c₀ c₁ : ℤ))
          else 0 := by
        intro c₀ c₁
        unfold GY ytM
        rw [show tcM S (fun r => maskOf (colexSet 128 31 (ρ r).val) fun i => e (r, i))
          (Function.curry u) = topCell S (fun r => colexSet 128 31 (ρ r).val) e u from rfl,
          ← ind_eq, ite_mul, one_mul, zero_mul, ytop_eq]
      simp only [Equiv.curry_apply, key]
    refine ((sum_congr rfl fun e _ => e5 e).trans_le hb).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    norm_num
    ring
  refine (top_aux maskE mask31_sum' (GY k S (σ * (h : ℝ))) _ h4).trans (le_of_eq ?_)
  rw [card_Tp]
  have e8 : ((2 : ℝ) ^ 98) ^ 30 = (2 ^ 97) ^ 30 * 2 ^ 30 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have e9 : ((2 : ℝ) ^ 129) ^ 30 = 2 ^ 30 * 2 ^ 3840 := by
    rw [← pow_mul, ← pow_add]
  rw [e8, e9]
  field_simp

end L3Row


/-! ## The hazard step on a product space, and the cells of `S_3` -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- A surjective homomorphism of finite groups has fibres of one size. -/
theorem bal_hom {α β : Type} [Fintype α] [Fintype β] [AddGroup α] [AddGroup β] (f : α →+ β)
    (hf : Function.Surjective f) : Bal (f : α → β) := by
  refine ⟨#(univ.filter fun x => f x = 0), card_pos.mpr ⟨0, by simp⟩, fun y => ?_⟩
  obtain ⟨x₀, rfl⟩ := hf y
  refine card_bij (fun x _ => x - x₀) (fun x hx => ?_) (fun a _ b _ h => sub_left_injective h)
    fun z hz => ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by rw [map_sub, hx.2, sub_self]⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, by rw [map_add, hz.2, zero_add]⟩

/-- **hr.md Lemma 3.3 on a product space.** `ω` are the answers the top rows read and `x` the
answers of the other rows. If, for every `ω`, the tail of `X` at `v` is at most
`C e^{-h (v - θ)}`, and the moment of `Y` on the legal event is at most `M`, then the legal event
with `Y + X ≥ θ` has probability at most `C M`. -/
theorem hazard_avg {T Xs : Type} [Fintype T] [Fintype Xs] [Nonempty T] [Nonempty Xs]
    (Lg : T → Prop) (Yv : T → ℤ) (E : T → Xs → Prop) (Xv : T → Xs → ℤ) (θ : ℤ) (h C M : ℝ)
    (hC : 0 ≤ C)
    (hX : ∀ ω (v : ℤ), ∑ x, ind (E ω x ∧ v ≤ Xv ω x) ≤
      Fintype.card Xs * (C * Real.exp (-(h * ((v : ℝ) - θ)))))
    (hY : ∑ ω, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ)) ≤ Fintype.card T * M) :
    uPr (T × Xs) (fun w => Lg w.1 ∧ E w.1 w.2 ∧ θ ≤ Yv w.1 + Xv w.1 w.2) ≤ C * M := by
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hXs : (0 : ℝ) < Fintype.card Xs := Nat.cast_pos.mpr Fintype.card_pos
  rw [uPr_eq_ind, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_le_iff₀ (mul_pos hT hXs)]
  have h1 : ∀ ω : T, ∑ x : Xs, ind (Lg ω ∧ E ω x ∧ θ ≤ Yv ω + Xv ω x) ≤
      ind (Lg ω) * (Fintype.card Xs * (C * Real.exp (h * (Yv ω : ℝ)))) := by
    intro ω
    by_cases hL : Lg ω
    · rw [ind_true hL, one_mul]
      have h2 := hX ω (θ - Yv ω)
      have e : -(h * (((θ - Yv ω : ℤ) : ℝ) - θ)) = h * (Yv ω : ℝ) := by
        push_cast
        ring
      rw [e] at h2
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => congrArg ind (propext ?_))) h2
      constructor
      · rintro ⟨_, hE, hv⟩
        exact ⟨hE, by omega⟩
      · rintro ⟨hE, hv⟩
        exact ⟨hL, hE, by omega⟩
    · rw [ind_false hL, zero_mul]
      exact le_of_eq (sum_eq_zero fun x _ => ind_false fun hh => hL hh.1)
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  have h3 : ∑ ω : T, ind (Lg ω) * (Fintype.card Xs * (C * Real.exp (h * (Yv ω : ℝ)))) =
      Fintype.card Xs * C * ∑ ω : T, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [h3]
  calc (Fintype.card Xs : ℝ) * C * ∑ ω : T, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ))
      ≤ Fintype.card Xs * C * (Fintype.card T * M) :=
        mul_le_mul_of_nonneg_left hY (mul_nonneg hXs.le hC)
    _ = C * M * (Fintype.card T * Fintype.card Xs) := by ring

/-! ### The negacyclic product -/

theorem negMul_eq_nega (c s : Fin 128 → ℤ) (k : Fin 128) : negMul c s k = nega c s k := by
  unfold negMul nega
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hk := k.isLt
  have hv : (k - i).val = (k.val + 128 - i.val) % 128 := by
    rw [Fin.val_sub]
    omega
  rw [sum_eq_single (k - i)]
  · unfold aligned
    by_cases hik : i.val ≤ k.val
    · have hle : i ≤ k := hik
      have e1 : (i.val + (k - i).val) % 128 = k.val := by
        rw [hv]
        omega
      have e2 : i.val + (k - i).val < 128 := by
        rw [hv]
        omega
      simp only [eq_true e1, eq_true e2, eq_true hle, ↓reduceIte]
    · have hle : ¬i ≤ k := hik
      have e1 : (i.val + (k - i).val) % 128 = k.val := by
        rw [hv]
        omega
      have e2 : ¬i.val + (k - i).val < 128 := by
        rw [hv]
        omega
      simp only [eq_true e1, eq_false e2, eq_false hle, ↓reduceIte, mul_neg]
  · intro j _ hj
    have hjl := j.isLt
    have hne : ¬(i.val + j.val) % 128 = k.val := by
      intro h
      apply hj
      apply Fin.ext
      rw [hv]
      omega
    simp only [eq_false hne, ↓reduceIte]
  · intro h
    exact absurd (mem_univ _) h

/-! ### Digits -/

theorem top16 (x : ℤ) : top 16 x = (x + 8) / 16 := by
  have hh : half 16 = 8 := by norm_num [half]
  unfold top lowDigit
  rw [hh]
  push_cast
  omega

theorem digit3_two (y : ℤ) : digit 16 3 y 2 = (y + 136) / 256 := by
  have e : digit 16 3 y 2 = top 16 (top 16 y) := rfl
  rw [e, top16, top16]
  omega

theorem digit3_zero (y : ℤ) : digit 16 3 y 0 = (y + 8) % 16 - 8 := by
  have hh : half 16 = 8 := by norm_num [half]
  have e : digit 16 3 y 0 = lowDigit 16 y := rfl
  rw [e]
  unfold lowDigit
  rw [hh]
  push_cast
  rfl

theorem digit3_one (y : ℤ) : digit 16 3 y 1 = ((y + 8) / 16 + 8) % 16 - 8 := by
  have hh : half 16 = 8 := by norm_num [half]
  have e : digit 16 3 y 1 = lowDigit 16 (top 16 y) := rfl
  rw [e, top16]
  unfold lowDigit
  rw [hh]
  push_cast
  rfl

theorem digit_top (z : ℤ) (u : Fin 256) :
    digit 16 3 (z + ((u.val : ℤ) - 136)) 2 = topDigit z u := by
  rw [digit3_two]
  unfold topDigit
  omega

theorem lowPart_val (z : ℤ) (u : Fin 256) :
    ((lowPart z u).val : ℤ) = (z + (u.val : ℤ)) % 256 := by
  unfold lowPart
  exact ZMod.val_intCast (n := 256) (z + (u.val : ℤ))

theorem digit_low (δ : Fin 2) (z : ℤ) (u : Fin 256) :
    digit 16 3 (z + ((u.val : ℤ) - 136)) δ.val = ((lowCode δ z u).val : ℤ) - 8 := by
  have hL := lowPart_val z u
  have hlt := (lowPart z u).isLt
  by_cases hδ : δ = 0
  · subst hδ
    have e : ((lowCode 0 z u).val : ℤ) = ((lowPart z u).val : ℤ) % 16 := by
      simp [lowCode]
    rw [show ((0 : Fin 2).val) = 0 from rfl, digit3_zero, e]
    omega
  · have hδ1 : δ.val = 1 := by
      have := δ.isLt
      have : δ.val ≠ 0 := fun h => hδ (Fin.ext h)
      omega
    have e : ((lowCode δ z u).val : ℤ) = ((lowPart z u).val : ℤ) / 16 := by
      simp [lowCode, hδ]
    rw [hδ1, digit3_one, e]
    omega

theorem digit_lowCell (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) (j : Fin 128) :
    digit 16 3 (z j + (((u j).val : ℤ) - 136)) δ.val = lowCell δ z u j := by
  rw [digit_low]
  rfl

theorem top2 (y : ℤ) : top 2 y = (y + 1) / 2 := by
  have hh : half 2 = 1 := by norm_num [half]
  unfold top lowDigit
  rw [hh]
  push_cast
  omega

theorem top2_iter (n : ℕ) : ∀ y : ℤ, -(2 ^ (n + 1)) < y → y ≤ 0 →
    -2 < (top 2)^[n] y ∧ (top 2)^[n] y ≤ 0 := by
  induction n with
  | zero =>
    intro y h1 h2
    exact ⟨by simpa using h1, h2⟩
  | succ n ih =>
    intro y h1 h2
    rw [Function.iterate_succ_apply, top2]
    have hp : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [hp] at h1
    exact ih _ (by omega) (by omega)

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ (31 + 1)) < fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq' : q = 4294967197 := rfl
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

/-- A binary digit of a field scalar is `0` or `-1`. -/
theorem bin_digit (v : Zq) (i : ℕ) :
    digit 2 32 (fieldRep 2 32 v) i = 0 ∨ digit 2 32 (fieldRep 2 32 v) i = -1 := by
  unfold digit
  split_ifs
  · have e : lowDigit 2 ((top 2)^[i] (fieldRep 2 32 v)) =
        ((top 2)^[i] (fieldRep 2 32 v) + 1) % 2 - 1 := rfl
    rw [e]
    omega
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 _ h.1 h.2
    have e : (top 2)^[32 - 1] (fieldRep 2 32 v) = (top 2)^[31] (fieldRep 2 32 v) := rfl
    rw [e]
    omega

/-! ### The energy of a cell of `S_2` -/

theorem cells2_mem (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    constructor <;> omega
  · constructor <;> norm_num

theorem pack_energy_le (t : Fin 128 → ℤ) (ht : ∀ j, -8 ≤ t j ∧ t j ≤ 7) :
    ∑ x, pack t x ^ 2 ≤ 14336 := by
  have h := pack128.energy t
  have hle : ∑ j, pack128.w j * ((t j : ℤ) : ℝ) ^ 2 ≤ ∑ j, pack128.w j * 64 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
      have h3 : |t j| ≤ 8 := abs_le.mpr ⟨(ht j).1, (ht j).2.trans (by norm_num)⟩
      have h1 : t j ^ 2 ≤ 64 := by
        calc t j ^ 2 = |t j| ^ 2 := (sq_abs _).symm
          _ ≤ 8 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          _ = 64 := by norm_num
      exact_mod_cast h1) (pack128.w_nonneg j)
  rw [← sum_mul, pack128.sum_w] at hle
  have h2 : ((∑ x, pack t x ^ 2 : ℤ) : ℝ) ≤ 14336 := by
    push_cast
    have e : ∑ x, ((pack t x : ℤ) : ℝ) ^ 2 = ∑ x, ((pack128.pack t x : ℤ) : ℝ) ^ 2 :=
      sum_congr rfl fun x _ => by rw [pack128_pack]
    rw [e, h]
    linarith
  exact_mod_cast h2

/-! ### The rows of `S_3` under one position -/

/-- The logical cell of row `r` at position `p` of `S_3`. -/
def rowCell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (W : Wit 1024 (30 + 300) (384 + 384))
    (p : Fin 512) (r : Fin 12) : Fin 128 → ℤ :=
  cells lay3 bl W (r.val * 512 + p.val)

theorem rowCell_resp (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : r.val * 512 + p.val < 3072) (j : Fin 128) :
    rowCell bl W p r j = digit 16 3 (W.y ⟨(r.val * 512 + p.val) / 3, by omega⟩ j)
      ((r.val * 512 + p.val) % 3) := by
  unfold rowCell cells
  rw [dite_eq_left (show r.val * 512 + p.val < 1024 * lay3.dr from h)]
  rfl

theorem rowCell_fld (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 3072 ≤ r.val * 512 + p.val) (h2 : r.val * 512 + p.val < 5712) (j : Fin 128) :
    rowCell bl W p r j = digit 16 8 (fieldRep 16 8
      (W.fld ⟨(r.val * 512 + p.val - 3072) / 8, by omega⟩ j))
      ((r.val * 512 + p.val - 3072) % 8) := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have h3 : r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_left (show r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from h3)]
  rfl

theorem rowCell_bin (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 5712 ≤ r.val * 512 + p.val) (h2 : r.val * 512 + p.val < 5904) (j : Fin 128) :
    rowCell bl W p r j = digit 2 32 (fieldRep 2 32
      (W.bin (bl (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩, j)).1))
      (bl (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩, j)).2.val := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have hn3 : ¬r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  have h4 : r.val * 512 + p.val - 1024 * 3 - (30 + 300) * 8 < 192 := by omega
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from hn3),
    dite_eq_left (show r.val * 512 + p.val - 1024 * lay3.dr - (30 + 300) * lay3.df < 192
      from h4)]
  rfl

theorem rowCell_zero (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 5904 ≤ r.val * 512 + p.val) (j : Fin 128) : rowCell bl W p r j = 0 := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have hn3 : ¬r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  have h5 : 192 ≤ r.val * 512 + p.val - 3072 - 2640 := by omega
  have hn4 : ¬r.val * 512 + p.val - 1024 * 3 - (30 + 300) * 8 < 192 := Nat.not_lt.mpr h5
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from hn3),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr - (30 + 300) * lay3.df < 192
      from hn4)]

theorem rv_eq (k : Fin 128) (m l : Fin 128 → ℤ) : rv k m l = nega m (pack l) k := by
  unfold rv
  rw [show pack128.pack l = pack l from funext fun x => pack128_pack l x]

/-- The tested value of L3 as a sum over the twelve rows. -/
theorem y3_rows (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384))
    (a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)) (p : Fin 512) (k : Fin 128) :
    y3 bl W a p k = ∑ r : Fin 12, rv k (mask31 (a.1 r).val) (rowCell bl W p r) +
      (((a.2 p k).val : ℤ) - 16) := by
  have e : ∀ r : Fin 12,
      negMul (mask31 (a.1 r).val) (pack (cells lay3 bl W (r.val * 512 + p.val))) k =
        rv k (mask31 (a.1 r).val) (rowCell bl W p r) := fun r => by
    rw [negMul_eq_nega, rv_eq]
    rfl
  unfold y3 foldZ
  rw [sum_congr rfl fun r _ => e r]

/-- The response coefficients of an element of `S_3` from the L2 masks. -/
def z2 (s : S2) (c : Fin 30 → Fin (2 ^ 129)) (e : Fin 1024) (j : Fin 128) : ℤ :=
  ∑ r : Fin 30, nega (mask31 (c r).val) (pack (cells2 s (r.val * 1024 + e.val))) j

theorem y2_eq (s : S2) (a : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))
    (e : Fin 1024) (j : Fin 128) : y2 s a e j = z2 s a.1 e j + (((a.2 e j).val : ℤ) - 136) := by
  unfold y2 foldZ z2
  simp only [negMul_eq_nega]

end L3Row


/-! ## One coefficient of one position: the model's event under the hazard bound -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The field cells of `S_3`, the answers of one L2 attempt and of one L3 attempt. -/
abbrev Om3 : Type :=
  ((Offs 300 384 × Offs 30 384) × ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))) ×
    ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32))

/-- The field elements of `S_3` in the order of `mkWit`. -/
def fldOf (φ : Offs 300 384 × Offs 30 384) (f : Fin (30 + 300)) : Fin 128 → Zq :=
  if h : f.val < 30 then φ.2.1 ⟨f.val, h⟩ else φ.1.1 ⟨f.val - 30, by omega⟩

/-- The binary scalars of `S_3` in the order of `mkWit`. -/
def binOf (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (v : Fin (384 + 384)) : Zq :=
  if h : v.val < 384 then b.1 ⟨v.val, h⟩ else b.2 ⟨v.val - 384, by omega⟩

theorem mkWit_fld (y : Fin 1024 → Fin 128 → ℤ) (φ : Offs 300 384 × Offs 30 384) :
    (mkWit y φ).fld = fldOf φ := rfl

theorem mkWit_bin (y : Fin 1024 → Fin 128 → ℤ) (φ : Offs 300 384 × Offs 30 384) :
    (mkWit y φ).bin = binOf (φ.1.2, φ.2.2) := rfl

theorem fldOf_add (a b : Offs 300 384 × Offs 30 384) (f : Fin (30 + 300)) :
    fldOf (a + b) f = fldOf a f + fldOf b f := by
  unfold fldOf
  split_ifs <;> rfl

theorem fldOf_zero (f : Fin (30 + 300)) : fldOf 0 f = 0 := by
  unfold fldOf
  split_ifs <;> rfl

/-- The binary scalars. -/
abbrev Bins : Type := (Fin 384 → Zq) × (Fin 384 → Zq)

/-- The answers the top rows and `nb` further rows read. -/
abbrev Tb (nb : ℕ) : Type := Tp × (Fin nb → Fin (2 ^ 129))

/-- The answers the low rows, `nF` field rows and the offset read, masks apart from sources. -/
abbrev Xu (nF : ℕ) : Type :=
  (((Fin 4 → Fin (2 ^ 129)) × (Fin 4 → Fin 128 → Fin 256)) ×
    ((Fin nF → Fin (2 ^ 129)) × (Fin nF → Fin 128 → Zq))) × Fin 32

/-- Each row's mask with its source. -/
def zipX (nF : ℕ) : Xu nF ≃ Xz nF where
  toFun x := ((fun i => (x.1.1.1 i, x.1.1.2 i), fun i => (x.1.2.1 i, x.1.2.2 i)), x.2)
  invFun y := (((fun i => (y.1.1 i).1, fun i => (y.1.1 i).2),
    (fun i => (y.1.2 i).1, fun i => (y.1.2 i).2)), y.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The projection of the answers to those that coefficient `k` of position `p` reads. -/
def proj {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) → Fin 12) (eT : Fin 2 → Fin 1024)
    (eL : Fin 4 → Fin 1024) (fe : Fin nF → Fin (30 + 300)) (p : Fin 512) (k : Fin 128) :
    Om3 →+ Bins × (Tb nb × Xu nF) where
  toFun w := ((w.1.1.1.2, w.1.1.2.2),
    ((((w.1.2.1, fun m => w.1.2.2 (eT m)), fun m => w.2.1 (ρ (Sum.inl (Sum.inl m)))),
      fun i => w.2.1 (ρ (Sum.inr (Sum.inr i)))),
    ((((fun i => w.2.1 (ρ (Sum.inl (Sum.inr i)))), fun i => w.1.2.2 (eL i)),
      ((fun i => w.2.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf w.1.1 (fe i))), w.2.2 p k)))
  map_zero' := by
    have e : (fun i => fldOf (0 : Offs 300 384 × Offs 30 384) (fe i)) = 0 :=
      funext fun i => fldOf_zero (fe i)
    show (_, (_, ((_, (_, fun i => fldOf (0 : Offs 300 384 × Offs 30 384) (fe i))), _))) = _
    rw [e]
    rfl
  map_add' a b := by
    have e : (fun i => fldOf (a.1.1 + b.1.1) (fe i)) =
        (fun i => fldOf a.1.1 (fe i)) + fun i => fldOf b.1.1 (fe i) :=
      funext fun i => fldOf_add _ _ (fe i)
    show (_, (_, ((_, (_, fun i => fldOf (a.1.1 + b.1.1) (fe i))), _))) = _
    rw [e]
    rfl

theorem proj_surj {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (fe : Fin nF → Fin (30 + 300))
    (hfe : Function.Injective fe) (p : Fin 512) (k : Fin 128) :
    Function.Surjective (proj ρ eT eL fe p k) := by
  rintro ⟨β, ⟨⟨⟨⟨c2, ut⟩, c3t⟩, cb⟩, ⟨⟨⟨cl, ul⟩, ⟨cf, vf⟩⟩, U⟩⟩⟩
  let G : Fin (30 + 300) → Fin 128 → Zq := Function.extend fe vf 0
  let φ : Offs 300 384 × Offs 30 384 :=
    ((fun i => G ⟨i.val + 30, by omega⟩, β.1), (fun i => G ⟨i.val, by omega⟩, β.2))
  have hφ : ∀ f, fldOf φ f = G f := by
    intro f
    unfold fldOf
    split_ifs with h
    · rfl
    · exact congrArg G (Fin.ext (by simp only []; omega))
  let u2 : Fin 1024 → Fin 128 → Fin 256 := Function.extend (Sum.elim eT eL) (Sum.elim ut ul) 0
  have huT : ∀ m, u2 (eT m) = ut m := fun m =>
    heI.extend_apply (Sum.elim ut ul) 0 (Sum.inl m)
  have huL : ∀ i, u2 (eL i) = ul i := fun i =>
    heI.extend_apply (Sum.elim ut ul) 0 (Sum.inr i)
  let c3 : Fin 12 → Fin (2 ^ 129) := fun r =>
    Sum.elim (Sum.elim c3t cl) (Sum.elim cf cb) (ρ.symm r)
  have hc3 : ∀ x, c3 (ρ x) = Sum.elim (Sum.elim c3t cl) (Sum.elim cf cb) x := fun x => by
    simp only [c3, Equiv.symm_apply_apply]
  refine ⟨((φ, (c2, u2)), (c3, fun _ _ => U)), ?_⟩
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_)
    (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl))
  · exact funext fun m => huT m
  · exact funext fun m => hc3 _
  · exact funext fun i => hc3 _
  · exact funext fun i => hc3 _
  · exact funext fun i => huL i
  · exact funext fun i => hc3 _
  · exact funext fun i => (hφ (fe i)).trans (hfe.extend_apply vf 0 i)

/-- Every L3 mask has its support in the cylinders `0..7`. -/
def Early (c : Fin 12 → Fin (2 ^ 129)) : Prop := ∀ r, earlyM (mask31 (c r).val)

/-- The packed cells of `S_2` under the two top elements. -/
def cS (s : S2) (eT : Fin 2 → Fin 1024) (m : Fin 2) (r : Fin 30) : Fin 128 → ℤ :=
  pack (cells2 s (r.val * 1024 + (eT m).val))

/-- The two top cells pass the L2 range test. -/
def LgT (s : S2) (eT : Fin 2 → Fin 1024) (τ : Tp) : Prop :=
  Legal (tcM (cS s eT) (fun r => mask31 (τ.1.1 r).val) τ.1.2)

/-- The value of the two top rows. -/
def YtT (k : Fin 128) (s : S2) (eT : Fin 2 → Fin 1024) (τ : Tp) : ℤ :=
  ytM k (cS s eT) (fun r => mask31 (τ.1.1 r).val) τ.1.2 (mask31 (τ.2 0).val) (mask31 (τ.2 1).val)

/-- The value of the further rows. -/
def YbT (k : Fin 128) {nb : ℕ} (bcell : Fin nb → Bins → Fin 128 → ℤ) (β : Bins)
    (cb : Fin nb → Fin (2 ^ 129)) : ℤ :=
  ∑ i, rv k (mask31 (cb i).val) (bcell i β)

/-- The value of the low rows, the field rows and the offset. -/
def XvT (k : Fin 128) (s : S2) (eL : Fin 4 → Fin 1024) (δ : Fin 4 → Fin 2) (d : Fin 8) {nF : ℕ}
    (τ : Tp) (x : Xu nF) : ℤ :=
  (mX k δ (fun i => z2 s τ.1.1 (eL i)) d (zipX nF x) : ℤ) - (496 * (4 + nF) + 16)

theorem tcM_eq (s : S2) (eT : Fin 2 → Fin 1024)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2) (j : Fin 128) :
    tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j =
      digit 16 3 (y2 s a2 (eT m) j) 2 := by
  rw [y2_eq, digit_top]
  rfl

theorem ex_cast {v : ℤ} (h : |v| ≤ 496) : ((ex v : ℕ) : ℤ) = v + 496 := by
  unfold ex
  rw [abs_le] at h
  omega

theorem lowCell_mem (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) (j : Fin 128) :
    -8 ≤ lowCell δ z u j ∧ lowCell δ z u j ≤ 7 := cellU_mem _ j

theorem fCell_mem (d : Fin 8) (v : Fin 128 → Zq) (j : Fin 128) :
    -8 ≤ fCell d v j ∧ fCell d v j ≤ 7 := FieldDigits.digit16_mem (v j) d

theorem ex_rv (k : Fin 128) (c : Fin (2 ^ 129)) (l : Fin 128 → ℤ)
    (he : earlyM (mask31 c.val)) (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) :
    ((ex (rv k (mask31 c.val) l) : ℕ) : ℤ) = rv k (mask31 c.val) l + 496 :=
  ex_cast (rv_abs_le k _ l (mask31_abs _) (earlyS_card he) hl)

/-- The tested value of L3 at coefficient `k` of position `p`, split by rows. -/
theorem link_value (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (k : Fin 128) {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (d : Fin 8) (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))
    (a3 : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32))
    (hT : ∀ m : Fin 2, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
      fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ i : Fin 4, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
      fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ i : Fin nF, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) =
      fCell d (fldOf φ (fe i)))
    (hB : ∀ i : Fin nb, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) =
      bcell i (φ.1.2, φ.2.2))
    (hE : Early a3.1) :
    y3 bl (mkWit (y2 s a2) φ) a3 p k =
      (YtT k s eT ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m)))) +
        YbT k bcell (φ.1.2, φ.2.2) (fun i => a3.1 (ρ (Sum.inr (Sum.inr i))))) +
      XvT k s eL δ d ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m))))
        ((((fun i => a3.1 (ρ (Sum.inl (Sum.inr i)))), fun i => a2.2 (eL i)),
          ((fun i => a3.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf φ (fe i))), a3.2 p k) := by
  have hLc : ∀ i : Fin 4, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
      lowCell (δ i) (z2 s a2.1 (eL i)) (a2.2 (eL i)) := fun i => by
    rw [hL i]
    funext j
    rw [y2_eq, digit_lowCell]
  have hTc : ∀ m : Fin 2, rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
      tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m := fun m => by
    rw [hT m]
    funext j
    rw [tcM_eq]
  have e1 : ∀ i : Fin 4,
      ((ex (rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (lowCell (δ i) (z2 s a2.1 (eL i)) (a2.2 (eL i)))) : ℕ) : ℤ) =
      rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i)))) + 496 := fun i => by
    rw [hLc i]
    exact ex_rv k _ _ (hE _) (lowCell_mem _ _ _)
  have e2 : ∀ i : Fin nF,
      ((ex (rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (fCell d (fldOf φ (fe i)))) : ℕ) : ℤ) =
      rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i)))) + 496 := fun i => by
    rw [hF i]
    exact ex_rv k _ _ (hE _) (fCell_mem _ _)
  have e3 : YtT k s eT ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m)))) =
      ∑ m : Fin 2, rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inl m)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m)))) := by
    rw [Fin.sum_univ_two, hTc 0, hTc 1]
    rfl
  have e4 : YbT k bcell (φ.1.2, φ.2.2) (fun i => a3.1 (ρ (Sum.inr (Sum.inr i)))) =
      ∑ i : Fin nb, rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i)))) := by
    unfold YbT
    exact sum_congr rfl fun i _ => by rw [hB i]
  have e5 : XvT k s eL δ d ((a2.1, fun m => a2.2 (eT m)), fun m => a3.1 (ρ (Sum.inl (Sum.inl m))))
        ((((fun i => a3.1 (ρ (Sum.inl (Sum.inr i)))), fun i => a2.2 (eL i)),
          ((fun i => a3.1 (ρ (Sum.inr (Sum.inl i)))), fun i => fldOf φ (fe i))), a3.2 p k) =
      (∑ i : Fin 4, rv k (mask31 (a3.1 (ρ (Sum.inl (Sum.inr i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i)))) +
      ∑ i : Fin nF, rv k (mask31 (a3.1 (ρ (Sum.inr (Sum.inl i)))).val)
        (rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))))) +
      (((a3.2 p k).val : ℤ) - 16) := by
    unfold XvT mX zipX
    simp only [Equiv.coe_fn_mk]
    push_cast
    rw [sum_congr rfl fun i _ => e1 i, sum_congr rfl fun i _ => e2 i, sum_add_distrib,
      sum_add_distrib, sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [y3_rows, ← ρ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    e3, e4, e5]
  ring

end L3Row


/-! ## The bound of one coefficient of one position -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

theorem GY_nonneg (k : Fin 128) (S : Fin 2 → Fin 30 → Fin 128 → ℤ) (c : ℝ)
    (M : Fin 30 → Fin 128 → ℤ) (u : Fin 2 → Fin 128 → Fin 256) (c₀ c₁ : Fin 128 → ℤ) :
    0 ≤ GY k S c M u c₀ c₁ := by
  unfold GY
  exact mul_nonneg (ind_nonneg _) (Real.exp_pos _).le

/-- **One coefficient of one position.** The rows under the position are two top rows, four low
rows, `nF` field rows and `nb` further rows, as the hypotheses `hT`, `hL`, `hF`, `hB` say. If the
low and field rows with the offset have the tail `C e^{-h (v - θ)}` in the direction `sg`, and
each further row has moment at most `Bn`, then the event that L2 passes, the L3 masks are in the
cylinders `0..7` and the coefficient is at least `θ` in the direction `sg` has probability at most
`C Ψ Bn^nb`. -/
theorem class_bound (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (k : Fin 128) {nF nb : ℕ} (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (hfe : Function.Injective fe) (d : Fin 8)
    (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (hT : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
        fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
        fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nF),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) = fCell d (fldOf φ (fe i)))
    (hB : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nb),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) = bcell i (φ.1.2, φ.2.2))
    {h Ψq : ℚ}
    (hh : (h, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
      (h, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
      (h, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496))
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) (θ : ℤ) (C Bn : ℝ) (hC : 0 ≤ C)
    (hBn : ∀ (i : Fin nb) (β : Bins), ∑ c : Fin (2 ^ 129),
      Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)) ≤ 2 ^ 129 * Bn)
    (hXc : ∀ (z : Fin 4 → Fin 128 → ℤ) (v : ℤ),
      ∑ x : Xz nF, ind (EX x ∧ v ≤ sg * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
        Fintype.card (Xz nF) * (C * Real.exp (-((h : ℝ) * ((v : ℝ) - θ))))) :
    uPr Om3 (fun w => ok2 s w.1.2 ∧ Early w.2.1 ∧
      θ ≤ sg * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) ≤ C * ((Ψq : ℝ) * Bn ^ nb) := by
  let A : Bins × (Tb nb × Xu nF) → Prop := fun t =>
    LgT s eT t.2.1.1 ∧ EX (zipX nF t.2.2) ∧
      θ ≤ sg * (YtT k s eT t.2.1.1 + YbT k bcell t.1 t.2.1.2) + sg * XvT k s eL δ d t.2.1.1 t.2.2
  have hsub : ∀ w : Om3, (ok2 s w.1.2 ∧ Early w.2.1 ∧
      θ ≤ sg * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) → A (proj ρ eT eL fe p k w) := by
    rintro ⟨⟨φ, a2⟩, a3⟩ ⟨hok, hE, hθ⟩
    refine ⟨?_, ⟨⟨fun i => hE _, fun i => hE _⟩, trivial⟩, ?_⟩
    · intro m j
      have e := tcM_eq s eT a2 m j
      have hy : -2184 ≤ y2 s a2 (eT m) j ∧ y2 s a2 (eT m) j ≤ 1911 := hok (eT m) j
      have key : -8 ≤ tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j ∧
          tcM (cS s eT) (fun r => mask31 (a2.1 r).val) (fun m => a2.2 (eT m)) m j ≤ 7 := by
        rw [e, digit3_two]
        omega
      exact key
    · have hv := link_value bl s p k ρ eT eL δ fe d bcell φ a2 a3 (hT φ a2) (hL φ a2) (hF φ a2)
        (hB φ a2) hE
      have hθ' : θ ≤ sg * y3 bl (mkWit (y2 s a2) φ) a3 p k := hθ
      rw [hv, mul_add] at hθ'
      exact hθ'
  have hbal : Bal (proj ρ eT eL fe p k : Om3 → Bins × (Tb nb × Xu nF)) :=
    bal_hom _ (proj_surj ρ eT eL heI fe hfe p k)
  refine ((uPr_mono hsub).trans (le_of_eq (hbal.uPr A))).trans ?_
  refine uPr_prod_le fun β => ?_
  have hsgR : ((sg : ℤ) : ℝ) = 1 ∨ ((sg : ℤ) : ℝ) = -1 := by
    rcases hsg with h1 | h1 <;> simp [h1]
  have hX : ∀ (ω : Tb nb) (v : ℤ),
      ∑ x : Xu nF, ind (EX (zipX nF x) ∧ v ≤ sg * XvT k s eL δ d ω.1 x) ≤
        Fintype.card (Xu nF) * (C * Real.exp (-((h : ℝ) * ((v : ℝ) - θ)))) := by
    intro ω v
    have h1 := hXc (fun i => z2 s ω.1.1.1 (eL i)) v
    rw [Fintype.card_congr (zipX nF)]
    refine le_trans (le_of_eq ?_) h1
    exact (zipX nF).sum_comp (fun x' => ind (EX x' ∧
      v ≤ sg * ((mX k δ (fun i => z2 s ω.1.1.1 (eL i)) d x' : ℤ) - (496 * (4 + nF) + 16))))
  have hS : ∀ m r, ∑ x, cS s eT m r x ^ 2 ≤ 14336 := fun m r =>
    pack_energy_le _ fun j => cells2_mem s _ j
  have htop := top_moment hh hsgR k (cS s eT) hS
  have hbin : (∑ cb : Fin nb → Fin (2 ^ 129), ∏ i,
      Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ))) ≤
      (2 ^ 129 * Bn) ^ nb := by
    have e := prod_univ_sum (fun _ : Fin nb => (univ : Finset (Fin (2 ^ 129))))
      (fun i c => Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)))
    rw [Fintype.piFinset_univ] at e
    rw [← e]
    refine (prod_le_prod₀ (fun i _ => sum_nonneg fun c _ => (Real.exp_pos _).le)
      fun i _ => hBn i β).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  have hfac : ∀ (τ : Tp) (cb : Fin nb → Fin (2 ^ 129)), ind (LgT s eT τ) *
      Real.exp ((h : ℝ) * ((sg * (YtT k s eT τ + YbT k bcell β cb) : ℤ) : ℝ)) =
      GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
        (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) *
      ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ)) := by
    intro τ cb
    have key : (h : ℝ) * ((sg * (YtT k s eT τ + YbT k bcell β cb) : ℤ) : ℝ) =
        (sg : ℝ) * (h : ℝ) * ((YtT k s eT τ : ℤ) : ℝ) +
        ∑ i, (sg : ℝ) * (h : ℝ) * ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ) := by
      unfold YbT
      push_cast
      rw [← mul_sum]
      ring
    rw [key, Real.exp_add, Real.exp_sum, ← mul_assoc]
    rfl
  have hY : ∑ ω : Tb nb, ind (LgT s eT ω.1) *
      Real.exp ((h : ℝ) * ((sg * (YtT k s eT ω.1 + YbT k bcell β ω.2) : ℤ) : ℝ)) ≤
      Fintype.card (Tb nb) * ((Ψq : ℝ) * Bn ^ nb) := by
    have step1 : ∑ ω : Tb nb, ind (LgT s eT ω.1) *
        Real.exp ((h : ℝ) * ((sg * (YtT k s eT ω.1 + YbT k bcell β ω.2) : ℤ) : ℝ)) =
        ∑ τ : Tp, ∑ cb : Fin nb → Fin (2 ^ 129),
          GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
            (mask31 (τ.2 0).val) (mask31 (τ.2 1).val) *
          ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) *
            ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ)) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun τ _ => sum_congr rfl fun cb _ => hfac τ cb
    have hcard : (Fintype.card (Tb nb) : ℝ) = Fintype.card Tp * (2 ^ 129) ^ nb := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [step1, ← sum_mul_sum, hcard]
    calc (∑ τ : Tp, GY k (cS s eT) ((sg : ℝ) * (h : ℝ)) (fun r => mask31 (τ.1.1 r).val) τ.1.2
            (mask31 (τ.2 0).val) (mask31 (τ.2 1).val)) *
          ∑ cb : Fin nb → Fin (2 ^ 129), ∏ i, Real.exp ((sg : ℝ) * (h : ℝ) *
            ((rv k (mask31 (cb i).val) (bcell i β) : ℤ) : ℝ))
        ≤ (Fintype.card Tp * (Ψq : ℝ)) * (2 ^ 129 * Bn) ^ nb :=
          mul_le_mul htop hbin
            (sum_nonneg fun cb _ => prod_nonneg fun i _ => (Real.exp_pos _).le)
            (le_trans (sum_nonneg fun τ _ => GY_nonneg _ _ _ _ _ _ _) htop)
      _ = Fintype.card Tp * (2 ^ 129) ^ nb * ((Ψq : ℝ) * Bn ^ nb) := by
          rw [mul_pow]
          ring
  exact hazard_avg (fun ω : Tb nb => LgT s eT ω.1)
    (fun ω => sg * (YtT k s eT ω.1 + YbT k bcell β ω.2)) (fun _ x => EX (zipX nF x))
    (fun ω x => sg * XvT k s eL δ d ω.1 x) θ (h : ℝ) C ((Ψq : ℝ) * Bn ^ nb) hC hX hY

/-! ### The tails from the kernel facts -/

theorem rho_nonneg (n : ℕ) : (0 : ℝ) ≤ (2 ^ 32 / qR) ^ n :=
  pow_nonneg (div_nonneg (by positivity) (by norm_num [qR])) _

theorem Xc_up (K : Pi3.Pi3Kernel) (nF rows : ℕ) (hr : 4 + nF = rows) (k : Fin 128)
    (δ : Fin 4 → Fin 2) (d : Fin 8) (h Cq : ℝ) (hh : 0 ≤ h) (hCq : 0 ≤ Cq)
    (hK : ∀ t : ℕ, (Pi3.upN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (h * ((t : ℝ) - (496 * rows + 512 : ℕ))) ≤ Cq * (2 ^ (60 * rows) * 32 : ℕ))
    (z : Fin 4 → Fin 128 → ℤ) (v : ℤ) :
    ∑ x : Xz nF, ind (EX x ∧ v ≤ 1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
      Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
        Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ))))) := by
  subst hr
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (v + (496 * (4 + nF) + 16)).toNat := ⟨_, rfl⟩
  have e : ∀ x : Xz nF, (EX x ∧ v ≤ 1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ↔
      (EX x ∧ t ≤ mX k δ z d x) := fun x => and_congr_right fun _ => by
    rw [one_mul]
    omega
  rw [sum_congr rfl fun x _ => congrArg ind (propext (e x))]
  refine (X_up K nF k δ z d t).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hk := hK t
  have hscale : ((2 ^ (60 * (4 + nF)) * 32 : ℕ) : ℝ) = 2 ^ (60 * (4 + nF)) * 32 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hscale] at hk
  have hpos : (0 : ℝ) < 2 ^ (60 * (4 + nF)) * 32 := by positivity
  have hE := Real.exp_pos (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))
  have h1 : (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32) ≤
      Cq * Real.exp (-(h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))) := by
    rw [Real.exp_neg, div_le_iff₀ hpos]
    calc (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ)
        = (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) *
            Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))) *
            (Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
      _ ≤ Cq * (2 ^ (60 * (4 + nF)) * 32) *
            (Real.exp (h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ))))⁻¹ :=
          mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hE.le)
      _ = _ := by ring
  have h2 : Real.exp (-(h * ((t : ℝ) - (496 * (4 + nF) + 512 : ℕ)))) ≤
      Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hh))
    have ht' : v + (496 * (4 + nF) + 16) ≤ (t : ℤ) := by omega
    have ht'' := (Int.cast_le (R := ℝ)).mpr ht'
    push_cast at ht'' ⊢
    linarith
  calc (2 ^ 32 / qR) ^ (62 * nF) * (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) /
        (2 ^ (60 * (4 + nF)) * 32)
      = (2 ^ 32 / qR) ^ (62 * nF) * ((Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) /
        (2 ^ (60 * (4 + nF)) * 32)) := by ring
    _ ≤ (2 ^ 32 / qR) ^ (62 * nF) * (Cq * Real.exp (-(h * ((v : ℝ) - ((496 : ℤ) : ℝ))))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCq)) (rho_nonneg _)
    _ = _ := by ring

theorem Xc_lo (K : Pi3.Pi3Kernel) (nF rows : ℕ) (hr : 4 + nF = rows) (k : Fin 128)
    (δ : Fin 4 → Fin 2) (d : Fin 8) (h Cq : ℝ) (hCq : 0 ≤ Cq)
    (hK : ∀ t : ℕ, (Pi3.loN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (-h * ((t : ℝ) - (496 * rows - 513 : ℕ))) ≤ Cq * (2 ^ (60 * rows) * 32 : ℕ))
    (z : Fin 4 → Fin 128 → ℤ) (v : ℤ) :
    ∑ x : Xz nF, ind (EX x ∧ v ≤ -1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ≤
      Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
        Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) := by
  subst hr
  have hrhs : (0 : ℝ) ≤ Fintype.card (Xz nF) * (((2 ^ 32 / qR) ^ (62 * nF) * Cq) *
      Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (rho_nonneg _) hCq)
      (Real.exp_pos _).le)
  by_cases hneg : (496 * (4 + nF) + 16 : ℤ) - v < 0
  · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ind_false ?_)) hrhs
    rintro ⟨_, hx⟩
    omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ((496 * (4 + nF) + 16 : ℤ) - v).toNat := ⟨_, rfl⟩
    have e : ∀ x : Xz nF, (EX x ∧ v ≤ -1 * ((mX k δ z d x : ℤ) - (496 * (4 + nF) + 16))) ↔
        (EX x ∧ mX k δ z d x ≤ t) := fun x => and_congr_right fun _ => by omega
    rw [sum_congr rfl fun x _ => congrArg ind (propext (e x))]
    refine (X_lo K nF k δ z d t).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hk := hK t
    have hscale : ((2 ^ (60 * (4 + nF)) * 32 : ℕ) : ℝ) = 2 ^ (60 * (4 + nF)) * 32 := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hτ : ((496 * (4 + nF) - 513 : ℕ) : ℝ) = 496 * (4 + (nF : ℝ)) - 513 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have htZ : (t : ℤ) = 496 * (4 + nF) + 16 - v := by omega
    have htR : (t : ℝ) = 496 * (4 + (nF : ℝ)) + 16 - v := by
      have h' := congrArg (Int.cast (R := ℝ)) htZ
      push_cast at h'
      exact h'
    rw [hscale] at hk
    have hpos : (0 : ℝ) < 2 ^ (60 * (4 + nF)) * 32 := by positivity
    have hE := Real.exp_pos (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ)))
    have e2 : Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ)))) =
        (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ := by
      rw [← Real.exp_neg, hτ, htR]
      push_cast
      ring_nf
    have h1 : (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32) ≤
        Cq * Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ)))) := by
      rw [e2, div_le_iff₀ hpos]
      calc (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ)
          = (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) *
              Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))) *
              (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
        _ ≤ Cq * (2 ^ (60 * (4 + nF)) * 32) *
              (Real.exp (-h * ((t : ℝ) - (496 * (4 + nF) - 513 : ℕ))))⁻¹ :=
            mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hE.le)
        _ = _ := by ring
    calc (2 ^ 32 / qR) ^ (62 * nF) * (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) /
          (2 ^ (60 * (4 + nF)) * 32)
        = (2 ^ 32 / qR) ^ (62 * nF) * ((Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) /
          (2 ^ (60 * (4 + nF)) * 32)) := by ring
      _ ≤ (2 ^ 32 / qR) ^ (62 * nF) * (Cq * Real.exp (-(h * ((v : ℝ) - ((529 : ℤ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left h1 (rho_nonneg _)
      _ = _ := by ring

end L3Row


/-! ## The L3 row -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-! ### The rows under a position

Row `r` of position `p` holds digit `(2 r + p) mod 3` of response element `(512 r + p) / 3` for
`r < 6`. With `c = p mod 3`, the two rows of top digits are `topRow c` and the four rows of low
digits are `lowRow c`, with digits `lowDig c`. -/

def topRow (c : Fin 3) : Fin 2 → Fin 12 :=
  match c with
  | 0 => ![1, 4]
  | 1 => ![2, 5]
  | 2 => ![0, 3]

def lowRow (c : Fin 3) : Fin 4 → Fin 12 :=
  match c with
  | 0 => ![0, 2, 3, 5]
  | 1 => ![0, 1, 3, 4]
  | 2 => ![1, 2, 4, 5]

def lowDig (c : Fin 3) : Fin 4 → Fin 2 :=
  match c with
  | 0 => ![0, 1, 0, 1]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![1, 0, 1, 0]

/-- The rows of a position with six field rows. -/
def rhoA (c : Fin 3) : (Fin 2 ⊕ Fin 4) ⊕ (Fin 6 ⊕ Fin 0) → Fin 12 :=
  Sum.elim (Sum.elim (topRow c) (lowRow c))
    (Sum.elim (fun i => ⟨6 + i.val, by omega⟩) fun i => i.elim0)

/-- The rows of a position with five field rows and one further row. -/
def rhoB (c : Fin 3) : (Fin 2 ⊕ Fin 4) ⊕ (Fin 5 ⊕ Fin 1) → Fin 12 :=
  Sum.elim (Sum.elim (topRow c) (lowRow c)) (Sum.elim (fun i => ⟨6 + i.val, by omega⟩) fun _ => 11)

theorem rhoA_bij : ∀ c, Function.Bijective (rhoA c) := by decide +kernel

theorem rhoB_bij : ∀ c, Function.Bijective (rhoB c) := by decide +kernel

theorem rows_lt : ∀ (c : Fin 3) (x : Fin 2 ⊕ Fin 4),
    (Sum.elim (topRow c) (lowRow c) x).val < 6 := by decide +kernel

theorem rows_inj : ∀ c : Fin 3, Function.Injective (Sum.elim (topRow c) (lowRow c)) := by
  decide +kernel

theorem top_dig : ∀ (c : Fin 3) (m : Fin 2), ((topRow c m).val * 2 + c.val) % 3 = 2 := by
  decide +kernel

theorem low_dig : ∀ (c : Fin 3) (i : Fin 4),
    ((lowRow c i).val * 2 + c.val) % 3 = (lowDig c i).val := by decide +kernel

def resC (p : Fin 512) : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The response element under row `r` of position `p`. -/
def elemOf (p : Fin 512) (r : Fin 12) : Fin 1024 :=
  ⟨(r.val * 512 + p.val) / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩

/-- The field element under field row `i` of position `p`. -/
def fElem (p : Fin 512) (nF : ℕ) (i : Fin nF) : Fin (30 + 300) :=
  ⟨(64 * i.val + p.val / 8) % 330, Nat.mod_lt _ (by norm_num)⟩

def dOf (p : Fin 512) : Fin 8 := ⟨p.val % 8, Nat.mod_lt _ (by norm_num)⟩

theorem resp_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (p : Fin 512) (r : Fin 12)
    (hr : r.val < 6) (dg : ℕ) (hd : (r.val * 2 + p.val) % 3 = dg) :
    rowCell bl (mkWit (y2 s a2) φ) p r = fun j => digit 16 3 (y2 s a2 (elemOf p r) j) dg := by
  funext j
  have hp := p.isLt
  have hlt : r.val * 512 + p.val < 3072 := by omega
  rw [rowCell_resp bl _ p r hlt j]
  have e1 : (⟨(r.val * 512 + p.val) / 3, by omega⟩ : Fin 1024) = elemOf p r :=
    Fin.ext (by
      unfold elemOf
      simp only
      omega)
  have e2 : (r.val * 512 + p.val) % 3 = dg := by omega
  rw [e2]
  exact congrArg (fun e => digit 16 3 (y2 s a2 e j) dg) e1

theorem hT_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2) :
    rowCell bl (mkWit (y2 s a2) φ) p (topRow (resC p) m) =
      fun j => digit 16 3 (y2 s a2 (elemOf p (topRow (resC p) m)) j) 2 := by
  have h := top_dig (resC p) m
  have hc : (resC p).val = p.val % 3 := rfl
  have hr : (topRow (resC p) m).val < 6 := rows_lt (resC p) (Sum.inl m)
  have hd : ((topRow (resC p) m).val * 2 + p.val) % 3 = 2 := by omega
  exact resp_row bl s φ a2 p _ hr 2 hd

theorem hL_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4) :
    rowCell bl (mkWit (y2 s a2) φ) p (lowRow (resC p) i) =
      fun j => digit 16 3 (y2 s a2 (elemOf p (lowRow (resC p) i)) j) (lowDig (resC p) i).val := by
  have h := low_dig (resC p) i
  have hc : (resC p).val = p.val % 3 := rfl
  have hr : (lowRow (resC p) i).val < 6 := rows_lt (resC p) (Sum.inr i)
  have hd : ((lowRow (resC p) i).val * 2 + p.val) % 3 = (lowDig (resC p) i).val := by omega
  exact resp_row bl s φ a2 p _ hr _ hd

theorem elem_inj (p : Fin 512) (c : Fin 3) : Function.Injective
    (Sum.elim (fun m => elemOf p (topRow c m)) fun i => elemOf p (lowRow c i)) := by
  intro x y h
  have e : ∀ x, Sum.elim (fun m => elemOf p (topRow c m)) (fun i => elemOf p (lowRow c i)) x =
      elemOf p (Sum.elim (topRow c) (lowRow c) x) := by
    rintro (m | i) <;> rfl
  rw [e, e] at h
  have hx := rows_lt c x
  have hy := rows_lt c y
  have hp := p.isLt
  have h' : ((Sum.elim (topRow c) (lowRow c) x).val * 512 + p.val) / 3 % 1024 =
      ((Sum.elim (topRow c) (lowRow c) y).val * 512 + p.val) / 3 % 1024 := congrArg Fin.val h
  exact rows_inj c (Fin.ext (by omega))

theorem fElem_inj (p : Fin 512) (nF : ℕ) (h : ∀ i : Fin nF, 64 * i.val + p.val / 8 < 330) :
    Function.Injective (fElem p nF) := by
  intro x y hxy
  have hx := h x
  have hy := h y
  have h' : (64 * x.val + p.val / 8) % 330 = (64 * y.val + p.val / 8) % 330 :=
    congrArg Fin.val hxy
  exact Fin.ext (by omega)

theorem hF_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (nF : ℕ) (i : Fin nF)
    (h : 64 * i.val + p.val / 8 < 330) (r : Fin 12) (hr : r.val = 6 + i.val) :
    rowCell bl (mkWit (y2 s a2) φ) p r = fCell (dOf p) (fldOf φ (fElem p nF i)) := by
  funext j
  have hp := p.isLt
  have h1 : 3072 ≤ r.val * 512 + p.val := by omega
  have h2 : r.val * 512 + p.val < 5712 := by omega
  rw [rowCell_fld bl _ p r h1 h2 j]
  have e1 : (⟨(r.val * 512 + p.val - 3072) / 8, by omega⟩ : Fin (30 + 300)) = fElem p nF i :=
    Fin.ext (by
      unfold fElem
      simp only
      omega)
  have e2 : (r.val * 512 + p.val - 3072) % 8 = (dOf p).val := by
    unfold dOf
    simp only
    omega
  rw [e2]
  exact congrArg (fun e => digit 16 8 (fieldRep 16 8 (fldOf φ e j)) (dOf p).val) e1

/-- The binary cell of position `p`, `80 ≤ p < 272`. -/
def binCell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (p : Fin 512) (β : Bins)
    (j : Fin 128) : ℤ :=
  digit 2 32 (fieldRep 2 32 (binOf β (bl (⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩, j)).1))
    (bl (⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩, j)).2.val

theorem bin_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (hp1 : 80 ≤ p.val)
    (hp2 : p.val < 272) (r : Fin 12) (hr : r.val = 11) :
    rowCell bl (mkWit (y2 s a2) φ) p r = binCell bl p (φ.1.2, φ.2.2) := by
  funext j
  have h1 : 5712 ≤ r.val * 512 + p.val := by omega
  have h2 : r.val * 512 + p.val < 5904 := by omega
  rw [rowCell_bin bl _ p r h1 h2 j]
  have e1 : (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩ : Fin 192) =
      ⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (by
    simp only
    omega)
  exact congrArg (fun e => digit 2 32 (fieldRep 2 32 (binOf (φ.1.2, φ.2.2) (bl (e, j)).1))
    (bl (e, j)).2.val) e1

theorem zero_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (hp : 272 ≤ p.val) (r : Fin 12)
    (hr : r.val = 11) : rowCell bl W p r = fun _ => 0 :=
  funext fun j => rowCell_zero bl W p r (by omega) j

theorem rv_zero (k : Fin 128) (m : Fin 128 → ℤ) : rv k m (fun _ => 0) = 0 := by
  have e : ∀ x, pack128.pack (fun _ => (0 : ℤ)) x = 0 := fun x => by
    rw [pack128_pack]
    simp only [pack, mul_zero, sum_const_zero]
  unfold rv nega
  refine sum_eq_zero fun i _ => ?_
  have h : aligned (pack128.pack fun _ => 0) k i = 0 := by
    unfold aligned
    split_ifs
    · exact e _
    · rw [e, neg_zero]
  rw [h, mul_zero]

/-! ### The constants of `hr/params.txt` and of the kernel facts are the same numbers -/

theorem psiN_same : (Pi3.psiN 43 : ℚ) / 2 ^ 52 = 3245273637605977 / 2251799813685248 ∧
    (Pi3.psiN 46 : ℚ) / 2 ^ 52 = 7034040918126361 / 4503599627370496 ∧
    (Pi3.psiN 47 : ℚ) / 2 ^ 52 = 7254530164122609 / 4503599627370496 := by
  norm_num [Pi3.psiN]

theorem bin46_same : ∀ k : Fin 128,
    binTable46.getD k.val 0 = (Pi3.binN 46 k.val : ℚ) / 2 ^ 52 := by decide +kernel

theorem bin47_same : ∀ k : Fin 128,
    binTable47.getD k.val 0 = (Pi3.binN 47 k.val : ℚ) / 2 ^ 52 := by decide +kernel

/-- The moment of the binary row (`TopRows.binary_row_bound`) over the answers of the model. -/
theorem bin_moment (hn : ℕ) (hhn : hn = 46 ∨ hn = 47) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (b : Fin 128 → ℤ) (hb : ∀ j, b j = 0 ∨ b j = -1) (k : Fin 128) :
    ∑ c : Fin (2 ^ 129), Real.exp (σ * ((hn : ℝ) / 1000) * ((rv k (mask31 c.val) b : ℤ) : ℝ)) ≤
      2 ^ 129 * ((Pi3.binN hn k.val : ℝ) / 2 ^ 52) := by
  unfold rv
  rcases hhn with rfl | rfl
  · have h := binary_row_bound (h := 46 / 1000) (tbl := binTable46) (Or.inr (Or.inl rfl)) hσ b hb k
    rw [bin46_same k] at h
    have e := mask31_sum'
      (fun c => Real.exp (σ * ((46 / 1000 : ℚ) : ℝ) * ((nega c (pack128.pack b) k : ℤ) : ℝ)))
    have e46 : ((46 / 1000 : ℚ) : ℝ) = ((46 : ℕ) : ℝ) / 1000 := by norm_num
    rw [e46] at e h
    refine (le_of_eq e).trans (mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity))
    norm_num
  · have h := binary_row_bound (h := 47 / 1000) (tbl := binTable47) (Or.inr (Or.inr rfl)) hσ b hb k
    rw [bin47_same k] at h
    have e := mask31_sum'
      (fun c => Real.exp (σ * ((47 / 1000 : ℚ) : ℝ) * ((nega c (pack128.pack b) k : ℤ) : ℝ)))
    have e47 : ((47 / 1000 : ℚ) : ℝ) = ((47 : ℕ) : ℝ) / 1000 := by norm_num
    rw [e47] at e h
    refine (le_of_eq e).trans (mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity))
    norm_num

/-! ### One coefficient of one position, both directions -/

/-- L2 passes, the L3 masks are in the cylinders `0..7`, and coefficient `k` of position `p` fails
the L3 range test. -/
def badAt (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512) (k : Fin 128)
    (w : Om3) : Prop :=
  ok2 s w.1.2 ∧ Early w.2.1 ∧ ¬(-528 ≤ y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k ∧
    y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k ≤ 495)

theorem class_both (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (s : S2) (p : Fin 512) (k : Fin 128) {nF nb : ℕ}
    (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (hfe : Function.Injective fe) (d : Fin 8)
    (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (hT : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
        fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
        fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nF),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) = fCell d (fldOf φ (fe i)))
    (hB : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nb),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) = bcell i (φ.1.2, φ.2.2))
    (hn : ℕ) (hhn : hn = 43 ∨ hn = 46 ∨ hn = 47) (rows : ℕ) (hr : 4 + nF = rows) (cp cm : ℕ)
    (Bn : ℝ)
    (hBn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ (i : Fin nb) (β : Bins), ∑ c : Fin (2 ^ 129),
      Real.exp (σ * ((hn : ℝ) / 1000) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)) ≤
        2 ^ 129 * Bn)
    (hKu : ∀ t : ℕ, (Pi3.upN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp ((hn : ℝ) / 1000 * ((t : ℝ) - (496 * rows + 512 : ℕ))) ≤
        (cp : ℝ) / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ))
    (hKl : ∀ t : ℕ, (Pi3.loN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (-((hn : ℝ) / 1000) * ((t : ℝ) - (496 * rows - 513 : ℕ))) ≤
        (cm : ℝ) / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ)) :
    uPr Om3 (badAt bl s p k) ≤ (2 ^ 32 / qR) ^ (62 * nF) * (((cp : ℝ) + cm) / 2 ^ 100) *
      ((Pi3.psiN hn : ℝ) / 2 ^ 52 * Bn ^ nb) := by
  obtain ⟨hq, Ψq, hh, e1, e2⟩ : ∃ hq Ψq : ℚ,
      ((hq, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
        (hq, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
        (hq, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496)) ∧
      (hq : ℝ) = (hn : ℝ) / 1000 ∧ (Ψq : ℝ) = (Pi3.psiN hn : ℝ) / 2 ^ 52 := by
    rcases hhn with rfl | rfl | rfl
    · exact ⟨43 / 1000, 3245273637605977 / 2251799813685248, Or.inl rfl, by norm_num,
        by norm_num [Pi3.psiN]⟩
    · exact ⟨46 / 1000, 7034040918126361 / 4503599627370496, Or.inr (Or.inl rfl), by norm_num,
        by norm_num [Pi3.psiN]⟩
    · exact ⟨47 / 1000, 7254530164122609 / 4503599627370496, Or.inr (Or.inr rfl), by norm_num,
        by norm_num [Pi3.psiN]⟩
  have hh0 : (0 : ℝ) ≤ (hn : ℝ) / 1000 := by positivity
  have hup := class_bound bl s p k ρ eT eL heI δ fe hfe d bcell hT hL hF hB hh 1 (Or.inl rfl) 496
    ((2 ^ 32 / qR) ^ (62 * nF) * ((cp : ℝ) / 2 ^ 100)) Bn
    (mul_nonneg (rho_nonneg _) (by positivity))
    (fun i β => by
      rw [e1]
      exact hBn _ (Or.inl Int.cast_one) i β)
    (by
      rw [e1]
      exact Xc_up K nF rows hr k δ d _ _ hh0 (by positivity) hKu)
  have hlo := class_bound bl s p k ρ eT eL heI δ fe hfe d bcell hT hL hF hB hh (-1) (Or.inr rfl) 529
    ((2 ^ 32 / qR) ^ (62 * nF) * ((cm : ℝ) / 2 ^ 100)) Bn
    (mul_nonneg (rho_nonneg _) (by positivity))
    (fun i β => by
      rw [e1]
      exact hBn _ (Or.inr (by norm_num)) i β)
    (by
      rw [e1]
      exact Xc_lo K nF rows hr k δ d _ _ (by positivity) hKl)
  rw [e2] at hup hlo
  have hcov : ∀ w : Om3, badAt bl s p k w →
      (ok2 s w.1.2 ∧ Early w.2.1 ∧ (496 : ℤ) ≤ 1 * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) ∨
      (ok2 s w.1.2 ∧ Early w.2.1 ∧
        (529 : ℤ) ≤ -1 * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) := by
    rintro w ⟨h1, h2, h3⟩
    by_cases h4 : (496 : ℤ) ≤ y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k
    · exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inr ⟨h1, h2, by omega⟩
  refine ((uPr_le_add_of_imp hcov).trans (add_le_add hup hlo)).trans (le_of_eq ?_)
  ring

/-! ### The cost of the field digits -/

theorem rho6 (K : Pi3.Pi3Kernel) : (2 ^ 32 / qR) ^ 372 ≤ (Pi3.r6 : ℝ) / 10 ^ 8 := by
  have h := (Nat.cast_le (α := ℝ)).mpr K.r6_spec
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hQ : (Pi3.Q : ℝ) = qR := by
    unfold Pi3.Q qR
    norm_num
  rw [hQ] at h
  have hq : (0 : ℝ) < qR := by
    unfold qR
    norm_num
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hq _) (by norm_num)]
  exact h

theorem rho5 (K : Pi3.Pi3Kernel) : (2 ^ 32 / qR) ^ 310 ≤ (Pi3.r5 : ℝ) / 10 ^ 8 := by
  have h := (Nat.cast_le (α := ℝ)).mpr K.r5_spec
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hQ : (Pi3.Q : ℝ) = qR := by
    unfold Pi3.Q qR
    norm_num
  rw [hQ] at h
  have hq : (0 : ℝ) < qR := by
    unfold qR
    norm_num
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hq _) (by norm_num)]
  exact h

/-! ### The three classes of positions -/

/-- A position with six field rows (`p < 80`), `h = 0.043`. -/
def bA (k : ℕ) : ℝ :=
  (Pi3.r6 : ℝ) / 10 ^ 8 * ((((Pi3.cst k).2.1 : ℝ) + ((Pi3.cst k).2.2.1 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN 43 : ℝ) / 2 ^ 52)

/-- A position with five field rows and the binary row (`80 ≤ p < 272`), `h = 0.046` or
`0.047`. -/
def bB (k : ℕ) : ℝ :=
  (Pi3.r5 : ℝ) / 10 ^ 8 *
    ((((Pi3.cst k).2.2.2.1 : ℝ) + ((Pi3.cst k).2.2.2.2.1 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN (Pi3.cst k).1 : ℝ) / 2 ^ 52 * ((Pi3.binN (Pi3.cst k).1 k : ℝ) / 2 ^ 52))

/-- A position with five field rows and a zero row (`272 ≤ p`), `h = 0.047`. -/
def bC (k : ℕ) : ℝ :=
  (Pi3.r5 : ℝ) / 10 ^ 8 *
    ((((Pi3.cst k).2.2.2.2.2.1 : ℝ) + ((Pi3.cst k).2.2.2.2.2.2 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN 47 : ℝ) / 2 ^ 52)

theorem classA (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp : p.val < 80) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤ bA k.val := by
  have hK := K.coeff_sound k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoA_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 6)
    (fElem_inj p 6 fun i => by have := i.isLt; omega) (dOf p) (fun i _ _ => i.elim0)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 6 i (by have := i.isLt; omega) _ rfl)
    (fun φ a2 i => i.elim0) 43 (Or.inl rfl) 10 rfl (Pi3.cst k.val).2.1 (Pi3.cst k.val).2.2.1 1
    (fun σ hσ i β => i.elim0) (fun t => (hK t).1.1) (fun t => (hK t).1.2)).trans ?_
  rw [show 62 * 6 = 372 from rfl, pow_zero, mul_one]
  unfold bA
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho6 K) (by positivity))
    (by positivity)

theorem classB (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp1 : 80 ≤ p.val) (hp2 : p.val < 272) (k : Fin 128) :
    uPr Om3 (badAt bl s p k) ≤ bB k.val := by
  have hK := K.coeff_sound k.val k.isLt
  have h1 := K.h1_spec k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoB_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 5)
    (fElem_inj p 5 fun i => by have := i.isLt; have := p.isLt; omega) (dOf p)
    (fun _ β => binCell bl p β)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 5 i (by have := i.isLt; have := p.isLt; omega) _ rfl)
    (fun φ a2 i => bin_row bl s p φ a2 hp1 hp2 _ rfl) (Pi3.cst k.val).1 (Or.inr h1) 9 rfl
    (Pi3.cst k.val).2.2.2.1 (Pi3.cst k.val).2.2.2.2.1
    ((Pi3.binN (Pi3.cst k.val).1 k.val : ℝ) / 2 ^ 52)
    (fun σ hσ i β => bin_moment _ h1 σ hσ _ (fun j => bin_digit _ _) k)
    (fun t => (hK t).2.1.1) (fun t => (hK t).2.1.2)).trans ?_
  rw [show 62 * 5 = 310 from rfl, pow_one]
  unfold bB
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho5 K) (by positivity))
    (by positivity)

theorem classC (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp : 272 ≤ p.val) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤ bC k.val := by
  have hK := K.coeff_sound k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoB_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 5)
    (fElem_inj p 5 fun i => by have := i.isLt; have := p.isLt; omega) (dOf p)
    (fun _ _ _ => 0)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 5 i (by have := i.isLt; have := p.isLt; omega) _ rfl)
    (fun φ a2 i => zero_row bl _ p hp _ rfl) 47 (Or.inr (Or.inr rfl)) 9 rfl
    (Pi3.cst k.val).2.2.2.2.2.1 (Pi3.cst k.val).2.2.2.2.2.2 1
    (fun σ hσ i β => by
      simp only [rv_zero, Int.cast_zero, mul_zero, Real.exp_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, le_refl])
    (fun t => (hK t).2.2.1) (fun t => (hK t).2.2.2)).trans ?_
  rw [show 62 * 5 = 310 from rfl, one_pow, mul_one]
  unfold bC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho5 K) (by positivity))
    (by positivity)

theorem pos_bound (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (s : S2) (p : Fin 512) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤
      if p.val < 80 then bA k.val else if p.val < 272 then bB k.val else bC k.val := by
  split_ifs with h1 h2
  · exact classA K bl s p h1 k
  · exact classB K bl s p (by omega) h2 k
  · exact classC K bl s p (by omega) k

/-! ### The sum over positions and coefficients -/

theorem sum_classes (a b c : ℝ) :
    ∑ p : Fin 512, (if p.val < 80 then a else if p.val < 272 then b else c) =
      80 * a + 192 * b + 240 * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 80 then a else if i < 272 then b else c) 512,
    range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 80 by norm_num) (show 80 ≤ 512 by norm_num),
    ← sum_Ico_consecutive _ (show 80 ≤ 272 by norm_num) (show 272 ≤ 512 by norm_num)]
  have h1 : ∑ i ∈ Ico 0 80, (if i < 80 then a else if i < 272 then b else c) = 80 * a := by
    have e : ∀ i ∈ Ico 0 80, (if i < 80 then a else if i < 272 then b else c) = a :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  have h2 : ∑ i ∈ Ico 80 272, (if i < 80 then a else if i < 272 then b else c) = 192 * b := by
    have e : ∀ i ∈ Ico 80 272, (if i < 80 then a else if i < 272 then b else c) = b :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  have h3 : ∑ i ∈ Ico 272 512, (if i < 80 then a else if i < 272 then b else c) = 240 * c := by
    have e : ∀ i ∈ Ico 272 512, (if i < 80 then a else if i < 272 then b else c) = c :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  rw [h1, h2, h3]
  ring

theorem term_eq (k : ℕ) : Pi3.term k =
    80 * Pi3.psiN 43 * Pi3.r6 * ((Pi3.cst k).2.1 + (Pi3.cst k).2.2.1) * 2 ^ 52 +
      192 * Pi3.psiN (Pi3.cst k).1 * Pi3.binN (Pi3.cst k).1 k * Pi3.r5 *
        ((Pi3.cst k).2.2.2.1 + (Pi3.cst k).2.2.2.2.1) +
      240 * Pi3.psiN 47 * Pi3.r5 * ((Pi3.cst k).2.2.2.2.2.1 + (Pi3.cst k).2.2.2.2.2.2) *
        2 ^ 52 := by
  unfold Pi3.term
  generalize Pi3.cst k = c
  obtain ⟨h1, cp0, cm0, cp1, cm1, cp2, cm2⟩ := c
  rfl

theorem sum_positions (k : Fin 128) :
    ∑ p : Fin 512, (if p.val < 80 then bA k.val else if p.val < 272 then bB k.val else bC k.val) =
      (Pi3.term k.val : ℝ) / (2 ^ 204 * 10 ^ 8) := by
  rw [sum_classes, term_eq]
  unfold bA bB bC
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- A mask of L3 falls outside the cylinders `0..7` with probability at most `lateW / 2^98`. -/
theorem late_row (r : Fin 12) :
    uPr Om3 (fun w => ¬earlyM (mask31 (w.2.1 r).val)) ≤ (Pi3.lateW : ℝ) / 2 ^ 98 := by
  have h3 : Bal (fun ω : Fin 12 → Fin (2 ^ 129) => ω r) :=
    bal_eval (W := fun _ : Fin 12 => Fin (2 ^ 129)) r
  have h2 : Bal (fun a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) => a.1 r) :=
    Bal.comp (g := fun ω : Fin 12 → Fin (2 ^ 129) => ω r)
      (f := (Prod.fst : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) → _)) h3 bal_fst
  have hb : Bal (fun w : Om3 => w.2.1 r) :=
    Bal.comp (g := fun a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) => a.1 r)
      (f := (Prod.snd : Om3 → _)) h2 bal_snd
  have h := hb.uPr (fun c : Fin (2 ^ 129) => ¬earlyM (mask31 c.val))
  refine (le_of_eq h).trans ?_
  have e : ∀ c : Fin (2 ^ 129), ind (¬earlyM (mask31 c.val)) =
      if earlyM (mask31 c.val) then (0 : ℝ) else 1 := fun c => by
    by_cases hc : earlyM (mask31 c.val)
    · rw [ind_false (not_not.mpr hc)]
      simp only [hc, ↓reduceIte]
    · rw [ind_true hc]
      simp only [hc, ↓reduceIte]
  rw [uPr_eq_ind, sum_congr rfl fun c _ => e c, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right late_mask (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ 129 = 2 ^ 31 * 2 ^ 98 by norm_num, mul_div_mul_left _ _ (by positivity)]

/-- **The L3 row.** For every layout of the binary cells and every `S_2`, the probability that
the L2 attempt passes and the L3 attempt fails its range test is at most `0.119194`. The only
hypothesis is the structure of kernel facts of `Pi3Rows.lean`. -/
theorem row3 (K : Pi3.Pi3Kernel) : Row3 0.119194 := by
  intro bl s
  change uPr Om3 (fun w => ok2 s w.1.2 ∧ ¬ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2) ≤ _
  have hcov : ∀ w : Om3, (ok2 s w.1.2 ∧ ¬ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2) →
      (∃ r : Fin 12, ¬earlyM (mask31 (w.2.1 r).val)) ∨
        ∃ p : Fin 512, ∃ k : Fin 128, badAt bl s p k w := by
    rintro w ⟨h1, h2⟩
    by_cases hE : Early w.2.1
    · right
      by_contra hcon
      refine h2 fun p k => ?_
      by_contra h3
      exact hcon ⟨p, k, h1, hE, h3⟩
    · left
      unfold Early at hE
      exact not_forall.mp hE
  have hlate : uPr Om3 (fun w => ∃ r : Fin 12, ¬earlyM (mask31 (w.2.1 r).val)) ≤
      12 * ((Pi3.lateW : ℝ) / 2 ^ 98) := by
    refine (uPr_exists_le fun (r : Fin 12) (w : Om3) => ¬earlyM (mask31 (w.2.1 r).val)).trans
      ((sum_le_sum fun r _ => late_row r).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hpos : uPr Om3 (fun w => ∃ p : Fin 512, ∃ k : Fin 128, badAt bl s p k w) ≤
      ∑ k : Fin 128, (Pi3.term k.val : ℝ) / (2 ^ 204 * 10 ^ 8) := by
    refine (uPr_exists_le fun (p : Fin 512) (w : Om3) => ∃ k : Fin 128, badAt bl s p k w).trans ?_
    refine (sum_le_sum fun p _ =>
      (uPr_exists_le fun (k : Fin 128) (w : Om3) => badAt bl s p k w).trans
        (sum_le_sum fun k _ => pos_bound K bl s p k)).trans (le_of_eq ?_)
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_positions k
  refine ((uPr_le_add_of_imp hcov).trans (add_le_add hlate hpos)).trans ?_
  have hT := K.total_le
  rw [ksum_fin] at hT
  have hR := (Nat.cast_le (α := ℝ)).mpr hT
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at hR
  rw [← sum_div]
  generalize (∑ k : Fin 128, (Pi3.term k.val : ℝ)) = S at hR ⊢
  generalize (Pi3.lateW : ℝ) = L at hR ⊢
  have e : 12 * (L / 2 ^ 98) + S / (2 ^ 204 * 10 ^ 8) =
      (S * 10 ^ 6 + 12 * L * 2 ^ 106 * 10 ^ 14) / (2 ^ 204 * 10 ^ 14) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  refine hR.trans (le_of_eq ?_)
  norm_num

end L3Row


#print axioms L3Row.row3
#print axioms L3Row.rowGF_count
#print axioms L3Row.early_mask_sum
#print axioms L3Row.late_mask
#print axioms L3Row.fRow_le
#print axioms L3Row.X_up
#print axioms L3Row.X_lo
#print axioms L3Row.top_moment
#print axioms L3Row.hazard_avg
#print axioms L3Row.link_value
#print axioms L3Row.class_bound
#print axioms L3Row.class_both
#print axioms L3Row.psiN_same
#print axioms L3Row.bin46_same
#print axioms L3Row.bin47_same

