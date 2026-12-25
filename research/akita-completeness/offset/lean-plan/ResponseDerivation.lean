import Mathlib

/-! `completeness-final.md` Lemma 1.1 with the response offsets `o^(2)` to `o^(5)` derived: the
model `C1DerivedR` in which the `Z_q` offsets and the response window offsets of every attempt
preview are read from one offset oracle `H_off` at side digests of absorbed prefixes
(`soundness-final.md` E0, E1, E6), and the transfer of the abort bound from `C1Ideal`.

`lean-check.sh` checks single files, so this file restates, with identical text, lines 11 to 4037
of `offset/lean-plan/Layout.lean`. `responsederivation/build.sh` copies them. -/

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

/-- **Assembly, model M (Theorem 8.1).** For a model with derived offsets over an ideal model
that satisfies the ideal bound, the one-sided transfer of `completeness-final.md` Lemma 1.1
(`hT`, slice 13) gives `AbortBound`. -/
theorem abortBound_of_transfer (M : DerivedChainModel) (hI : AbortBoundIdeal M.toFoldChainModel)
    (hT : ∀ x : M.Request,
      uPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
          (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none)
        ≤ uPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none)
          + epsSamp + epsColl) :
    AbortBound M := by
  intro x _
  have h1 := hI x
  rw [uniformPr_eq_uPr] at h1
  refine (uniformPr_eq_uPr _).trans_le ?_
  linarith [hT x]

/-! ## Lemma 1.1, tools: adaptive reads of a uniform table

`fibre_adaptive` is lazy sampling on an eager table: a reader that makes its reads at keys that
depend only on earlier answers, and whose keys are pairwise distinct for the answer vector `w`,
sees `w` on exactly `card (K → V) / card (ι → V)` tables. `uPr_comp_good` and
`uPr_comp_le_good` turn this count into statements about probabilities. -/

theorem Bal.card_mul {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Bal f) (y : β) :
    #(univ.filter fun x => f x = y) * Fintype.card β = Fintype.card α := by
  obtain ⟨c, _, h⟩ := hf
  have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun x _ => mem_univ _
  simp only [h, sum_const, card_univ, smul_eq_mul] at h0
  rw [h y, h0, mul_comm]

theorem uPr_not {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) :
    uPr α (fun a => ¬ A a) = 1 - uPr α A := by
  rw [← unif_Pr, ← unif_Pr, Chain.FinProb.Pr_not]

/-- If every point of `G` has a fibre of the balanced size under `R`, then an event inside `G`
has the same probability before and after `R`. -/
theorem uPr_comp_good {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] {R : α → β}
    {G : β → Prop}
    (hG : ∀ y, G y → #(univ.filter fun x => R x = y) * Fintype.card β = Fintype.card α)
    (C : β → Prop) (hC : ∀ y, C y → G y) : uPr α (fun x => C (R x)) = uPr β C := by
  have h0 := card_eq_sum_card_fiberwise (f := R) (s := univ.filter fun x => C (R x))
    (t := univ.filter C) fun x hx => by simpa using hx
  have h3 : ∀ y ∈ univ.filter C,
      #((univ.filter fun x => C (R x)).filter fun x => R x = y)
        = #(univ.filter fun x => R x = y) := by
    intro y hy
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [hx]; exact hy, hx⟩
  have key : #(univ.filter fun x => C (R x)) * Fintype.card β
      = #(univ.filter C) * Fintype.card α := by
    rw [h0, sum_congr rfl h3, sum_mul,
      sum_congr rfl fun y hy => hG y (hC y (by simpa using hy)), sum_const, smul_eq_mul]
  rw [uPr_def, uPr_def, div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]
  exact_mod_cast key

/-- The one-sided form: an event after `R` costs at most its probability under the uniform law
plus the probability, under the uniform law, of leaving `G`. -/
theorem uPr_comp_le_good {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {R : α → β} {G : β → Prop}
    (hG : ∀ y, G y → #(univ.filter fun x => R x = y) * Fintype.card β = Fintype.card α)
    (A : β → Prop) : uPr α (fun x => A (R x)) ≤ uPr β A + uPr β (fun y => ¬ G y) := by
  have h1 : uPr α (fun x => A (R x))
      ≤ uPr α (fun x => A (R x) ∧ G (R x)) + uPr α (fun x => ¬ G (R x)) :=
    uPr_le_add_of_imp fun x hx => by
      by_cases hg : G (R x)
      · exact Or.inl ⟨hx, hg⟩
      · exact Or.inr hg
  have h2 : uPr α (fun x => A (R x) ∧ G (R x)) = uPr β (fun y => A y ∧ G y) :=
    uPr_comp_good hG (fun y => A y ∧ G y) fun y hy => hy.2
  have h3 : uPr α (fun x => G (R x)) = uPr β G := uPr_comp_good hG G fun y hy => hy
  have h4 : uPr β (fun y => A y ∧ G y) ≤ uPr β A := uPr_mono fun y hy => hy.1
  have h5 : uPr α (fun x => ¬ G (R x)) = uPr β (fun y => ¬ G y) := by
    rw [uPr_not (fun x => G (R x)), h3, uPr_not G]
  linarith

/-- `uPr_comp_le_good` for a table read by a map that depends on a parameter. -/
theorem uPr_param_le_good {π T β : Type} [Fintype π] [Fintype T] [Fintype β] [Nonempty π]
    [Nonempty T] [Nonempty β] (R : π → T → β) (G : π → β → Prop)
    (hG : ∀ p y, G p y → #(univ.filter fun F => R p F = y) * Fintype.card β = Fintype.card T)
    (A : π × β → Prop) :
    uPr (π × T) (fun x => A (x.1, R x.1 x.2))
      ≤ uPr (π × β) A + uPr (π × β) (fun y => ¬ G y.1 y.2) := by
  refine uPr_comp_le_good (R := fun x : π × T => (x.1, R x.1 x.2))
    (G := fun y : π × β => G y.1 y.2) ?_ A
  rintro ⟨p0, y0⟩ hy
  have h : ∀ S : Finset (π × T), (∀ x, x ∈ S ↔ (x.1, R x.1 x.2) = (p0, y0)) →
      #S = #(univ.filter fun F => R p0 F = y0) := by
    intro S hS
    have h1 : S = ({p0} : Finset π) ×ˢ (univ.filter fun F => R p0 F = y0) := by
      ext ⟨p, F⟩
      rw [hS]
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨rfl, h2⟩
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨rfl, h2⟩
    rw [h1, card_product, card_singleton, one_mul]
  rw [h _ fun x => by simp, Fintype.card_prod, Fintype.card_prod, ← hG p0 y0 hy]
  ring

/-- Reading a table at the points of an injective family is balanced. -/
theorem bal_comp_inj {K ι V : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype V] [Nonempty V]
    (e : ι → K) (he : Function.Injective e) : Bal (fun F : K → V => fun i => F (e i)) := by
  let E1 : ι ⊕ ↥(Set.range e)ᶜ ≃ K :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E : (K → V) ≃ (ι → V) × (↥(Set.range e)ᶜ → V) :=
    (Equiv.arrowCongr E1.symm (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h : (fun F : K → V => fun i => F (e i)) = fun F => (E F).1 := by
    funext F i
    simp [E, E1, Equiv.sumArrowEquivProdArrow]
  rw [h]
  exact (bal_fst (α := ι → V) (β := ↥(Set.range e)ᶜ → V)).comp (bal_equiv E)

/-- **Lazy sampling on an eager table.** `R F` is the vector of answers that a reader gets from
the table `F` when read `i` is made at the key `k i w`, a function of the answers `w` of reads
of smaller rank. If the keys are pairwise distinct for `w`, the number of tables on which the
reader sees `w` is the balanced one. -/
theorem fibre_adaptive {K V ι : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Fintype ι] [DecidableEq ι]
    (R : (K → V) → ι → V) (k : ι → (ι → V) → K) (rank : ι → ℕ)
    (hR : ∀ F i, R F i = F (k i (R F)))
    (hk : ∀ i w w', (∀ j, rank j < rank i → w j = w' j) → k i w = k i w')
    (w : ι → V) (hw : Function.Injective fun i => k i w) :
    #(univ.filter fun F => R F = w) * Fintype.card (ι → V) = Fintype.card (K → V) := by
  have heq : ∀ F, R F = w ↔ (fun i => F (k i w)) = w := by
    intro F
    constructor
    · intro h
      funext i
      have h1 := hR F i
      rw [h] at h1
      exact h1.symm
    · intro h
      have h1 : ∀ n i, rank i < n → R F i = w i := by
        intro n
        induction n with
        | zero => intro i hi; omega
        | succ n ih =>
          intro i hi
          rw [hR F i, hk i (R F) w fun j hj => ih j (by omega)]
          exact congrFun h i
      funext i
      exact h1 (rank i + 1) i (Nat.lt_succ_self _)
  simp only [heq]
  convert (bal_comp_inj (fun i => k i w) hw).card_mul w

/-- A map that acts on every coordinate by one balanced map is balanced. -/
theorem bal_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] {φ : α → β}
    (h : Bal φ) :
    Bal (fun (u : ι → α) => fun i => φ (u i)) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ Fintype.card ι, pow_pos hc _, fun y => ?_⟩
  have h1 : (univ.filter fun u : ι → α => (fun i => φ (u i)) = y)
      = Fintype.piFinset fun i => univ.filter fun a => φ a = y i := by
    ext u
    simp [funext_iff, Fintype.mem_piFinset]
  have h2 : #(Fintype.piFinset fun i => univ.filter fun a => φ a = y i) = c ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp [h]
  rw [← h2, ← h1]
  congr!

/-- A derivation whose value at `i` reads only values of smaller rank reaches its fixed point
after as many passes as there are ranks. -/
theorem iterate_fix {ι Z : Type} (step : (ι → Z) → ι → Z) (rk : ι → ℕ)
    (hstep : ∀ v v' i, (∀ j, rk j < rk i → v j = v' j) → step v i = step v' i)
    (n : ℕ) (hn : ∀ i, rk i < n) (v0 : ι → Z) : step (step^[n] v0) = step^[n] v0 := by
  have claim : ∀ t i, rk i < t → step^[t + 1] v0 i = step^[t] v0 i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      have e1 : step^[t + 1 + 1] v0 = step (step^[t + 1] v0) :=
        Function.iterate_succ_apply' step (t + 1) v0
      have e2 : step^[t + 1] v0 = step (step^[t] v0) := Function.iterate_succ_apply' step t v0
      rw [e1]
      conv_rhs => rw [e2]
      exact hstep _ _ i fun j hj => ih j (by omega)
  funext i
  have h := claim n i (hn i)
  rw [Function.iterate_succ_apply'] at h
  exact h

/-! ## The side digest chain and its collisions -/

/-- The side digest of an absorbed prefix (`soundness-final.md` E0). `Hs none` is the answer at
the creation input `T_SIDE`, and `Hs (some (d, m))` is the answer at the step input
`T_SIDE ‖ d ‖ LE64(|m|) ‖ m`. -/
def dig {Dg Msg : Type} (Hs : Option (Dg × Msg) → Dg) (π : List Msg) : Dg :=
  π.foldl (fun d m => Hs (some (d, m))) (Hs none)

theorem dig_concat {Dg Msg : Type} (Hs : Option (Dg × Msg) → Dg) (π : List Msg) (m : Msg) :
    dig Hs (π ++ [m]) = Hs (some (dig Hs π, m)) := by
  simp [dig, List.foldl_append]

/-- All prefixes of the lists of `S`: the prefixes whose digests a run computes on the way to
the digests of the lists of `S`. -/
def prefixClosure {Msg : Type} (S : Finset (List Msg)) : Finset (List Msg) :=
  S.biUnion fun π => π.inits.toFinset

theorem mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {ρ : List Msg} :
    ρ ∈ prefixClosure S ↔ ∃ π ∈ S, ρ <+: π := by
  simp [prefixClosure, List.mem_inits]

theorem self_mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {π : List Msg} (h : π ∈ S) :
    π ∈ prefixClosure S :=
  mem_prefixClosure.2 ⟨π, h, List.prefix_rfl⟩

theorem dropLast_mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {π : List Msg}
    (h : π ∈ prefixClosure S) : π.dropLast ∈ prefixClosure S := by
  obtain ⟨ρ, hρ, hp⟩ := mem_prefixClosure.1 h
  exact mem_prefixClosure.2 ⟨ρ, hρ, (List.dropLast_prefix π).trans hp⟩

/-- The birthday bound: a uniform family of `n` values of `D` has two equal members with
probability at most `n² / (2 |D|)`. -/
theorem uPr_not_injective_le {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D] :
    uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card D) := by
  let e := Fintype.equivFin ι
  let P : Type := {p : Fin (Fintype.card ι) × Fin (Fintype.card ι) // p.1 < p.2}
  have hex : ∀ v : ι → D, ¬ Function.Injective v →
      ∃ p : P, v (e.symm p.1.1) = v (e.symm p.1.2) := by
    intro v hv
    simp only [Function.Injective, not_forall] at hv
    obtain ⟨a, b, hab, hne⟩ := hv
    have hne' : e a ≠ e b := fun h => hne (e.injective h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨⟨(e a, e b), h⟩, by simpa using hab⟩
    · exact ⟨⟨(e b, e a), h⟩, by simpa using hab.symm⟩
  have h1 : uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ ∑ p : P, uPr (ι → D) (fun v => v (e.symm p.1.1) = v (e.symm p.1.2)) :=
    (uPr_mono hex).trans (uPr_exists_le _)
  have h2 : ∀ p : P,
      uPr (ι → D) (fun v => v (e.symm p.1.1) = v (e.symm p.1.2)) ≤ 1 / Fintype.card D := by
    intro p
    have hne : e.symm p.1.2 ≠ e.symm p.1.1 := fun h => (ne_of_gt p.2) (e.symm.injective h)
    refine le_of_eq_of_le ((bal_eval2 (W := fun _ : ι => D) (e.symm p.1.1) (e.symm p.1.2)
      hne).uPr (fun x : D × D => x.1 = x.2)) ?_
    refine uPr_prod_le (A := fun x : D × D => x.1 = x.2) fun a => ?_
    rw [uPr_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h3 : #(univ.filter fun b : D => a = b) ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        simp only [mem_filter, mem_univ, true_and] at hx hy
        rw [← hx, ← hy]
    exact_mod_cast h3
  have hP : 2 * Fintype.card P ≤ Fintype.card ι ^ 2 := by
    have c1 : Fintype.card P
        = #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.1 < p.2) :=
      Fintype.card_subtype _
    have c2 : #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.1 < p.2)
        = #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.2 < p.1) :=
      Finset.card_equiv (Equiv.prodComm _ _) (by simp)
    have c3 : #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.2 < p.1)
        ≤ #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => ¬ p.1 < p.2) :=
      card_le_card fun p hp => by
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact not_lt.2 hp.le
    have c4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card ι) ×
      Fin (Fintype.card ι)))) (fun p => p.1 < p.2)
    have c5 : #(univ : Finset (Fin (Fintype.card ι) × Fin (Fintype.card ι)))
        = Fintype.card ι ^ 2 := by
      simp [sq]
    omega
  have h4 : (Fintype.card P : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
    have : (2 * Fintype.card P : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by exact_mod_cast hP
    linarith
  calc uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ ∑ _p : P, (1 / Fintype.card D : ℝ) := h1.trans (sum_le_sum fun p _ => h2 p)
    _ = Fintype.card P * (1 / Fintype.card D : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 / 2 * (1 / Fintype.card D : ℝ) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card D) := by ring

/-- **Digest collisions (`completeness-final.md` Lemma 1.1, step 1).** For a uniformly random
`H_side`, the side digest fails to be injective on a set of prefixes that is closed under
removing the last message with probability at most `|T|² / (2 |Dg|)`. -/
theorem dig_collision_le {Dg Msg : Type} [Fintype Dg] [DecidableEq Dg] [Nonempty Dg]
    [Fintype Msg] [DecidableEq Msg]
    (T : Finset (List Msg)) (hT : ∀ π ∈ T, π.dropLast ∈ T) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs) (T : Set (List Msg)))
      ≤ (#T : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : (Option (Dg × Msg) → Dg) → (↥T → Dg) := fun Hs π => dig Hs π.1
  let k : ↥T → (↥T → Dg) → Option (Dg × Msg) := fun π dv =>
    if h : π.1 = [] then none else some (dv ⟨π.1.dropLast, hT _ π.2⟩, π.1.getLast h)
  have hR : ∀ Hs π, R Hs π = Hs (k π (R Hs)) := by
    intro Hs π
    by_cases h : π.1 = []
    · simp [R, k, h, dig]
    · have e := List.dropLast_append_getLast h
      calc R Hs π = dig Hs (π.1.dropLast ++ [π.1.getLast h]) := by rw [e]
        _ = Hs (some (dig Hs π.1.dropLast, π.1.getLast h)) := dig_concat _ _ _
        _ = Hs (k π (R Hs)) := by simp [R, k, h]
  have hk : ∀ π dv dv', (∀ ρ : ↥T, ρ.1.length < π.1.length → dv ρ = dv' ρ) →
      k π dv = k π dv' := by
    intro π dv dv' hd
    by_cases h : π.1 = []
    · simp [k, h]
    · have hl : π.1.dropLast.length < π.1.length := by
        rw [List.length_dropLast]
        have := List.length_pos_iff.2 h
        omega
      simp only [k, h, ↓reduceDIte]
      rw [hd ⟨π.1.dropLast, hT _ π.2⟩ hl]
  have hinj : ∀ dv : ↥T → Dg, Function.Injective dv → Function.Injective fun π => k π dv := by
    intro dv hdv π π' hkk
    by_cases h : π.1 = [] <;> by_cases h' : π'.1 = []
    · exact Subtype.ext (h.trans h'.symm)
    · simp [k, h, h'] at hkk
    · simp [k, h, h'] at hkk
    · simp only [k, h, h', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hkk
      have h1 : π.1.dropLast = π'.1.dropLast := congrArg Subtype.val (hdv hkk.1)
      apply Subtype.ext
      rw [← List.dropLast_append_getLast h, ← List.dropLast_append_getLast h', h1, hkk.2]
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => Function.Injective (R Hs))
      = uPr (↥T → Dg) Function.Injective := by
    refine uPr_comp_good (R := R) (G := Function.Injective) (fun dv hdv => ?_)
      Function.Injective fun dv h => h
    convert fibre_adaptive R k (fun π => π.1.length) hR hk dv (hinj dv hdv)
  have h2 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective (R Hs))
      = uPr (↥T → Dg) (fun dv => ¬ Function.Injective dv) := by
    rw [uPr_not (fun Hs => Function.Injective (R Hs)), h1, uPr_not Function.Injective]
  have h3 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs) (T : Set (List Msg)))
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective (R Hs)) :=
    uPr_mono fun Hs hn hinj => hn fun a ha b hb hab =>
      congrArg Subtype.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  refine h3.trans (h2.le.trans ?_)
  have h4 := uPr_not_injective_le (ι := ↥T) (D := Dg)
  rwa [Fintype.card_coe] at h4

/-! ## Lemma 1.1, abstract form

`A` holds the oracle answers that are not `Z_q` offsets, and `ι` indexes the offsets, so the
ideal model M\* is the uniform law on `A × (ι → Z)`. In the derived model M the offsets are
computed from a side digest table `Hs` and an offset table `Ho`:

* `C` indexes the `H_off` inputs that the run can read (one per key, site and chunk);
* `Ho (d, ℓ)` is the stream at digest `d` and label `ℓ`, and `blocks` cuts a stream into the
  blocks that its elements read;
* the offset `i` is element `pos i` of the stream of input `ch i`, whose key is the side
  digest of the absorbed prefix `pre a v (ch i)`. The prefix may read the offsets `v` of
  smaller rank. -/

/-- The layout of an offset derivation. -/
structure Deriv (A ι C Z Msg Lab Wd Pos Blk : Type) where
  /-- The blocks of words that the elements of a stream read. -/
  blocks : Wd → Pos → Blk
  /-- The capped sampler on one block. -/
  capB : Blk → Z
  /-- The sampler on one block without the cap: `none` when the cap is reached. -/
  sampB : Blk → Option Z
  /-- The `H_off` input that serves offset `i`. -/
  ch : ι → C
  /-- The position of offset `i` in its stream. -/
  pos : ι → Pos
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → Lab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  z0 : Z
  /-- The absorbed prefix at the key of an `H_off` input, as a function of the other answers
  and of the offsets. -/
  pre : A → (ι → Z) → C → List Msg

/-- The hypotheses of Lemma 1.1 on a layout. -/
structure Deriv.Valid {A ι C Z Msg Lab Wd Pos Blk : Type} [Fintype ι] [Fintype C] [Fintype Z]
    [Fintype Wd] [Fintype Pos] [DecidableEq Pos] [Fintype Blk] [DecidableEq Msg]
    (D : Deriv A ι C Z Msg Lab Wd Pos Blk) (ρ : ℝ) (N : ℕ) : Prop where
  /-- A uniform stream gives independent uniform blocks. -/
  blocks_bal : Bal D.blocks
  cap_of_samp : ∀ b z, D.sampB b = some z → D.capB b = z
  /-- The uncapped sampler, completed by a uniform fallback value, is uniform. -/
  samp_bal : Bal (fun p : Z × Blk => (D.sampB p.2).getD p.1)
  /-- A block reaches the cap with probability at most `ρ`. -/
  samp_none : uPr Blk (fun b => D.sampB b = none) ≤ ρ
  /-- Distinct offsets read distinct elements. -/
  addr_inj : Function.Injective fun i => (D.ch i, D.pos i)
  rank_lt : ∀ c, D.rank c < D.depth
  /-- A key prefix reads only offsets of smaller rank. -/
  pre_past : ∀ a v v' c, (∀ i, D.rank (D.ch i) < D.rank c → v i = v' i) →
    D.pre a v c = D.pre a v' c
  /-- Distinct `H_off` inputs of the layout have distinct (prefix, label) pairs: the indexing
  of M\* by (prefix, site, coordinate). -/
  sep : ∀ a v, Function.Injective fun c => (D.pre a v c, D.lab c)
  /-- The digest chains of the key prefixes make at most `N` `H_side` evaluations. -/
  count : ∀ a v, #(prefixClosure (univ.image (D.pre a v))) ≤ N

namespace Deriv

variable {A ι C Z Msg Lab Dg Wd Pos Blk : Type} (D : Deriv A ι C Z Msg Lab Wd Pos Blk)

/-- One pass of the derivation: the offsets, when the key prefixes read the offsets `v`. -/
def pass (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) (v : ι → Z) : ι → Z :=
  fun i => D.capB (D.blocks (Ho (dig Hs (D.pre a v (D.ch i)), D.lab (D.ch i))) (D.pos i))

/-- The derived offsets: the fixed point of `pass` (`derive_fix`). -/
def derive (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : ι → Z :=
  (D.pass Hs Ho a)^[D.depth] fun _ => D.z0

/-- The offsets that the capped sampler gives on the streams `W`. -/
def capvec (W : C → Wd) : ι → Z := fun i => D.capB (D.blocks (W (D.ch i)) (D.pos i))

/-- The streams that the derivation reads. -/
def words (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : C → Wd :=
  fun c => Ho (dig Hs (D.pre a (D.derive Hs Ho a) c), D.lab c)

/-- The `H_off` input of `c` when the streams read so far are `W`. -/
def key (Hs : Option (Dg × Msg) → Dg) (a : A) (c : C) (W : C → Wd) : Dg × Lab :=
  (dig Hs (D.pre a (D.capvec W) c), D.lab c)

variable [Fintype A] [Nonempty A] [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  [Fintype Z] [Nonempty Z] [Fintype Msg] [DecidableEq Msg] [Fintype Lab] [DecidableEq Lab]
  [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Fintype Wd] [Nonempty Wd] [Fintype Pos]
  [DecidableEq Pos] [Fintype Blk] [Nonempty Blk] {ρ : ℝ} {N : ℕ}

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Msg]
  [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Nonempty Wd]
  [Nonempty Blk] in
/-- The derived offsets satisfy the derivation: offset `i` is the capped sample of its element
of the stream at the side digest of its key prefix, and that prefix is computed from the derived
offsets themselves. -/
theorem derive_fix (hv : D.Valid ρ N) (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd)
    (a : A) : D.pass Hs Ho a (D.derive Hs Ho a) = D.derive Hs Ho a :=
  iterate_fix (D.pass Hs Ho a) (fun i => D.rank (D.ch i))
    (fun v v' i h => by
      simp only [pass]
      rw [hv.pre_past a v v' (D.ch i) h])
    D.depth (fun _ => hv.rank_lt _) _

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Msg]
  [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg] [Nonempty Wd]
  [Nonempty Blk] in
theorem derive_eq_capvec (hv : D.Valid ρ N) (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd)
    (a : A) : D.derive Hs Ho a = D.capvec (D.words Hs Ho a) :=
  (D.derive_fix hv Hs Ho a).symm

omit [Fintype A] [Nonempty A] [DecidableEq ι] [DecidableEq C] [Nonempty Z] [Fintype Lab]
  [DecidableEq Lab] [Nonempty Wd] [Nonempty Blk] in
/-- **Step 1 of Lemma 1.1.** For fixed streams, two `H_off` inputs of the layout coincide only
if the side digest is not injective on the key prefixes. -/
theorem bad_le (hv : D.Valid ρ N) (a : A) (W : C → Wd) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  have hm : ∀ c, D.pre a (D.capvec W) c
      ∈ (prefixClosure (univ.image (D.pre a (D.capvec W))) : Set (List Msg)) := fun c =>
    Finset.mem_coe.2 (self_mem_prefixClosure (mem_image_of_mem _ (mem_univ c)))
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs)
        (prefixClosure (univ.image (D.pre a (D.capvec W))) : Set (List Msg))) :=
    uPr_mono fun Hs hn hinj => hn fun c c' hcc => by
      simp only [key, Prod.mk.injEq] at hcc
      exact hv.sep a (D.capvec W) (Prod.ext (hinj (hm c) (hm c') hcc.1) hcc.2)
  have h2 := dig_collision_le (Dg := Dg) (prefixClosure (univ.image (D.pre a (D.capvec W))))
    fun π h => dropLast_mem_prefixClosure h
  have h3 : (#(prefixClosure (univ.image (D.pre a (D.capvec W)))) : ℝ) ≤ N := by
    exact_mod_cast hv.count a (D.capvec W)
  refine h1.trans (h2.trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2

omit [Fintype Msg] [Fintype Lab] [DecidableEq Lab] in
/-- **Step 2 of Lemma 1.1.** On uniform streams the capped offsets are uniform up to the event
that some block reaches the cap. -/
theorem ideal_le (hv : D.Valid ρ N) (Ab : A × (ι → Z) → Prop) (S : Type) [Fintype S]
    [Nonempty S] :
    uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (y.1.1.1, D.capvec y.2))
      ≤ uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ := by
  have hβ : Bal (fun W : C → Wd => fun i => D.blocks (W (D.ch i)) (D.pos i)) :=
    ((bal_comp_inj (fun i => (D.ch i, D.pos i)) hv.addr_inj).comp
      (bal_equiv (Equiv.curry C Pos Blk).symm)).comp (bal_pi hv.blocks_bal)
  have hψ : Bal (fun p : (ι → Z) × (ι → Blk) => fun i => (D.sampB (p.2 i)).getD (p.1 i)) :=
    (bal_pi hv.samp_bal).comp
      (bal_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Z) (fun _ => Blk)).symm)
  let Φ : ((A × (ι → Z)) × S) × (C → Wd) → A × (ι → Z) := fun y =>
    (y.1.1.1, fun i => (D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i))).getD (y.1.1.2 i))
  have hΦ : Bal Φ :=
    ((Bal.prodMap (bal_id (α := A)) hψ).comp
      (bal_equiv (Equiv.prodAssoc A (ι → Z) (ι → Blk)))).comp
      (Bal.prodMap (bal_fst (α := A × (ι → Z)) (β := S)) hβ)
  have himp : ∀ y : ((A × (ι → Z)) × S) × (C → Wd), Ab (y.1.1.1, D.capvec y.2) →
      Ab (Φ y) ∨ ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none := by
    intro y hy
    by_cases h : ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none
    · exact Or.inr h
    · refine Or.inl ?_
      have he : D.capvec y.2
          = fun i => (D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i))).getD (y.1.1.2 i) := by
        funext i
        cases hs : D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) with
        | none => exact absurd ⟨i, hs⟩ h
        | some z => exact hv.cap_of_samp _ z hs
      rw [he] at hy
      exact hy
  have h1 : ∀ i, uPr (((A × (ι → Z)) × S) × (C → Wd))
      (fun y => D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none) ≤ ρ := by
    intro i
    refine le_of_eq_of_le (((bal_eval (W := fun _ : Pos => Blk) (D.pos i)).comp
      (hv.blocks_bal.comp ((bal_eval (W := fun _ : C => Wd) (D.ch i)).comp
        (bal_snd (α := (A × (ι → Z)) × S) (β := C → Wd))))).uPr
          (fun b => D.sampB b = none)) hv.samp_none
  calc uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (y.1.1.1, D.capvec y.2))
      ≤ uPr (((A × (ι → Z)) × S) × (C → Wd)) (fun y => Ab (Φ y))
        + uPr (((A × (ι → Z)) × S) × (C → Wd))
          (fun y => ∃ i, D.sampB (D.blocks (y.2 (D.ch i)) (D.pos i)) = none) :=
        uPr_le_add_of_imp himp
    _ ≤ uPr (A × (ι → Z)) Ab + ∑ _i : ι, ρ :=
        add_le_add (hΦ.uPr Ab).le ((uPr_exists_le _).trans (sum_le_sum fun i _ => h1 i))
    _ = uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **`completeness-final.md` Lemma 1.1, one-sided, abstract form.** The probability of an
event of the run with derived offsets is at most its probability with ideal offsets, plus the
number of offsets times the cap probability, plus the digest collision bound. -/
theorem transfer (hv : D.Valid ρ N) (Ab : A × (ι → Z) → Prop) :
    uPr ((A × (ι → Z)) × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))
      ≤ uPr (A × (ι → Z)) Ab + Fintype.card ι * ρ + (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : (A × (ι → Z)) × (Option (Dg × Msg) → Dg) → (Dg × Lab → Wd) → (C → Wd) :=
    fun p Ho => D.words p.2 Ho p.1.1
  let G : (A × (ι → Z)) × (Option (Dg × Msg) → Dg) → (C → Wd) → Prop :=
    fun p W => Function.Injective fun c => D.key p.2 p.1.1 c W
  have hA := uPr_param_le_good R G (fun p W hW => by
    have hR : ∀ (Ho : Dg × Lab → Wd) c, R p Ho c = Ho (D.key p.2 p.1.1 c (R p Ho)) := by
      intro Ho c
      show Ho (dig p.2 (D.pre p.1.1 (D.derive p.2 Ho p.1.1) c), D.lab c)
        = Ho (dig p.2 (D.pre p.1.1 (D.capvec (D.words p.2 Ho p.1.1)) c), D.lab c)
      rw [← D.derive_eq_capvec hv]
    have hk : ∀ c (W W' : C → Wd), (∀ c', D.rank c' < D.rank c → W c' = W' c') →
        D.key p.2 p.1.1 c W = D.key p.2 p.1.1 c W' := by
      intro c W W' h
      simp only [key]
      rw [hv.pre_past p.1.1 (D.capvec W) (D.capvec W') c fun i hi => by
        simp only [capvec]
        rw [h (D.ch i) hi]]
    convert fibre_adaptive (R p) (fun c W => D.key p.2 p.1.1 c W) D.rank hR hk W hW)
    (fun y => Ab (y.1.1.1, D.capvec y.2))
  have hL : uPr ((A × (ι → Z)) × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))
      = uPr (((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (Dg × Lab → Wd))
        (fun x => Ab (x.1.1.1, D.capvec (R x.1 x.2))) := by
    rw [← (bal_equiv (Equiv.prodAssoc (A × (ι → Z)) (Option (Dg × Msg) → Dg)
      (Dg × Lab → Wd))).uPr (fun ω => Ab (ω.1.1, D.derive ω.2.1 ω.2.2 ω.1.1))]
    refine uPr_congr fun x => ?_
    show Ab (x.1.1.1, D.derive x.1.2 x.2 x.1.1.1) ↔ _
    rw [D.derive_eq_capvec hv]
  have hB : uPr (((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (C → Wd))
      (fun y => ¬ G y.1 y.2) ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
    let σ : ((A × (ι → Z)) × (C → Wd)) × (Option (Dg × Msg) → Dg)
        ≃ ((A × (ι → Z)) × (Option (Dg × Msg) → Dg)) × (C → Wd) :=
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
        fun _ => rfl⟩
    rw [← (bal_equiv σ).uPr (fun y => ¬ G y.1 y.2)]
    exact uPr_prod_le (A := fun x : ((A × (ι → Z)) × (C → Wd)) × (Option (Dg × Msg) → Dg) =>
      ¬ G (σ x).1 (σ x).2) fun aw => D.bad_le hv aw.1.1 aw.2
  have hI := D.ideal_le hv Ab (Option (Dg × Msg) → Dg)
  rw [hL]
  linarith

end Deriv

/-! ## The capped `Z_q` sampler of `soundness-final.md` E0

A chunk is a stream of 32-bit words. Element 0 starts at word 0, and each later element starts at
the word after the last word its predecessor read. An element takes the first word below `q`; if
8 consecutive words are all at least `q`, it takes the eighth word mod `q`. `seqCap` is this
sampler on a chunk of `P` elements, which reads at most `8 * P` words. A chunk of E0 has
`P = 4096` and reads at most 131,072 bytes.

`seqBlocks` rearranges a stream into one block of 8 words per element: the words that the
element reads, then words that no element reads, taken from the end of the stream.
`seqBlocks_bal` shows that the rearrangement is a bijection, and `seqCap_eq` that the sampler is
the block sampler `capB` on the rearranged stream. So on a uniform stream the elements are
independent, each with the law of `capB` on a uniform block. -/

namespace Samp

open C1 (q Zq)

/-- A 32-bit word. -/
abbrev Word : Type := Fin (2 ^ 32)

/-- The 8 words that one element can read. -/
abbrev Blk : Type := Fin 8 → Word

/-- The words of a chunk of `P` elements that the sampler can read. -/
abbrev Chunk (P : ℕ) : Type := Fin (8 * P) → Word

/-- Among the 8 words from position `a`, the index of the word that an element takes: the first
word below `q`, or the eighth. -/
def lastRd (s : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : ∃ t, t < 8 ∧ s (a + t) < q then Nat.find h else 7

theorem lastRd_lt (s : ℕ → ℕ) (a : ℕ) : lastRd s a < 8 := by
  unfold lastRd
  split_ifs with h
  · exact (Nat.find_spec h).1
  · norm_num

theorem lastRd_ge (s : ℕ → ℕ) (a t : ℕ) (ht : t < lastRd s a) : q ≤ s (a + t) := by
  have h8 := lastRd_lt s a
  unfold lastRd at ht
  split_ifs at ht with h
  · have h1 := Nat.find_min h ht
    have h2 := (Nat.find_spec h).1
    by_contra hc
    exact h1 ⟨by omega, not_le.1 hc⟩
  · by_contra hc
    exact h ⟨t, by omega, not_le.1 hc⟩

theorem lastRd_hit (s : ℕ → ℕ) (a : ℕ) :
    s (a + lastRd s a) < q ∨ (lastRd s a = 7 ∧ ∀ t, t < 8 → q ≤ s (a + t)) := by
  by_cases h : ∃ t, t < 8 ∧ s (a + t) < q
  · left
    unfold lastRd
    rw [dite_eq_left h]
    exact (Nat.find_spec h).2
  · right
    refine ⟨by unfold lastRd; rw [dite_eq_right h], fun t ht => ?_⟩
    by_contra hc
    exact h ⟨t, ht, not_le.1 hc⟩

theorem lastRd_unique (s : ℕ → ℕ) (a L : ℕ) (hL : L < 8) (h1 : ∀ t, t < L → q ≤ s (a + t))
    (h2 : s (a + L) < q ∨ L = 7) : lastRd s a = L := by
  by_cases h : ∃ t, t < 8 ∧ s (a + t) < q
  · unfold lastRd
    rw [dite_eq_left h]
    rcases h2 with h2 | h2
    · exact (Nat.find_eq_iff h).2 ⟨⟨hL, h2⟩, fun n hn hc => absurd hc.2 (not_lt.2 (h1 n hn))⟩
    · have h3 := Nat.find_spec h
      by_contra hne
      exact absurd h3.2 (not_lt.2 (h1 _ (by omega)))
  · unfold lastRd
    rw [dite_eq_right h]
    rcases h2 with h2 | h2
    · exact absurd ⟨L, hL, h2⟩ h
    · exact h2.symm

/-! ### One block -/

/-- A block as a sequence of natural numbers. -/
def bs (b : Blk) : ℕ → ℕ := fun t => if h : t < 8 then (b ⟨t, h⟩).val else 0

/-- **The capped sampler on one block**: the first word below `q`, else the eighth word mod
`q`. -/
def capB (b : Blk) : Zq := ((bs b (lastRd (bs b) 0) : ℕ) : Zq)

/-- The block reaches the cap: all 8 words are at least `q`. -/
def fbB (b : Blk) : Prop := ∀ t : Fin 8, q ≤ (b t).val

/-- The sampler without the cap. -/
def sampB (b : Blk) : Option Zq := if fbB b then none else some (capB b)

theorem cap_of_samp (b : Blk) (z : Zq) (h : sampB b = some z) : capB b = z := by
  unfold sampB at h
  split_ifs at h
  exact Option.some.inj h

theorem card_of_mem_iff {α : Type} (S T : Finset α) (h : ∀ x, x ∈ S ↔ x ∈ T) : #S = #T := by
  rw [Finset.ext h]

theorem card_word_ge : #(univ.filter fun w : Word => q ≤ w.val) = 99 := by
  have h : (univ.filter fun w : Word => q ≤ w.val)
      = Finset.Ici (⟨q, by norm_num [q]⟩ : Word) := by
    ext w
    simp [Fin.le_def]
  rw [h, Fin.card_Ici]
  norm_num [q]

/-- **A block reaches the cap with probability `(99 / 2^32)^8`.** -/
theorem uPr_fb : uPr Blk (fun b => sampB b = none) = (99 / 2 ^ 32) ^ 8 := by
  rw [uPr_def, card_of_mem_iff _ (Fintype.piFinset fun _ : Fin 8 =>
    univ.filter fun w : Word => q ≤ w.val) fun b => by
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      unfold sampB fbB
      split_ifs with h <;> simp [h], Fintype.card_piFinset]
  simp only [card_word_ge, prod_const, card_univ, Fintype.card_fin, Fintype.card_pi]
  norm_num

/-- Translation by `c` of a word below `q`; the other words are fixed. -/
def shW (c : Zq) (w : Word) : Word :=
  if w.val < q then ⟨((w.val : Zq) + c).val, (ZMod.val_lt _).trans (by norm_num [q])⟩ else w

theorem shW_lt (c : Zq) (w : Word) : (shW c w).val < q ↔ w.val < q := by
  unfold shW
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ZMod.val_lt (n := q) _⟩
  · rfl

theorem shW_cast (c : Zq) (w : Word) (h : w.val < q) :
    (((shW c w).val : ℕ) : Zq) = (w.val : Zq) + c := by
  unfold shW
  rw [ite_eq_left h]
  exact ZMod.natCast_zmod_val (n := q) _

theorem shW_inj (c : Zq) : Function.Injective (shW c) := by
  intro w w' hww
  have h1 := shW_lt c w
  have h2 := shW_lt c w'
  rw [hww] at h1
  by_cases h : w.val < q
  · have h' : w'.val < q := h2.1 (h1.2 h)
    have e1 := shW_cast c w h
    have e2 := shW_cast c w' h'
    rw [hww, e2] at e1
    have e3 : ((w'.val : ℕ) : Zq) = ((w.val : ℕ) : Zq) := add_right_cancel e1
    have e4 := congrArg ZMod.val e3
    rw [ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt h'] at e4
    exact Fin.ext e4.symm
  · have h' : ¬ w'.val < q := fun hc => h (h1.1 (h2.2 hc))
    unfold shW at hww
    rw [ite_eq_right h, ite_eq_right h'] at hww
    exact hww

/-- Translation of a block. -/
def shB (c : Zq) (b : Blk) : Blk := fun t => shW c (b t)

theorem bs_shB_lt (c : Zq) (b : Blk) (t : ℕ) (ht : t < 8) :
    bs (shB c b) t < q ↔ bs b t < q := by
  simp only [bs, dite_eq_left ht, shB]
  exact shW_lt c _

theorem lastRd_shB (c : Zq) (b : Blk) : lastRd (bs (shB c b)) 0 = lastRd (bs b) 0 := by
  have h8 := lastRd_lt (bs b) 0
  refine lastRd_unique _ 0 _ h8 (fun t ht => ?_) ?_
  · have h1 := lastRd_ge (bs b) 0 t ht
    by_contra hc
    exact absurd ((bs_shB_lt c b (0 + t) (by omega)).1 (not_le.1 hc)) (not_lt.2 h1)
  · rcases lastRd_hit (bs b) 0 with h | h
    · exact Or.inl ((bs_shB_lt c b _ (by omega)).2 h)
    · exact Or.inr h.1

theorem fbB_shB (c : Zq) (b : Blk) : fbB (shB c b) ↔ fbB b := by
  unfold fbB shB
  refine forall_congr' fun t => ?_
  rw [← not_lt, ← not_lt, shW_lt]

theorem capB_shB (c : Zq) (b : Blk) (h : ¬ fbB b) : capB (shB c b) = capB b + c := by
  have h8 := lastRd_lt (bs b) 0
  have hit : bs b (lastRd (bs b) 0) < q := by
    rcases lastRd_hit (bs b) 0 with h1 | h1
    · simpa using h1
    · refine absurd (fun t : Fin 8 => ?_) h
      have h2 := h1.2 t.val t.isLt
      simpa [bs] using h2
  unfold capB
  rw [lastRd_shB]
  simp only [bs, dite_eq_left h8, shB] at hit ⊢
  exact shW_cast c _ hit

/-- A map whose fibres are carried onto one another by injections is balanced. -/
theorem bal_of_transitive {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (φ : α → β)
    (h : ∀ y y', ∃ e : α → α, Function.Injective e ∧ ∀ x, φ x = y → φ (e x) = y') : Bal φ := by
  have hle : ∀ y y', #(univ.filter fun x => φ x = y) ≤ #(univ.filter fun x => φ x = y') := by
    intro y y'
    obtain ⟨e, he, hm⟩ := h y y'
    refine Finset.card_le_card_of_injOn e (fun x hx => ?_) he.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact hm x hx
  obtain ⟨x0⟩ := ‹Nonempty α›
  exact ⟨#(univ.filter fun x => φ x = φ x0), card_pos.2 ⟨x0, by simp⟩,
    fun y => le_antisymm (hle _ _) (hle _ _)⟩

/-- **The sampler without the cap, completed by a uniform fallback value, is exactly uniform on
`Z_q`.** This is the offset law of model M\*. -/
theorem samp_bal : Bal (fun p : Zq × Blk => (sampB p.2).getD p.1) := by
  refine bal_of_transitive _ fun y y' => ⟨fun p => (p.1 + (y' - y), shB (y' - y) p.2), ?_, ?_⟩
  · rintro ⟨z, b⟩ ⟨z', b'⟩ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (add_right_cancel h.1) (funext fun t => ?_)
    exact shW_inj (y' - y) (congrFun h.2 t)
  · rintro ⟨z, b⟩ hx
    simp only at hx ⊢
    unfold sampB at hx ⊢
    by_cases hf : fbB b
    · rw [ite_eq_left ((fbB_shB _ b).2 hf)]
      rw [ite_eq_left hf] at hx
      simp only [Option.getD_none] at hx ⊢
      rw [hx]
      ring
    · rw [ite_eq_right (fun hc => hf ((fbB_shB _ b).1 hc))]
      rw [ite_eq_right hf] at hx
      simp only [Option.getD_some] at hx ⊢
      rw [capB_shB _ b hf, hx]
      ring

/-! ### One chunk -/

/-- A stream as a sequence of natural numbers. -/
def sext {P : ℕ} (s : Chunk P) : ℕ → ℕ := fun n => if h : n < 8 * P then (s ⟨n, h⟩).val else 0

/-- The word at which element `p` starts. -/
def start (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => start s p + (lastRd s (start s p) + 1)

/-- **The `Z_q` sampler of E0 on one chunk.** -/
def seqCap {P : ℕ} (s : Chunk P) (p : Fin P) : Zq :=
  ((sext s (start (sext s) p.val + lastRd (sext s) (start (sext s) p.val)) : ℕ) : Zq)

/-- Slot `r = 8p + t` of the block layout holds a word that element `p` reads. -/
def rd (s : ℕ → ℕ) (r : ℕ) : Prop := r % 8 ≤ lastRd s (start s (r / 8))

/-- The stream position that slot `r` of the block layout takes its word from: read words in
their order from the start, the other slots from the end. -/
def keyS (P : ℕ) (s : ℕ → ℕ) (r : ℕ) : ℕ :=
  if rd s r then Nat.count (rd s) r else (8 * P - 1) - Nat.count (fun r' => ¬ rd s r') r

def sget {P : ℕ} (s : Chunk P) (n : ℕ) : Word :=
  if h : n < 8 * P then s ⟨n, h⟩ else ⟨0, by norm_num⟩

/-- The blocks of a stream. -/
def seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) : Blk :=
  fun t => sget s (keyS P (sext s) (8 * p.val + t.val))

theorem sget_val {P : ℕ} (s : Chunk P) (n : ℕ) : (sget s n).val = sext s n := by
  unfold sget sext
  split_ifs <;> rfl

theorem rd_iff (s : ℕ → ℕ) (p t : ℕ) (ht : t < 8) :
    rd s (8 * p + t) ↔ t ≤ lastRd s (start s p) := by
  have h1 : (8 * p + t) % 8 = t := by omega
  have h2 : (8 * p + t) / 8 = p := by omega
  unfold rd
  rw [h1, h2]

theorem count_rd (s : ℕ → ℕ) (p : ℕ) : ∀ t, t ≤ 8 →
    Nat.count (rd s) (8 * p + t) = start s p + min t (lastRd s (start s p) + 1) := by
  induction p with
  | zero =>
    intro t
    induction t with
    | zero => intro _; simp [start]
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have h8 := lastRd_lt s (start s 0)
      rw [show 8 * 0 + (t + 1) = 8 * 0 + t + 1 from rfl, Nat.count_succ, h]
      by_cases hr : rd s (8 * 0 + t)
      · rw [ite_eq_left hr]
        have := (rd_iff s 0 t (by omega)).1 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
      · rw [ite_eq_right hr]
        have := mt (rd_iff s 0 t (by omega)).2 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
  | succ p ihp =>
    intro t
    induction t with
    | zero =>
      intro _
      have h := ihp 8 le_rfl
      have h8 := lastRd_lt s (start s p)
      rw [show 8 * (p + 1) + 0 = 8 * p + 8 by ring, h]
      simp only [start, Nat.min_def]
      split_ifs <;> omega
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have h8 := lastRd_lt s (start s (p + 1))
      rw [show 8 * (p + 1) + (t + 1) = 8 * (p + 1) + t + 1 from rfl, Nat.count_succ, h]
      by_cases hr : rd s (8 * (p + 1) + t)
      · rw [ite_eq_left hr]
        have := (rd_iff s (p + 1) t (by omega)).1 hr
        simp only [Nat.min_def]
        split_ifs <;> omega
      · rw [ite_eq_right hr]
        have := mt (rd_iff s (p + 1) t (by omega)).2 hr
        simp only [Nat.min_def]
        split_ifs <;> omega

theorem keyS_read (P : ℕ) (s : ℕ → ℕ) (p t : ℕ) (ht : t ≤ lastRd s (start s p)) :
    keyS P s (8 * p + t) = start s p + t := by
  have h8 := lastRd_lt s (start s p)
  unfold keyS
  rw [ite_eq_left ((rd_iff s p t (by omega)).2 ht), count_rd s p t (by omega)]
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem bs_seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) (t : ℕ)
    (ht : t ≤ lastRd (sext s) (start (sext s) p.val)) :
    bs (seqBlocks s p) t = sext s (start (sext s) p.val + t) := by
  have h8 := lastRd_lt (sext s) (start (sext s) p.val)
  simp only [bs, dite_eq_left (show t < 8 by omega), seqBlocks, sget_val]
  rw [keyS_read _ _ _ _ ht]

theorem lastRd_seqBlocks {P : ℕ} (s : Chunk P) (p : Fin P) :
    lastRd (bs (seqBlocks s p)) 0 = lastRd (sext s) (start (sext s) p.val) := by
  have h8 := lastRd_lt (sext s) (start (sext s) p.val)
  refine lastRd_unique _ 0 _ h8 (fun t ht => ?_) ?_
  · rw [Nat.zero_add, bs_seqBlocks s p t (by omega)]
    exact lastRd_ge _ _ t ht
  · rw [Nat.zero_add, bs_seqBlocks s p _ le_rfl]
    rcases lastRd_hit (sext s) (start (sext s) p.val) with h | h
    · exact Or.inl h
    · exact Or.inr h.1

/-- **The E0 sampler on a chunk is the block sampler on the blocks of the chunk.** -/
theorem seqCap_eq {P : ℕ} (s : Chunk P) (p : Fin P) : seqCap s p = capB (seqBlocks s p) := by
  unfold capB seqCap
  rw [lastRd_seqBlocks, bs_seqBlocks s p _ le_rfl]

/-! ### The blocks of a uniform stream are uniform -/

theorem count_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (n : ℕ) (h : ∀ k, k < n → (P k ↔ Q k)) :
    Nat.count P n = Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun k hk => h k (by omega)]
    by_cases hp : P n
    · rw [ite_eq_left hp, ite_eq_left ((h n (by omega)).1 hp)]
    · rw [ite_eq_right hp, ite_eq_right fun hq => hp ((h n (by omega)).2 hq)]

theorem count_add_count_not (P : ℕ → Prop) [DecidablePred P] [DecidablePred fun k => ¬ P k]
    (n : ℕ) :
    Nat.count P n + Nat.count (fun k => ¬ P k) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : P n
    · rw [ite_eq_left hp, ite_eq_right (not_not.2 hp)]
      omega
    · rw [ite_eq_right hp, ite_eq_left hp]
      omega

/-- Slot `r` is read, in terms of the words of the block layout `v`: the earlier words of its
block are all at least `q`. -/
def rdB (v : ℕ → ℕ) (r : ℕ) : Prop := ∀ t', t' < r % 8 → q ≤ v (8 * (r / 8) + t')

/-- `keyS` in terms of the words of the block layout. -/
def keyB (P : ℕ) (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  if rdB v r then Nat.count (rdB v) r else (8 * P - 1) - Nat.count (fun r' => ¬ rdB v r') r

theorem keyB_congr (P : ℕ) (v v' : ℕ → ℕ) (r : ℕ) (h : ∀ r', r' < r → v r' = v' r') :
    keyB P v r = keyB P v' r := by
  have h1 : ∀ r', r' ≤ r → (rdB v r' ↔ rdB v' r') := by
    intro r' hr'
    unfold rdB
    refine forall_congr' fun t' => forall_congr' fun ht' => ?_
    rw [h (8 * (r' / 8) + t') (by omega)]
  unfold keyB
  rw [count_congr r fun k hk => h1 k (by omega),
    count_congr (P := fun r' => ¬ rdB v r') (Q := fun r' => ¬ rdB v' r') r fun k hk =>
      not_congr (h1 k (by omega))]
  by_cases hr : rdB v r
  · rw [ite_eq_left hr, ite_eq_left ((h1 r le_rfl).1 hr)]
  · rw [ite_eq_right hr, ite_eq_right fun hc => hr ((h1 r le_rfl).2 hc)]

theorem keyB_lt (P : ℕ) (v : ℕ → ℕ) (r : ℕ) (hr : r < 8 * P) : keyB P v r < 8 * P := by
  unfold keyB
  split_ifs
  · exact lt_of_le_of_lt (Nat.count_le _) hr
  · omega

theorem keyB_ne (P : ℕ) (v : ℕ → ℕ) (r r' : ℕ) (hlt : r < r') (hr' : r' < 8 * P) :
    keyB P v r ≠ keyB P v r' := by
  have a1 := count_add_count_not (rdB v) r
  have a2 := count_add_count_not (rdB v) r'
  have m1 : Nat.count (rdB v) r ≤ Nat.count (rdB v) r' := Nat.count_monotone _ hlt.le
  have m2 : Nat.count (fun k => ¬ rdB v k) r ≤ Nat.count (fun k => ¬ rdB v k) r' :=
    Nat.count_monotone _ hlt.le
  unfold keyB
  by_cases h : rdB v r
  · have s1 : Nat.count (rdB v) r < Nat.count (rdB v) r' := Nat.count_strict_mono h hlt
    rw [ite_eq_left h]
    split_ifs <;> omega
  · have s1 : Nat.count (fun k => ¬ rdB v k) r < Nat.count (fun k => ¬ rdB v k) r' :=
      Nat.count_strict_mono (p := fun k => ¬ rdB v k) h hlt
    rw [ite_eq_right h]
    split_ifs <;> omega

/-- A family of blocks as the sequence of the words of the block layout. -/
def wext {P : ℕ} (w : Fin P × Fin 8 → Word) : ℕ → ℕ := fun r =>
  if h : r < 8 * P then (w (⟨r / 8, by omega⟩, ⟨r % 8, Nat.mod_lt _ (by norm_num)⟩)).val else 0

theorem wext_blocks {P : ℕ} (s : Chunk P) (p t : ℕ) (hp : p < P) (ht : t < 8) :
    wext (fun i => seqBlocks s i.1 i.2) (8 * p + t) = sext s (keyS P (sext s) (8 * p + t)) := by
  have h1 : (8 * p + t) % 8 = t := by omega
  have h2 : (8 * p + t) / 8 = p := by omega
  simp only [wext, dite_eq_left (show 8 * p + t < 8 * P by omega), seqBlocks, sget_val]
  rw [h1, h2]

theorem rdB_blocks {P : ℕ} (s : Chunk P) (r : ℕ) (hr : r < 8 * P) :
    rdB (wext fun i => seqBlocks s i.1 i.2) r ↔ rd (sext s) r := by
  have e : r = 8 * (r / 8) + r % 8 := by omega
  have hp : r / 8 < P := by omega
  have ht : r % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h8 := lastRd_lt (sext s) (start (sext s) (r / 8))
  unfold rdB rd
  constructor
  · intro h
    by_contra hc
    have hL : lastRd (sext s) (start (sext s) (r / 8)) < r % 8 := not_le.1 hc
    have h1 := h _ hL
    rw [wext_blocks s _ _ hp (by omega), keyS_read _ _ _ _ le_rfl] at h1
    rcases lastRd_hit (sext s) (start (sext s) (r / 8)) with h2 | h2
    · omega
    · omega
  · intro h t' ht'
    rw [wext_blocks s _ _ hp (by omega), keyS_read _ _ _ _ (by omega)]
    exact lastRd_ge _ _ t' (by omega)

theorem keyB_blocks {P : ℕ} (s : Chunk P) (r : ℕ) (hr : r < 8 * P) :
    keyB P (wext fun i => seqBlocks s i.1 i.2) r = keyS P (sext s) r := by
  unfold keyB keyS
  rw [count_congr r fun k hk => rdB_blocks s k (by omega),
    count_congr (P := fun r' => ¬ rdB (wext fun i => seqBlocks s i.1 i.2) r')
      (Q := fun r' => ¬ rd (sext s) r') r fun k hk => not_congr (rdB_blocks s k (by omega))]
  by_cases h : rd (sext s) r
  · rw [ite_eq_left h, ite_eq_left ((rdB_blocks s r hr).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((rdB_blocks s r hr).1 hc)]

theorem eq_one_of_mul_eq {f X : ℕ} (hX : 0 < X) (h : f * X = X) : f = 1 :=
  Nat.eq_of_mul_eq_mul_right hX (h.trans (one_mul X).symm)

/-- **The blocks of a stream are a bijective rearrangement of its words.** So a uniform stream
gives 4,096 independent uniform blocks. -/
theorem seqBlocks_bal (P : ℕ) : Bal (seqBlocks (P := P)) := by
  let R : Chunk P → (Fin P × Fin 8 → Word) := fun s i => seqBlocks s i.1 i.2
  let k : Fin P × Fin 8 → (Fin P × Fin 8 → Word) → Fin (8 * P) := fun i w =>
    ⟨keyB P (wext w) (8 * i.1.val + i.2.val) % (8 * P),
      Nat.mod_lt _ (by have := i.1.isLt; omega)⟩
  have hR : ∀ s i, R s i = s (k i (R s)) := by
    intro s i
    have hr : 8 * i.1.val + i.2.val < 8 * P := by omega
    have hk := keyB_blocks s _ hr
    have hlt := keyB_lt P (wext (R s)) _ hr
    show sget s (keyS P (sext s) (8 * i.1.val + i.2.val)) = s (k i (R s))
    rw [← hk]
    unfold sget
    rw [dite_eq_left hlt]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  have hk : ∀ i w w', (∀ j : Fin P × Fin 8,
      8 * j.1.val + j.2.val < 8 * i.1.val + i.2.val → w j = w' j) → k i w = k i w' := by
    intro i w w' h
    refine Fin.ext ?_
    show keyB P (wext w) _ % (8 * P) = keyB P (wext w') _ % (8 * P)
    rw [keyB_congr P (wext w) (wext w') _ fun r' hr' => ?_]
    have hr : r' < 8 * P := by omega
    simp only [wext, dite_eq_left hr]
    rw [h _ (by simp only; omega)]
  have hw : ∀ w, Function.Injective fun i => k i w := by
    intro w i j hij
    have hi : 8 * i.1.val + i.2.val < 8 * P := by omega
    have hj : 8 * j.1.val + j.2.val < 8 * P := by omega
    have h1 : keyB P (wext w) (8 * i.1.val + i.2.val) = keyB P (wext w) (8 * j.1.val + j.2.val) := by
      have h2 := congrArg Fin.val hij
      simp only [k] at h2
      rwa [Nat.mod_eq_of_lt (keyB_lt _ _ _ hi), Nat.mod_eq_of_lt (keyB_lt _ _ _ hj)] at h2
    have h3 : 8 * i.1.val + i.2.val = 8 * j.1.val + j.2.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact keyB_ne _ _ _ _ h hj h1
      · exact keyB_ne _ _ _ _ h hi h1.symm
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hRb : Bal R := ⟨1, one_pos, fun w => by
    have h := fibre_adaptive R k (fun i => 8 * i.1.val + i.2.val) hR hk w (hw w)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm P 8] at h
    have hpos : 0 < ((2 : ℕ) ^ 32) ^ (8 * P) := by positivity
    convert eq_one_of_mul_eq hpos h⟩
  exact (bal_equiv (Equiv.curry (Fin P) (Fin 8) Word)).comp hRb

end Samp

/-! ## Model M at C1: the offsets of `C1Ideal` derived from `H_side` and `H_off`

`C1Derived E` runs `C1Ideal` on offsets that are computed, by the rules of `soundness-final.md`
E0, from a side digest table and an offset table. `E : Enc N` is the layout of the derivation,
which `Model.lean` does not contain: which `H_off` input and which stream element serve each
offset of the ideal model, and which absorbed prefix is the key of each input. The three
properties that Lemma 1.1 uses are fields of `Enc`. -/

namespace C1

open Samp

/-- A side digest: 32 bytes. -/
abbrev Dg : Type := Fin (2 ^ 256)

/-- The part of an `H_off` input after the digest, `ℓ_s ‖ LE32(j)`: level, object, group and
chunk index, each below `2^32`. -/
abbrev OffLab : Type := Fin (2 ^ 32) × Fin (2 ^ 32) × Fin (2 ^ 32) × Fin (2 ^ 32)

/-- The offsets of two families as one family on the disjoint union of their indices. -/
def sumE (α β : Type) {X Y : Type} (eX : X ≃ (α → Zq)) (eY : Y ≃ (β → Zq)) :
    X × Y ≃ (α ⊕ β → Zq) :=
  (eX.prodCongr eY).trans (Equiv.sumArrowEquivProdArrow α β Zq).symm

/-- The indices of `Offs n nB`. -/
abbrev OffsIx (n nB : ℕ) : Type := (Fin n × Fin 128) ⊕ Fin nB

def offsE (n nB : ℕ) : Offs n nB ≃ (OffsIx n nB → Zq) :=
  sumE _ _ (Equiv.curry (Fin n) (Fin 128) Zq).symm (Equiv.refl _)

/-- The indices of the offsets of keys `T_h` and `E_h` at one level. -/
abbrev PairIx (nT nB nE nB' : ℕ) : Type := OffsIx nT nB ⊕ OffsIx nE nB'

def pairE (nT nB nE nB' : ℕ) : Offs nT nB × Offs nE nB' ≃ (PairIx nT nB nE nB' → Zq) :=
  sumE _ _ (offsE nT nB) (offsE nE nB')

/-- The indices of the `Z_q` offsets of one root phase: `Φ_1` to `Φ_5`. -/
abbrev PhIx : Type :=
  Fin 283136 ⊕ (PairIx 300 384 30 384 ⊕ (PairIx 96 384 12 384 ⊕ (PairIx 56 0 8 0 ⊕
    PairIx 56 0 7 0)))

abbrev PhTup : Type := Ph 1 × Ph 2 × Ph 3 × Ph 4 × Ph 5

def tupE : PhTup ≃ (PhIx → Zq) :=
  sumE _ _ (Equiv.refl (Fin 283136 → Zq))
    (sumE _ _ (pairE 300 384 30 384) (sumE _ _ (pairE 96 384 12 384)
      (sumE _ _ (pairE 56 0 8 0) (pairE 56 0 7 0))))

def tupOf (φ : (h : Fin 7) → Ph h.val) : PhTup :=
  (φ ⟨1, by norm_num⟩, φ ⟨2, by norm_num⟩, φ ⟨3, by norm_num⟩, φ ⟨4, by norm_num⟩,
    φ ⟨5, by norm_num⟩)

def ofTup (t : PhTup) : (h : ℕ) → Ph h
  | 0 => ()
  | 1 => t.1
  | 2 => t.2.1
  | 3 => t.2.2.1
  | 4 => t.2.2.2.1
  | 5 => t.2.2.2.2
  | _ + 6 => ()

theorem tupOf_ofTup (t : PhTup) : tupOf (fun h => ofTup t h.val) = t := rfl

theorem ofTup_tupOf (φ : (h : Fin 7) → Ph h.val) (h : Fin 7) : ofTup (tupOf φ) h.val = φ h := by
  fin_cases h <;> rfl

/-- The oracle answers of the ideal model that are not `Z_q` offsets: the setup scalars and, for
each root phase, the once-only answers and the proof-of-work and attempt answers of each
stage. -/
abbrev NonOff : Type :=
  (Fin (2 ^ 23) → Zq) × (Fin 256 → Front ×
    ((h : Fin 7) → (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h)))

/-- The indices of the `Z_q` offsets of the ideal model: those of `E_0`, in `Pre`, and those of
each root phase. -/
abbrev OffIx : Type := Fin 262528 ⊕ (Fin 256 × PhIx)

/-- The probability space of the ideal model `C1Ideal`. -/
abbrev IdealSp : Type := Pre × (Fin 256 → C1Spec.Phase)

/-- The answers of the ideal model, split into the offsets and the rest. -/
def splitE : IdealSp ≃ NonOff × (OffIx → Zq) where
  toFun ω :=
    ((ω.1.1, fun n => ((ω.2 n).1, fun h => ((ω.2 n).2 h).2)),
      Sum.elim ω.1.2 fun nj => tupE (tupOf fun h => ((ω.2 nj.1).2 h).1) nj.2)
  invFun z :=
    ((z.1.1, fun j => z.2 (Sum.inl j)),
      fun n => ((z.1.2 n).1, fun h =>
        (ofTup (tupE.symm fun j => z.2 (Sum.inr (n, j))) h.val, (z.1.2 n).2 h)))
  left_inv := by
    rintro ⟨g, ω⟩
    refine Prod.ext (Prod.ext rfl (funext fun j => rfl))
      (funext fun n => Prod.ext rfl (funext fun h => Prod.ext ?_ rfl))
    show ofTup (tupE.symm (tupE (tupOf fun h => ((ω n).2 h).1))) h.val = _
    rw [Equiv.symm_apply_apply]
    exact ofTup_tupOf _ h
  right_inv := by
    rintro ⟨a, v⟩
    refine Prod.ext (Prod.ext rfl (funext fun n => Prod.ext rfl (funext fun h => rfl)))
      (funext fun i => ?_)
    rcases i with j | ⟨n, j⟩
    · rfl
    · show tupE (tupOf fun h => ofTup (tupE.symm fun j => v (Sum.inr (n, j))) h.val) j
        = v (Sum.inr (n, j))
      rw [tupOf_ofTup, Equiv.apply_symm_apply]

/-- **The layout of the offset derivation at C1**, with the facts about it that Lemma 1.1 uses.
`N` bounds the number of `H_side` evaluations on the digest chains of the keys. -/
structure Enc (N : ℕ) where
  /-- The `H_off` inputs that a run can read: one per key, site and chunk. -/
  C : Type
  /-- The absorbed messages, in absorbed form. -/
  Msg : Type
  [fC : Fintype C]
  [dC : DecidableEq C]
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  /-- The `H_off` input that serves an offset of the ideal model. -/
  ch : OffIx → C
  /-- The position of the offset among the 4,096 elements of its chunk. -/
  pos : OffIx → Fin 4096
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → OffLab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  /-- The absorbed prefix `π_s` at the key of an `H_off` input, as a function of the request, of
  the answers that are not offsets, and of the offsets. -/
  pre : Request → NonOff → (OffIx → Zq) → C → List Msg
  /-- Distinct offsets are distinct elements of the streams. -/
  addr_inj : Function.Injective fun i => (ch i, pos i)
  rank_lt : ∀ c, rank c < depth
  /-- The prefix of a key reads only the offsets of earlier keys. -/
  pre_past : ∀ x a v v' c, (∀ i, rank (ch i) < rank c → v i = v' i) → pre x a v c = pre x a v' c
  /-- Distinct `H_off` inputs of the layout differ in prefix or in label, whatever the answers:
  the offsets of the ideal model are indexed by (prefix, site, coordinate), as in M\*. -/
  sep : ∀ x a v, Function.Injective fun c => (pre x a v c, lab c)
  /-- The digest chains of the keys of one run make at most `N` `H_side` evaluations. -/
  count : ∀ x a v, #(prefixClosure (univ.image (pre x a v))) ≤ N

attribute [instance] Enc.fC Enc.dC Enc.fMsg Enc.dMsg

namespace Enc

variable {N : ℕ} (E : Enc N)

/-- The derivation of E0 on the layout `E`: `H_off` returns a chunk of 32,768 words, and the
chunk is sampled by `Samp.seqCap`. -/
def deriv (x : Request) :
    Deriv NonOff OffIx E.C Zq E.Msg OffLab (Chunk 4096) (Fin 4096) Blk where
  blocks := seqBlocks
  capB := capB
  sampB := sampB
  ch := E.ch
  pos := E.pos
  lab := E.lab
  rank := E.rank
  depth := E.depth
  z0 := 0
  pre := E.pre x

theorem valid (x : Request) : (E.deriv x).Valid ((99 / 2 ^ 32) ^ 8) N where
  blocks_bal := seqBlocks_bal 4096
  cap_of_samp := cap_of_samp
  samp_bal := samp_bal
  samp_none := uPr_fb.le
  addr_inj := E.addr_inj
  rank_lt := E.rank_lt
  pre_past := E.pre_past x
  sep := E.sep x
  count := E.count x

/-- **The offsets of model M**, as a function of the side digest table `Hs`, the offset table
`Ho` and the answers that are not offsets. -/
def offsets (x : Request) (Hs : Option (Dg × E.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (a : NonOff) : OffIx → Zq :=
  (E.deriv x).derive Hs Ho a

/-- **The derivation rule.** Offset `i` is element `pos i` of the capped sampler of E0 on the
stream `H_off(d, ℓ)`, where `ℓ` is the label of its input and `d` is the side digest of the
absorbed prefix at its key. The prefix is computed from the derived offsets. -/
theorem offsets_spec (x : Request) (Hs : Option (Dg × E.Msg) → Dg)
    (Ho : Dg × OffLab → Chunk 4096) (a : NonOff) (i : OffIx) :
    E.offsets x Hs Ho a i
      = seqCap (Ho (dig Hs (E.pre x a (E.offsets x Hs Ho a) (E.ch i)), E.lab (E.ch i)))
        (E.pos i) := by
  have h := congrFun ((E.deriv x).derive_fix (E.valid x) Hs Ho a) i
  rw [seqCap_eq]
  exact h.symm

end Enc

/-- **Model M at C1.** The ideal part is `C1Ideal`. The derived run reads the side digest table
and the offset table, computes every `Z_q` offset by `Enc.offsets`, and runs P_256 on these
offsets and on the other answers. The offset coordinates of `Pre` and of the phases are not
read. -/
def C1Derived {N : ℕ} (E : Enc N) : DerivedChainModel where
  toFoldChainModel := C1Ideal
  Derive := (Option (Dg × E.Msg) → Dg) × (Dg × OffLab → Chunk 4096)
  runDerived x g D ω :=
    C1Ideal.run x
      (splitE.symm ((splitE (g, ω)).1, E.offsets x D.1 D.2 (splitE (g, ω)).1)).1
      (splitE.symm ((splitE (g, ω)).1, E.offsets x D.1 D.2 (splitE (g, ω)).1)).2

theorem C1Derived_ideal {N : ℕ} (E : Enc N) : (C1Derived E).toFoldChainModel = C1Ideal := rfl

theorem card_offIx : Fintype.card OffIx = 91652480 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem card_prefixClosure_const {Msg ι : Type} [DecidableEq Msg] [Fintype ι]
    (f : ι → List Msg) (h : ∀ c, f c = []) : #(prefixClosure (univ.image f)) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨π, hπ, hp⟩ := mem_prefixClosure.1 ha
  obtain ⟨ρ, hρ, hq⟩ := mem_prefixClosure.1 hb
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hπ
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hρ
  rw [h c] at hp
  rw [h d] at hq
  rw [List.prefix_nil.1 hp, List.prefix_nil.1 hq]

/-- **The layouts are not vacuous.** A layout exists: one `H_off` input per offset, all at the
empty prefix, told apart by their labels. It is not the layout of the protocol. -/
theorem Enc.nonempty : Nonempty (Enc 1) := by
  have hcard : Fintype.card OffIx ≤ Fintype.card OffLab := by
    rw [card_offIx]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨{
    C := OffIx
    Msg := Unit
    ch := id
    pos := fun _ => 0
    lab := f
    rank := fun _ => 0
    depth := 1
    pre := fun _ _ _ _ => []
    addr_inj := fun i j h => (Prod.ext_iff.1 h).1
    rank_lt := fun _ => Nat.zero_lt_one
    pre_past := fun _ _ _ _ _ _ => rfl
    sep := fun _ _ _ i j h => f.injective (Prod.ext_iff.1 h).2
    count := fun _ _ _ => ?_ }⟩
  exact card_prefixClosure_const _ fun _ => rfl

set_option synthInstance.maxSize 2048 in
set_option exponentiation.threshold 300 in
/-- **`completeness-final.md` Lemma 1.1, one-sided, at C1.** For every request, P_256 aborts
with derived offsets with probability at most its abort probability with ideal offsets, plus
`ε_samp = 91,652,480 · (99/2^32)^8`, plus `N² / 2^257`. -/
theorem transfer_N {N : ℕ} (E : Enc N) (x : (C1Derived E).Request) :
    uPr ((C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase))
        (fun ω => (C1Derived E).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase))
          (fun ω => (C1Derived E).run x ω.1 ω.2 = none)
        + epsSamp + (N : ℝ) ^ 2 / 2 ^ 257 := by
  let sp : (C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase) ≃ NonOff × (OffIx → Zq) := splitE
  let Ab : NonOff × (OffIx → Zq) → Prop := fun z =>
    (C1Derived E).run x (sp.symm z).1 (sp.symm z).2 = none
  have h := (E.deriv x).transfer (E.valid x) (Dg := Dg) Ab
  let e : (C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase)
      ≃ (NonOff × (OffIx → Zq)) × (Option (Dg × E.Msg) → Dg) × (Dg × OffLab → Chunk 4096) :=
    ⟨fun ω => (sp (ω.1, ω.2.2), ω.2.1),
      fun y => ((sp.symm y.1).1, y.2, (sp.symm y.1).2),
      fun ω => by simp only [Prod.mk.eta, Equiv.symm_apply_apply],
      fun y => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  have hL := (bal_equiv e).uPr
    (fun y : (NonOff × (OffIx → Zq)) × (Option (Dg × E.Msg) → Dg) ×
        (Dg × OffLab → Chunk 4096) => Ab (y.1.1, (E.deriv x).derive y.2.1 y.2.2 y.1.1))
  have hI := (bal_equiv sp.symm).uPr
    (fun ω : (C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase) =>
      (C1Derived E).run x ω.1 ω.2 = none)
  have hc : (Fintype.card OffIx : ℝ) * (99 / 2 ^ 32) ^ 8 = epsSamp := by
    rw [card_offIx]
    unfold epsSamp
    norm_num
  have hd : (2 : ℝ) * (Fintype.card Dg : ℝ) = 2 ^ 257 := by
    rw [Fintype.card_fin]
    norm_num
  rw [hc, hd] at h
  refine le_of_eq_of_le hL (h.trans_eq ?_)
  rw [← hI]

/-- **The transfer hypothesis `hT` of `abortBound_of_transfer`**, for every layout whose digest
count is at most the count of `completeness-final.md` Lemma 1.2(c). -/
theorem hT {N : ℕ} (E : Enc N) (hN : N ≤ 4465382391808) (x : (C1Derived E).Request) :
    uPr ((C1Derived E).Pre × (C1Derived E).Derive × (Fin 256 → (C1Derived E).Phase))
        (fun ω => (C1Derived E).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived E).Pre × (Fin 256 → (C1Derived E).Phase))
          (fun ω => (C1Derived E).run x ω.1 ω.2 = none)
        + epsSamp + epsColl := by
  have h := transfer_N E x
  have h1 : (N : ℝ) ^ 2 / 2 ^ 257 ≤ epsColl := by
    unfold epsColl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : (N : ℝ) ≤ 4465382391808 := by exact_mod_cast hN
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  exact h.trans (by gcongr)

/-- **Theorem 8.1 for model M from the ideal bound.** -/
theorem abortBound_derived {N : ℕ} (E : Enc N) (hN : N ≤ 4465382391808)
    (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1Derived E) :=
  abortBound_of_transfer (C1Derived E) hI (hT E hN)

end C1

end AkitaOffset

end

noncomputable section

namespace AkitaOffset

namespace C1

/-! ## The layout of the protocol (`soundness-final.md` E0, E1, E6)

`E_C1 W : Enc 19262976` is the layout of P_256 at C1. What the specification fixes is written
out: the sites and their lengths (E1 table), the tags and the chunk addressing (E0), the keys
and their order (E1), and the place of the fold-0 nonce in the absorbed prefix (E6, K4). What it
leaves open, or fixes only through the code, is a field of `Wire`. -/

/-- The E1 table: the number of `Z_q` offsets of the site with level tag `l` and object `o`
(t 2, F1 3, F2 4, e 5, H1 6, H2 7). A pair that is not a site has length 0. -/
def slenN : ℕ → ℕ → ℕ
  | 0, 5 => 262144
  | 0, 6 => 256
  | 0, 7 => 128
  | 1, 2 => 225280
  | 1, 3 => 1024
  | 1, 4 => 128
  | 1, 5 => 56320
  | 1, 6 => 256
  | 1, 7 => 128
  | 2, 2 => 38400
  | 2, 3 => 256
  | 2, 4 => 128
  | 2, 5 => 3840
  | 2, 6 => 256
  | 2, 7 => 128
  | 3, 2 => 12288
  | 3, 3 => 256
  | 3, 4 => 128
  | 3, 5 => 1536
  | 3, 6 => 256
  | 3, 7 => 128
  | 4, 2 => 7168
  | 4, 5 => 1024
  | 5, 2 => 7168
  | 5, 5 => 896
  | _, _ => 0

def slen (l : Fin 6) (o : Fin 8) : ℕ := slenN l.val o.val

theorem slen_le : ∀ (l : Fin 6) (o : Fin 8), slen l o ≤ 262144 := by decide

/-- 619,520 inner offsets per verification (E1). -/
theorem slen_total : ∑ l : Fin 6, ∑ o : Fin 8, slen l o = 619520 := by decide

/-- The sites of key `E_0` hold the 262,528 offsets of `Pre`. -/
theorem slen_root : ∑ o : Fin 8, slen 0 o = 262528 := by decide

/-- The sites of the keys of one root phase hold the 356,992 offsets of `PhIx`. -/
theorem slen_phase : ∑ l : Fin 5, ∑ o : Fin 8, slen l.succ o = 356992 := by decide

/-- 168 `Z_q` chunks per verification; with the 60 window chunks of `o^(2)` to `o^(5)` these are
the 228 SHAKE256 calls of E1. -/
theorem chunks_total : ∑ l : Fin 6, ∑ o : Fin 8, (slen l o + 4095) / 4096 = 168 := by decide

/-- A site coordinate: level tag, object, coordinate inside the site. -/
abbrev Adr : Type := Fin 6 × Fin 8 × ℕ

/-- The coordinate exists in the E1 table. -/
def Good (a : Adr) : Prop := a.2.2 < slen a.1 a.2.1

/-- Key `E_0`: `u_e`, `u_H1`, `u_H2`. -/
def flat0 (j : Fin 262528) : Adr :=
  if j.val < 262144 then (0, 5, j.val)
  else if j.val < 262400 then (0, 6, j.val - 262144)
  else (0, 7, j.val - 262400)

/-- `Φ_1`: key `T_1` (`u_t`, `u_F1`, `u_F2`), then key `E_1` (`u_e`, `u_H1`, `u_H2`). -/
def flat1 (j : Fin 283136) : Adr :=
  if j.val < 225280 then (1, 2, j.val)
  else if j.val < 226304 then (1, 3, j.val - 225280)
  else if j.val < 226432 then (1, 4, j.val - 226304)
  else if j.val < 282752 then (1, 5, j.val - 226432)
  else if j.val < 283008 then (1, 6, j.val - 282752)
  else (1, 7, j.val - 283008)

/-- The offsets of one key from `Φ_2` on: ring element `r`, coefficient `j` is coordinate
`128 r + j` of the first object; the scalars fill the second object (256) and then the third. -/
def offsAdr (l : Fin 6) (o1 o2 o3 : Fin 8) {n nB : ℕ} : OffsIx n nB → Adr
  | .inl p => (l, o1, 128 * p.1.val + p.2.val)
  | .inr b => if b.val < 256 then (l, o2, b.val) else (l, o3, b.val - 256)

/-- Key `T_l` (objects 2, 3, 4), then key `E_l` (objects 5, 6, 7), both with level tag `l`. -/
def pairAdr (l : Fin 6) {nT nB nE nB' : ℕ} : PairIx nT nB nE nB' → Adr
  | .inl i => offsAdr l 2 3 4 i
  | .inr i => offsAdr l 5 6 7 i

def phAdr : PhIx → Adr
  | .inl j => flat1 j
  | .inr (.inl i) => pairAdr 2 i
  | .inr (.inr (.inl i)) => pairAdr 3 i
  | .inr (.inr (.inr (.inl i))) => pairAdr 4 i
  | .inr (.inr (.inr (.inr i))) => pairAdr 5 i

/-- The level of the stage whose `Φ` holds an offset of a root phase. -/
def lv : PhIx → Fin 6
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr (.inl _))) => 4
  | .inr (.inr (.inr (.inr _))) => 5

/-- The root phase (`none` for `Y_0`) and the canonical site coordinate of an offset of the
ideal model. -/
def adr : OffIx → Option (Fin 256) × Adr
  | .inl j => (none, flat0 j)
  | .inr p => (some p.1, phAdr p.2)

theorem flat0_lev (j : Fin 262528) : (flat0 j).1 = 0 := by
  unfold flat0
  split_ifs <;> rfl

theorem flat0_good (j : Fin 262528) : Good (flat0 j) := by
  have := j.isLt
  unfold flat0
  split_ifs
  · show j.val < 262144
    omega
  · show j.val - 262144 < 256
    omega
  · show j.val - 262400 < 128
    omega

theorem flat0_inj : Function.Injective flat0 := by
  intro a b h
  unfold flat0 at h
  split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2 <;>
    exact Fin.ext (by omega)

theorem flat1_lev (j : Fin 283136) : (flat1 j).1 = 1 := by
  unfold flat1
  split_ifs <;> rfl

theorem flat1_good (j : Fin 283136) : Good (flat1 j) := by
  have := j.isLt
  unfold flat1
  split_ifs
  · show j.val < 225280
    omega
  · show j.val - 225280 < 1024
    omega
  · show j.val - 226304 < 128
    omega
  · show j.val - 226432 < 56320
    omega
  · show j.val - 282752 < 256
    omega
  · show j.val - 283008 < 128
    omega

theorem flat1_inj : Function.Injective flat1 := by
  intro a b h
  unfold flat1 at h
  split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2 <;>
    exact Fin.ext (by omega)

section Offs

variable (l : Fin 6) (o1 o2 o3 : Fin 8) {n nB : ℕ}

theorem offsAdr_inr (b : Fin nB) :
    offsAdr l o1 o2 o3 (Sum.inr b : OffsIx n nB)
      = if b.val < 256 then (l, o2, b.val) else (l, o3, b.val - 256) := rfl

theorem offsAdr_lev (i : OffsIx n nB) : (offsAdr l o1 o2 o3 i).1 = l := by
  rcases i with p | b
  · rfl
  · rw [offsAdr_inr]
    split_ifs <;> rfl

theorem offsAdr_obj (i : OffsIx n nB) :
    (offsAdr l o1 o2 o3 i).2.1 = o1 ∨ (offsAdr l o1 o2 o3 i).2.1 = o2
      ∨ (offsAdr l o1 o2 o3 i).2.1 = o3 := by
  rcases i with p | b
  · exact Or.inl rfl
  · rw [offsAdr_inr]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem offsAdr_good (h1 : 128 * n ≤ slen l o1) (h2 : min nB 256 ≤ slen l o2)
    (h3 : nB - 256 ≤ slen l o3) (i : OffsIx n nB) : Good (offsAdr l o1 o2 o3 i) := by
  rcases i with ⟨r, j⟩ | b
  · show 128 * r.val + j.val < slen l o1
    have := r.isLt
    have := j.isLt
    omega
  · have := b.isLt
    rw [offsAdr_inr]
    split_ifs
    · show b.val < slen l o2
      omega
    · show b.val - 256 < slen l o3
      omega

theorem offsAdr_inj (h12 : o1 ≠ o2) (h13 : o1 ≠ o3) (h23 : o2 ≠ o3) :
    Function.Injective (offsAdr l o1 o2 o3 : OffsIx n nB → Adr) := by
  rintro (⟨r, j⟩ | b) (⟨r', j'⟩ | b') h
  · obtain ⟨-, h2⟩ := Prod.mk.inj h
    obtain ⟨-, hk⟩ := Prod.mk.inj h2
    have := j.isLt
    have := j'.isLt
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exfalso
    rw [offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, -⟩ := Prod.mk.inj h2
    · exact h12 ho
    · exact h13 ho
  · exfalso
    rw [offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, -⟩ := Prod.mk.inj h2
    · exact h12 ho.symm
    · exact h13 ho.symm
  · rw [offsAdr_inr, offsAdr_inr] at h
    split_ifs at h <;> obtain ⟨-, h2⟩ := Prod.mk.inj h <;> obtain ⟨ho, hk⟩ := Prod.mk.inj h2
    · exact congrArg Sum.inr (Fin.ext hk)
    · exact absurd ho h23
    · exact absurd ho.symm h23
    · exact congrArg Sum.inr (Fin.ext (by omega))

end Offs

section Pair

variable (l : Fin 6) {nT nB nE nB' : ℕ}

theorem pairAdr_lev (i : PairIx nT nB nE nB') : (pairAdr l i).1 = l := by
  rcases i with a | a <;> exact offsAdr_lev _ _ _ _ a

theorem pairAdr_inj : Function.Injective (pairAdr l : PairIx nT nB nE nB' → Adr) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (offsAdr_inj l 2 3 4 (by decide) (by decide) (by decide) h)
  · exfalso
    have e : (offsAdr l 2 3 4 a).2.1 = (offsAdr l 5 6 7 b).2.1 := congrArg (fun t : Adr => t.2.1) h
    rcases offsAdr_obj l 2 3 4 a with h1 | h1 | h1 <;>
      rcases offsAdr_obj l 5 6 7 b with h2 | h2 | h2 <;>
      · rw [h1, h2] at e
        exact absurd e (by decide)
  · exfalso
    have e : (offsAdr l 5 6 7 a).2.1 = (offsAdr l 2 3 4 b).2.1 := congrArg (fun t : Adr => t.2.1) h
    rcases offsAdr_obj l 5 6 7 a with h1 | h1 | h1 <;>
      rcases offsAdr_obj l 2 3 4 b with h2 | h2 | h2 <;>
      · rw [h1, h2] at e
        exact absurd e (by decide)
  · exact congrArg Sum.inr (offsAdr_inj l 5 6 7 (by decide) (by decide) (by decide) h)

end Pair

theorem phAdr_lev (i : PhIx) : (phAdr i).1 = lv i := by
  rcases i with a | a | a | a | a
  · exact flat1_lev a
  · exact pairAdr_lev 2 a
  · exact pairAdr_lev 3 a
  · exact pairAdr_lev 4 a
  · exact pairAdr_lev 5 a

theorem lv_ne_zero (i : PhIx) : lv i ≠ 0 := by
  rcases i with a | a | a | a | a <;> simp [lv]

theorem phAdr_good (i : PhIx) : Good (phAdr i) := by
  rcases i with a | (a | a) | (a | a) | (a | a) | (a | a)
  · exact flat1_good a
  all_goals exact offsAdr_good _ _ _ _ (by decide) (by decide) (by decide) a

theorem phAdr_inj : Function.Injective phAdr := by
  rintro (a | a | a | a | a) (b | b | b | b | b) h
  all_goals first
    | exact congrArg Sum.inl (flat1_inj h)
    | exact congrArg (fun t => Sum.inr (Sum.inl t)) (pairAdr_inj 2 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (pairAdr_inj 3 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) (pairAdr_inj 4 h)
    | exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) (pairAdr_inj 5 h)
    | (exfalso
       have e := congrArg Prod.fst h
       rw [phAdr_lev, phAdr_lev] at e
       simp [lv] at e)

theorem adr_good (i : OffIx) : Good (adr i).2 := by
  rcases i with j | ⟨n, i⟩
  · exact flat0_good j
  · exact phAdr_good i

/-- Only the sites of key `E_0` belong to `Y_0`; every other site belongs to a root phase. -/
theorem adr_root (i : OffIx) : (adr i).1 = none ↔ (adr i).2.1 = 0 := by
  rcases i with j | ⟨n, i⟩
  · exact ⟨fun _ => flat0_lev j, fun _ => rfl⟩
  · constructor
    · intro h
      exact absurd h (Option.some_ne_none n)
    · intro h
      have h' : (phAdr i).1 = 0 := h
      rw [phAdr_lev] at h'
      exact absurd h' (lv_ne_zero i)

/-- Distinct offsets of the ideal model are distinct site coordinates. -/
theorem adr_inj : Function.Injective adr := by
  rintro (j | ⟨n, i⟩) (j' | ⟨n', i'⟩) h
  · obtain ⟨-, h2⟩ := Prod.mk.inj h
    exact congrArg Sum.inl (flat0_inj h2)
  · exact absurd (Prod.mk.inj h).1 (Option.some_ne_none n').symm
  · exact absurd (Prod.mk.inj h).1 (Option.some_ne_none n)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    cases Option.some.inj h1
    cases phAdr_inj h2
    rfl

/-- The site coordinates of one run of P_256: those of the sites of `E_0`, once, and those of
the sites of levels 1 to 5, once per root phase. -/
def coords : Finset (Σ _ : Option (Fin 256) × Fin 6 × Fin 8, ℕ) :=
  (univ.filter fun s : Option (Fin 256) × Fin 6 × Fin 8 => s.1 = none ↔ s.2.1 = 0).sigma
    fun s => range (slen s.2.1 s.2.2)

theorem sum_root :
    ∑ y : Fin 6 × Fin 8, (if ((none : Option (Fin 256)) = none ↔ y.1 = 0) then slen y.1 y.2 else 0)
      = 262528 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, slen, slenN]

theorem sum_phase (n : Fin 256) :
    ∑ y : Fin 6 × Fin 8, (if (some n = none ↔ y.1 = 0) then slen y.1 y.2 else 0) = 356992 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, slen, slenN]

/-- The run has as many site coordinates as the ideal model has `Z_q` offsets: `D`. -/
theorem card_coords : #coords = 91652480 := by
  unfold coords
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option, sum_root]
  simp only [sum_phase]
  simp

def adrS (i : OffIx) : Σ _ : Option (Fin 256) × Fin 6 × Fin 8, ℕ :=
  ⟨((adr i).1, (adr i).2.1, (adr i).2.2.1), (adr i).2.2.2⟩

theorem adrS_inj : Function.Injective adrS := by
  intro i i' h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨hp, h3⟩ := Prod.mk.inj h1
  obtain ⟨hl, ho⟩ := Prod.mk.inj h3
  exact adr_inj (Prod.ext hp (Prod.ext hl (Prod.ext ho (eq_of_heq h2))))

/-- **Every coordinate of every site of the E1 table is an offset of the ideal model**, in
`Y_0` for the sites of `E_0` and in each root phase for the others. With `adr_inj`, the offsets
of the ideal model are exactly the site coordinates of the run. -/
theorem adr_surj (p : Option (Fin 256)) (l : Fin 6) (o : Fin 8) (k : ℕ) (hk : k < slen l o)
    (hp : p = none ↔ l = 0) : ∃ i, adr i = (p, l, o, k) := by
  have key := Finset.surj_on_of_inj_on_of_card_le (s := (univ : Finset OffIx)) (t := coords)
    (fun i _ => adrS i)
    (fun i _ => by
      unfold coords
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨adr_root i, adr_good i⟩)
    (fun _ _ _ _ h => adrS_inj h)
    (by rw [card_coords, Finset.card_univ, card_offIx])
  obtain ⟨i, -, hi⟩ := key ⟨(p, l, o), k⟩ (by
    unfold coords
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨hp, hk⟩)
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hi
  obtain ⟨hp', h3⟩ := Prod.mk.inj h1
  obtain ⟨hl, ho⟩ := Prod.mk.inj h3
  exact ⟨i, (Prod.ext hp' (Prod.ext hl (Prod.ext ho (eq_of_heq h2)))).symm⟩

/-- The order of the keys of one transcript (E1): `E_0` is 0, `T_l = F_{l−1}` is `2l − 1` and
`E_l` is `2l`. Objects 2 to 4 are keyed at `T_l` and objects 5 to 7 at `E_l`. -/
def rk (l : Fin 6) (o : Fin 8) : ℕ := if o.val ≤ 4 then 2 * l.val - 1 else 2 * l.val

theorem rk_lt (l : Fin 6) (o : Fin 8) : rk l o < 11 := by
  have := l.isLt
  unfold rk
  split_ifs <;> omega

theorem rk_pos (l : Fin 6) (o : Fin 8) (hl : l ≠ 0) : 1 ≤ rk l o := by
  have : l.val ≠ 0 := fun e => hl (Fin.ext e)
  unfold rk
  split_ifs <;> omega

/-- The rank of the key of an offset. -/
def rkI (i : OffIx) : ℕ := rk (adr i).2.1 (adr i).2.2.1

/-- The offsets that exist before the key of rank `r` of the transcript of root phase `p`
(`none`: of `Y_0`): those of `Y_0` and of that phase whose key has rank below `r`. The others
are set to 0. -/
def past (p : Option (Fin 256)) (r : ℕ) (v : OffIx → Zq) : OffIx → Zq := fun i =>
  if ((adr i).1 = none ∨ (adr i).1 = p) ∧ rkI i < r then v i else 0

theorem past_congr (p : Option (Fin 256)) {r r' : ℕ} (hr : r ≤ r') {v v' : OffIx → Zq}
    (h : ∀ i, rkI i < r' → v i = v' i) : past p r v = past p r v' := by
  funext i
  unfold past
  split_ifs with hc
  · exact h i (lt_of_lt_of_le hc.2 hr)
  · rfl

/-- The fold-0 attempt nonce of root phase `n` (E6): the nonce `n`, among the 4,096 that the
verifier accepts (E5). -/
def ph (n : Fin 256) : Fin 4096 := Fin.castLE (by norm_num) n

theorem ph_inj : Function.Injective ph := Fin.castLE_injective (by norm_num)

/-- The `H_off` inputs before validation: root phase (`none` for `Y_0`), level tag, object and
chunk index. The group field is 0 at C1 (E0). -/
abbrev HRaw : Type := Option (Fin 256) × Fin 6 × Fin 8 × Fin 64

/-- The chunk exists (E0: chunk `j` serves coordinates `4096 j` to `4096 j + 4095` of a site of
the E1 table), and the level-0 sites are exactly those of `Y_0`. -/
def IsInput (c : HRaw) : Prop :=
  4096 * c.2.2.2.val < slen c.2.1 c.2.2.1 ∧ (c.1 = none ↔ c.2.1 = 0)

/-- The `H_off` inputs of the `Z_q` offsets of one run of P_256: one per key, site and chunk. -/
abbrev HIn : Type := {c : HRaw // IsInput c}

/-- The label `ℓ_s ‖ LE32(j)`: level, object, group 0, chunk index (E0). -/
def lab (c : HIn) : OffLab :=
  (Fin.castLE (by norm_num) c.1.2.1, Fin.castLE (by norm_num) c.1.2.2.1, ⟨0, by norm_num⟩,
    Fin.castLE (by norm_num) c.1.2.2.2)

/-- What the specification leaves open or fixes only through the code. Every field is
quantified over in the theorems below.
* `Msg`: the absorbed form of one non-empty `absorb` call (E0, digest unit).
* `nonce`: the absorbed form of a fold attempt nonce. It is one `absorb` call (K4), and distinct
  nonces have distinct absorbed forms.
* `perm`: the linear coordinate order inside each inner-offset site, which is open
  (`soundness-final.md` 2.1): any rearrangement of the canonical order of `adr`.
* `head`: the absorbs before key `E_0` (creation absorbs, tags, schedule digest, statement).
* `y0`: the absorbs of `Y_0` after key `E_0` (`v_pub^(0)`). They may read the offsets of `E_0`.
* `body n r`: in root phase `n`, the absorbs after the key of rank `r − 1` (for `r = 1`, after
  the fold-0 nonce) up to the key of rank `r`. They may read the earlier offsets of the
  transcript. -/
structure Wire0 where
  Msg : Type
  [fMsg : Fintype Msg]
  [dMsg : DecidableEq Msg]
  nonce : Fin 4096 → Msg
  nonce_inj : Function.Injective nonce
  perm : (l : Fin 6) → (o : Fin 8) → Equiv.Perm (Fin (slen l o))
  head : Request → NonOff → List Msg
  y0 : Request → NonOff → (OffIx → Zq) → List Msg
  body : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg

attribute [instance] Wire0.fMsg Wire0.dMsg

namespace Wire0

variable (W : Wire0)

/-- The coordinate of an offset inside its site, in the order `perm`. -/
def crd (i : OffIx) : ℕ := (W.perm (adr i).2.1 (adr i).2.2.1 ⟨(adr i).2.2.2, adr_good i⟩).val

theorem crd_lt (i : OffIx) : W.crd i < slen (adr i).2.1 (adr i).2.2.1 := Fin.isLt _

theorem perm_inj' (l l' : Fin 6) (o o' : Fin 8) (k k' : ℕ) (hk : k < slen l o)
    (hk' : k' < slen l' o') (hl : l = l') (ho : o = o')
    (h : (W.perm l o ⟨k, hk⟩).val = (W.perm l' o' ⟨k', hk'⟩).val) : k = k' := by
  subst hl
  subst ho
  exact congrArg Fin.val ((W.perm l o).injective (Fin.ext h))

/-- The `H_off` input of an offset: coordinate `i` of a site reads chunk `⌊i / 4096⌋` (E0). -/
def ch (i : OffIx) : HIn :=
  ⟨((adr i).1, (adr i).2.1, (adr i).2.2.1,
      ⟨W.crd i / 4096, by
        have := W.crd_lt i
        have := slen_le (adr i).2.1 (adr i).2.2.1
        omega⟩),
    ⟨by
      show 4096 * (W.crd i / 4096) < slen (adr i).2.1 (adr i).2.2.1
      have := W.crd_lt i
      omega, adr_root i⟩⟩

/-- The element of the chunk: `i mod 4096` (E0). -/
def pos (i : OffIx) : Fin 4096 := ⟨W.crd i % 4096, Nat.mod_lt _ (by norm_num)⟩

theorem crd_of (i : OffIx) (p : Option (Fin 256)) (l : Fin 6) (o : Fin 8) (k : ℕ)
    (hk : k < slen l o) (h : adr i = (p, l, o, k)) : W.crd i = (W.perm l o ⟨k, hk⟩).val := by
  have key : ∀ (t : Option (Fin 256) × Adr) (ht : Good t.2), t = (p, l, o, k) →
      (W.perm t.2.1 t.2.2.1 ⟨t.2.2.2, ht⟩).val = (W.perm l o ⟨k, hk⟩).val := by
    rintro _ ht rfl
    rfl
  exact key (adr i) (adr_good i) h

/-- **The inputs `HIn` are exactly the `H_off` inputs that the offsets read**: every chunk of
every site, in `Y_0` or in a root phase, serves an offset of the ideal model. -/
theorem ch_surj : Function.Surjective W.ch := by
  rintro ⟨⟨p, l, o, j⟩, hc⟩
  obtain ⟨k, hk⟩ := (W.perm l o).surjective ⟨4096 * j.val, hc.1⟩
  obtain ⟨i, hi⟩ := adr_surj p l o k.val k.isLt hc.2
  have hcrd : W.crd i = 4096 * j.val := by
    rw [W.crd_of i p l o k.val k.isLt hi]
    exact congrArg Fin.val hk
  refine ⟨i, Subtype.ext ?_⟩
  exact Prod.ext (congrArg (fun t => t.1) hi) (Prod.ext (congrArg (fun t => t.2.1) hi)
    (Prod.ext (congrArg (fun t => t.2.2.1) hi) (Fin.ext (by
      show W.crd i / 4096 = j.val
      omega))))

/-- The absorbs of root phase `n` after its fold-0 nonce, up to the key of rank `r`. -/
def tail (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) : ℕ → List W.Msg
  | 0 => []
  | r + 1 => tail n x a v r ++ W.body n (r + 1) x a (past (some n) (r + 1) v)

/-- The absorbed prefix at the key of rank `r` of the transcript of root phase `p`. The prefix
at `E_0` is `head`. In root phase `n` every later prefix is `Y_0`, then the fold-0 attempt
nonce `n` (E6: phase `n` runs the fold-0 attempt with nonce `n`; K4: the nonce is absorbed
before the proof of work and the key `F_0`), then the phase's own absorbs. -/
def preK (x : Request) (a : NonOff) (v : OffIx → Zq) : Option (Fin 256) → ℕ → List W.Msg
  | none, _ => W.head x a
  | some n, r => W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)

/-- The absorbs of the transcript of root phase `n` up to its last `Z_q` key, `E_5`. -/
def full (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) : List W.Msg :=
  W.preK x a v (some n) 10

theorem addr_inj : Function.Injective fun i => (W.ch i, W.pos i) := by
  intro i i' h
  obtain ⟨hc, hp⟩ := Prod.mk.inj h
  have hc' : (W.ch i).val = (W.ch i').val := congrArg Subtype.val hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have hd : W.crd i / 4096 = W.crd i' / 4096 := congrArg Fin.val h6
  have hm : W.crd i % 4096 = W.crd i' % 4096 := congrArg Fin.val hp
  have hcrd : W.crd i = W.crd i' := by omega
  have hk := W.perm_inj' _ _ _ _ _ _ (adr_good i) (adr_good i') h3 h5 hcrd
  exact adr_inj (Prod.ext h1 (Prod.ext h3 (Prod.ext h5 hk)))

theorem tail_congr (n : Fin 256) (x : Request) (a : NonOff) {v v' : OffIx → Zq} :
    ∀ (r r' : ℕ), r ≤ r' → (∀ i, rkI i < r' → v i = v' i) →
      W.tail n x a v r = W.tail n x a v' r
  | 0, _, _, _ => rfl
  | r + 1, r', hr, h => by
    show W.tail n x a v r ++ W.body n (r + 1) x a (past (some n) (r + 1) v)
      = W.tail n x a v' r ++ W.body n (r + 1) x a (past (some n) (r + 1) v')
    rw [tail_congr n x a r r' (Nat.le_of_succ_le hr) h, past_congr (some n) hr h]

/-- A key prefix reads only the offsets of keys of smaller rank. -/
theorem preK_congr (x : Request) (a : NonOff) {v v' : OffIx → Zq} (p : Option (Fin 256))
    (r : ℕ) (hr : p ≠ none → 1 ≤ r) (h : ∀ i, rkI i < r → v i = v' i) :
    W.preK x a v p r = W.preK x a v' p r := by
  cases p with
  | none => rfl
  | some n =>
    show W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)
      = W.head x a ++ (W.y0 x a (past none 1 v') ++ W.nonce (ph n) :: W.tail n x a v' r)
    rw [past_congr none (hr (Option.some_ne_none n)) h, W.tail_congr n x a r r le_rfl h]

theorem tail_prefix (n : Fin 256) (x : Request) (a : NonOff) (v : OffIx → Zq) {r r' : ℕ}
    (h : r ≤ r') : W.tail n x a v r <+: W.tail n x a v r' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- Every key prefix of a transcript is a prefix of the transcript. -/
theorem preK_prefix (x : Request) (a : NonOff) (v : OffIx → Zq) (p : Option (Fin 256)) (r : ℕ)
    (hr : r ≤ 10) : W.preK x a v p r <+: W.full (p.getD 0) x a v := by
  cases p with
  | none => exact List.prefix_append _ _
  | some n =>
    obtain ⟨t, ht⟩ := W.tail_prefix n x a v hr
    refine ⟨t, ?_⟩
    show (W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r)) ++ t
      = W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v 10)
    rw [← ht]
    simp

/-- Distinct `H_off` inputs differ in prefix or in label. Inputs with equal labels are the
same site and chunk in two root phases, and the prefixes of two root phases differ at the
fold-0 nonce. -/
theorem sep (x : Request) (a : NonOff) (v : OffIx → Zq) :
    Function.Injective fun c : HIn => (W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1), lab c) := by
  rintro ⟨⟨p, l, o, j⟩, hc⟩ ⟨⟨p', l', o', j'⟩, hc'⟩ h
  obtain ⟨hpre, hlab⟩ := Prod.mk.inj h
  obtain ⟨hl, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨ho, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hj⟩ := Prod.mk.inj hlab
  have hl' : l = l' := Fin.castLE_injective _ hl
  have ho' : o = o' := Fin.castLE_injective _ ho
  have hj' : j = j' := Fin.castLE_injective _ hj
  subst hl' ho' hj'
  have hp : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some n' => exact absurd (hc'.2.2 (hc.2.1 rfl)) (Option.some_ne_none n')
    | some n =>
      cases p' with
      | none => exact absurd (hc.2.2 (hc'.2.1 rfl)) (Option.some_ne_none n)
      | some n' =>
        have h1 := List.append_cancel_left hpre
        have h2 := List.append_cancel_left h1
        exact congrArg some (ph_inj (W.nonce_inj (List.cons.inj h2).1))
  subst hp
  rfl

end Wire0

/-- The layout data of the protocol with the one count that is read from the code:
`len_le` is `completeness-final.md` Lemma 1.2, steps 1 to 4. One transcript makes at most
2 + 75,163 + 7 + 73 = 75,245 `absorb` calls with non-empty input (creation absorbs,
prover messages, commits, public absorbs). -/
structure Wire extends Wire0 where
  len_le : ∀ n x a v, (toWire0.full n x a v).length ≤ 75245

namespace Wire

variable (W : Wire)

/-- **`completeness-final.md` Lemma 1.2 for the digest chains of the keys.** They make at most
256 · 75,246 = 19,262,976 `H_side` evaluations: per root phase, the creation evaluation and one
step per absorb of its transcript. -/
theorem count (x : Request) (a : NonOff) (v : OffIx → Zq) :
    #(prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)))
      ≤ 19262976 := by
  have hsub : prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1))
      ⊆ (univ : Finset (Fin 256)).biUnion fun n => (W.full n x a v).inits.toFinset := by
    intro ρ
    rw [mem_prefixClosure, Finset.mem_biUnion]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      List.mem_toFinset, List.mem_inits]
    rintro ⟨c, hp⟩
    exact ⟨c.1.1.getD 0, hp.trans (W.toWire0.preK_prefix x a v _ _ (Nat.lt_succ_iff.1 (rk_lt _ _)))⟩
  calc #(prefixClosure (univ.image fun c : HIn => W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)))
      ≤ #((univ : Finset (Fin 256)).biUnion fun n => (W.full n x a v).inits.toFinset) :=
        Finset.card_le_card hsub
    _ ≤ ∑ n : Fin 256, #((W.full n x a v).inits.toFinset) := Finset.card_biUnion_le
    _ ≤ ∑ _n : Fin 256, 75246 := Finset.sum_le_sum fun n _ => by
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_inits]
        exact Nat.succ_le_succ (W.len_le n x a v)
    _ = 19262976 := by simp

end Wire

/-- **The layout of the protocol.** -/
def E_C1 (W : Wire) : Enc 19262976 where
  C := HIn
  Msg := W.Msg
  ch := W.ch
  pos := W.pos
  lab := lab
  rank c := rk c.1.2.1 c.1.2.2.1
  depth := 11
  pre x a v c := W.preK x a v c.1.1 (rk c.1.2.1 c.1.2.2.1)
  addr_inj := W.addr_inj
  rank_lt _ := rk_lt _ _
  pre_past x a _ _ c h :=
    W.preK_congr x a c.1.1 _ (fun hp => rk_pos _ _ fun e => hp (c.2.2.2 e)) h
  sep := W.sep
  count := W.count

/-- A layout with a larger count. -/
def Enc.mono {N N' : ℕ} (E : Enc N) (h : N ≤ N') : Enc N' :=
  { E with count := fun x a v => (E.count x a v).trans h }

/-- The layout of the protocol with the count of Lemma 1.2(a). -/
def E_C1_a (W : Wire) : Enc 50721536 := (E_C1 W).mono (by norm_num)

/-- The layout of the protocol with the count of Lemma 1.2(c), which Theorem 8.1 uses. -/
def E_C1_c (W : Wire) : Enc 4465382391808 := (E_C1 W).mono (by norm_num)

/-- The tag and chunk index of the `H_off` input of an offset: its level, its object, group 0,
and `⌊coordinate / 4096⌋`; the element is `coordinate mod 4096`. -/
theorem E_C1_lab (W : Wire) (i : OffIx) :
    ((E_C1 W).lab ((E_C1 W).ch i)).1.val = (adr i).2.1.val
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.1.val = (adr i).2.2.1.val
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.2.1.val = 0
      ∧ ((E_C1 W).lab ((E_C1 W).ch i)).2.2.2.val = W.crd i / 4096
      ∧ ((E_C1 W).pos i).val = W.crd i % 4096 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The absorbed prefix at the key of an offset. -/
theorem E_C1_pre (W : Wire) (x : Request) (a : NonOff) (v : OffIx → Zq) (i : OffIx) :
    (E_C1 W).pre x a v ((E_C1 W).ch i) = W.preK x a v (adr i).1 (rkI i) := rfl

/-- The prefix at a key of root phase `n` is `Y_0`, the fold-0 nonce `n`, and the absorbs of
the phase. -/
theorem preK_phase (W : Wire) (x : Request) (a : NonOff) (v : OffIx → Zq) (n : Fin 256)
    (r : ℕ) :
    W.preK x a v (some n) r
      = W.head x a ++ (W.y0 x a (past none 1 v) ++ W.nonce (ph n) :: W.tail n x a v r) := rfl

/-- The canonical LEB128 form of a 12-bit nonce, zero-padded to one 8-byte word. -/
def lebN (n t : ℕ) : ℕ :=
  if t = 0 then (if n < 128 then n else 128 + n % 128)
  else if t = 1 then (if n < 128 then 0 else n / 128)
  else 0

theorem lebN_lt (n t : ℕ) (hn : n < 4096) : lebN n t < 256 := by
  unfold lebN
  split_ifs <;> omega

def lebWord (n : Fin 4096) : Fin 8 → Fin 256 := fun t => ⟨lebN n.val t.val, lebN_lt _ _ n.isLt⟩

theorem lebWord_inj : Function.Injective lebWord := by
  intro n n' h
  have h0 : lebN n.val 0 = lebN n'.val 0 := congrArg Fin.val (congrFun h 0)
  have h1 : lebN n.val 1 = lebN n'.val 1 := congrArg Fin.val (congrFun h 1)
  have := n.isLt
  have := n'.isLt
  unfold lebN at h0 h1
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  apply Fin.ext
  split_ifs at h0 h1 <;> omega

/-- **The layout data are not vacuous.** A `Wire` exists, with the nonce in its wire form. -/
theorem Wire.nonempty : Nonempty Wire :=
  ⟨{ Msg := Fin 8 → Fin 256
     nonce := lebWord
     nonce_inj := lebWord_inj
     perm := fun _ _ => Equiv.refl _
     head := fun _ _ => []
     y0 := fun _ _ _ => []
     body := fun _ _ _ _ _ => []
     len_le := fun n x a v => by
       simp [Wire0.full, Wire0.preK, Wire0.tail] }⟩

/-- **The transfer hypothesis for the layout of the protocol.** -/
theorem hT_C1 (W : Wire) (x : (C1Derived (E_C1 W)).Request) :
    uPr ((C1Derived (E_C1 W)).Pre × (C1Derived (E_C1 W)).Derive
          × (Fin 256 → (C1Derived (E_C1 W)).Phase))
        (fun ω => (C1Derived (E_C1 W)).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1Derived (E_C1 W)).Pre × (Fin 256 → (C1Derived (E_C1 W)).Phase))
          (fun ω => (C1Derived (E_C1 W)).run x ω.1 ω.2 = none)
        + epsSamp + epsColl :=
  hT (E_C1 W) (by norm_num) x

/-- **Theorem 8.1 for model M on the layout of the protocol, from the ideal bound.** -/
theorem abortBound_C1 (W : Wire) (hI : AbortBoundIdeal C1Ideal) :
    AbortBound (C1Derived (E_C1 W)) :=
  abortBound_derived (E_C1 W) (by norm_num) hI

end C1

end AkitaOffset

end

noncomputable section

namespace AkitaOffset

/-! ## Balanced maps on dependent products -/

/-- A map that acts on every coordinate by a balanced map is balanced. -/
theorem bal_piMap {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] {g : ∀ i, α i → β i} (h : ∀ i, Bal (g i)) :
    Bal (fun (u : ∀ i, α i) => fun i => g i (u i)) := by
  choose c hc hcard using h
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ => hc i, fun y => ?_⟩
  have h1 : (univ.filter fun u : ∀ i, α i => (fun i => g i (u i)) = y)
      = Fintype.piFinset fun i => univ.filter fun a => g i a = y i := by
    ext u
    simp [funext_iff, Fintype.mem_piFinset]
  have h2 : #(Fintype.piFinset fun i => univ.filter fun a => g i a = y i) = ∏ i, c i := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => hcard i (y i)
  rw [← h2, ← h1]
  congr!

theorem bal_zip {ι : Type} [Fintype ι] [DecidableEq ι] {α β γ : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)] {f : ∀ i, α i × β i → γ i} (h : ∀ i, Bal (f i)) :
    Bal (fun p : (∀ i, α i) × (∀ i, β i) => fun i => f i (p.1 i, p.2 i)) :=
  (bal_piMap h).comp (bal_equiv (Equiv.arrowProdEquivProdArrow ι α β).symm)

theorem bal_keep {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {f : β × γ → δ} (hf : Bal f) : Bal (fun p : (α × β) × γ => (p.1.1, f (p.1.2, p.2))) :=
  (Bal.prodMap (bal_id (α := α)) hf).comp (bal_equiv (Equiv.prodAssoc α β γ))

theorem bal_pi2 {P Q α β : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype α] [Fintype β] {φ : α → β} (h : Bal φ) :
    Bal (fun (w : P → Q → α) (r : P) (k : Q) => φ (w r k)) :=
  bal_pi (bal_pi h)

/-- Reads of distinct elements of uniform streams, each cut into independent uniform elements,
are independent and uniform. -/
theorem bal_read {C ι Wd Pos B : Type} [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    [Fintype Wd] [Fintype Pos] [DecidableEq Pos] [Fintype B] [Nonempty B] (rd : Wd → Pos → B)
    (hrd : Bal rd) (e : ι → C × Pos) (he : Function.Injective e) :
    Bal (fun W : C → Wd => fun i => rd (W (e i).1) (e i).2) :=
  ((bal_comp_inj e he).comp (bal_equiv (Equiv.curry C Pos B).symm)).comp (bal_pi hrd)

/-! ## Lemma 1.1, streams form

`Deriv` has one offset type and one sampler. The response offsets are bytes of a stream and the
`Z_q` offsets are capped samples of 8 words, and a key prefix may read both kinds. `XDeriv` keeps
only what the collision step of Lemma 1.1 uses: the offsets are any function `dec` of the streams
that the run reads. -/

/-- The layout of a derivation whose offsets are a function of the streams. -/
structure XDeriv (A V C Msg Lab Wd : Type) where
  /-- The offsets that the samplers give on the streams. -/
  dec : (C → Wd) → V
  /-- The label `ℓ_s ‖ LE32(j)` of an `H_off` input. -/
  lab : C → Lab
  /-- The order of the keys. -/
  rank : C → ℕ
  depth : ℕ
  w0 : Wd
  /-- The absorbed prefix at the key of an `H_off` input, as a function of the other answers
  and of the offsets. -/
  pre : A → V → C → List Msg

/-- The hypotheses of the collision step of Lemma 1.1 on a layout. -/
structure XDeriv.Valid {A V C Msg Lab Wd : Type} [Fintype C] [DecidableEq Msg]
    (D : XDeriv A V C Msg Lab Wd) (N : ℕ) : Prop where
  rank_lt : ∀ c, D.rank c < D.depth
  /-- A key prefix reads only offsets that are decoded from streams of smaller rank. -/
  pre_past : ∀ a W W' c, (∀ c', D.rank c' < D.rank c → W c' = W' c') →
    D.pre a (D.dec W) c = D.pre a (D.dec W') c
  /-- Distinct `H_off` inputs of the layout have distinct (prefix, label) pairs. -/
  sep : ∀ a v, Function.Injective fun c => (D.pre a v c, D.lab c)
  /-- The digest chains of the key prefixes make at most `N` `H_side` evaluations. -/
  count : ∀ a v, #(prefixClosure (univ.image (D.pre a v))) ≤ N

namespace XDeriv

variable {A V C Msg Lab Dg Wd : Type} (D : XDeriv A V C Msg Lab Wd)

/-- One pass of the derivation: the streams, when the key prefixes read the offsets of `W`. -/
def pass (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) (W : C → Wd) : C → Wd :=
  fun c => Ho (dig Hs (D.pre a (D.dec W) c), D.lab c)

/-- The streams that the derivation reads: the fixed point of `pass` (`words_fix`). -/
def words (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) : C → Wd :=
  (D.pass Hs Ho a)^[D.depth] fun _ => D.w0

/-- The `H_off` input of `c` when the streams read so far are `W`. -/
def key (Hs : Option (Dg × Msg) → Dg) (a : A) (c : C) (W : C → Wd) : Dg × Lab :=
  (dig Hs (D.pre a (D.dec W) c), D.lab c)

/-- The stream of every input is the answer of `H_off` at the side digest of its key prefix, and
that prefix is computed from the offsets of the streams themselves. -/
theorem words_fix [Fintype C] [DecidableEq Msg] {N : ℕ} (hv : D.Valid N)
    (Hs : Option (Dg × Msg) → Dg) (Ho : Dg × Lab → Wd) (a : A) :
    D.pass Hs Ho a (D.words Hs Ho a) = D.words Hs Ho a :=
  iterate_fix (D.pass Hs Ho a) D.rank
    (fun W W' c h => by
      simp only [pass]
      rw [hv.pre_past a W W' c h])
    D.depth hv.rank_lt _

/-- For fixed streams, two `H_off` inputs of the layout coincide only if the side digest is not
injective on the key prefixes. -/
theorem bad_le [Fintype C] [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg]
    [Nonempty Dg] {N : ℕ} (hv : D.Valid N) (a : A) (W : C → Wd) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  have hm : ∀ c, D.pre a (D.dec W) c
      ∈ (prefixClosure (univ.image (D.pre a (D.dec W))) : Set (List Msg)) := fun c =>
    Finset.mem_coe.2 (self_mem_prefixClosure (mem_image_of_mem _ (mem_univ c)))
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective fun c => D.key Hs a c W)
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs)
        (prefixClosure (univ.image (D.pre a (D.dec W))) : Set (List Msg))) :=
    uPr_mono fun Hs hn hinj => hn fun c c' hcc => by
      simp only [key, Prod.mk.injEq] at hcc
      exact hv.sep a (D.dec W) (Prod.ext (hinj (hm c) (hm c') hcc.1) hcc.2)
  have h2 := dig_collision_le (Dg := Dg) (prefixClosure (univ.image (D.pre a (D.dec W))))
    fun π h => dropLast_mem_prefixClosure h
  have h3 : (#(prefixClosure (univ.image (D.pre a (D.dec W)))) : ℝ) ≤ N := by
    exact_mod_cast hv.count a (D.dec W)
  refine h1.trans (h2.trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2

/-- **Collision step of Lemma 1.1 (M to M_1), one-sided.** An event of the streams that the
derivation reads has at most its probability on independent uniform streams, one per `H_off`
input of the layout, plus the digest collision bound. -/
theorem transfer [Fintype A] [Nonempty A] [Fintype C] [DecidableEq C] [Fintype Msg]
    [DecidableEq Msg] [Fintype Lab] [DecidableEq Lab] [Fintype Dg] [DecidableEq Dg] [Nonempty Dg]
    [Fintype Wd] [Nonempty Wd] {N : ℕ} (hv : D.Valid N) (X : A × (C → Wd) → Prop) :
    uPr (A × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))
      ≤ uPr (A × (C → Wd)) X + (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : A × (Option (Dg × Msg) → Dg) → (Dg × Lab → Wd) → (C → Wd) :=
    fun p Ho => D.words p.2 Ho p.1
  let G : A × (Option (Dg × Msg) → Dg) → (C → Wd) → Prop :=
    fun p W => Function.Injective fun c => D.key p.2 p.1 c W
  have hA := uPr_param_le_good R G (fun p W hW => by
    have hR : ∀ (Ho : Dg × Lab → Wd) c, R p Ho c = Ho (D.key p.2 p.1 c (R p Ho)) := by
      intro Ho c
      exact (congrFun (D.words_fix hv p.2 Ho p.1) c).symm
    have hk : ∀ c (W W' : C → Wd), (∀ c', D.rank c' < D.rank c → W c' = W' c') →
        D.key p.2 p.1 c W = D.key p.2 p.1 c W' := by
      intro c W W' h
      simp only [key]
      rw [hv.pre_past p.1 W W' c h]
    convert fibre_adaptive (R p) (fun c W => D.key p.2 p.1 c W) D.rank hR hk W hW)
    (fun y => X (y.1.1, y.2))
  have hL : uPr (A × (Option (Dg × Msg) → Dg) × (Dg × Lab → Wd))
        (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))
      = uPr ((A × (Option (Dg × Msg) → Dg)) × (Dg × Lab → Wd))
        (fun x => X (x.1.1, R x.1 x.2)) :=
    ((bal_equiv (Equiv.prodAssoc A (Option (Dg × Msg) → Dg) (Dg × Lab → Wd))).uPr
      (fun ω => X (ω.1, D.words ω.2.1 ω.2.2 ω.1))).symm
  have hI : uPr ((A × (Option (Dg × Msg) → Dg)) × (C → Wd)) (fun y => X (y.1.1, y.2))
      = uPr (A × (C → Wd)) X :=
    (Bal.prodMap (bal_fst (α := A) (β := Option (Dg × Msg) → Dg)) (bal_id (α := C → Wd))).uPr X
  have hB : uPr ((A × (Option (Dg × Msg) → Dg)) × (C → Wd))
      (fun y => ¬ G y.1 y.2) ≤ (N : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
    let σ : (A × (C → Wd)) × (Option (Dg × Msg) → Dg)
        ≃ (A × (Option (Dg × Msg) → Dg)) × (C → Wd) :=
      ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl,
        fun _ => rfl⟩
    rw [← (bal_equiv σ).uPr (fun y => ¬ G y.1 y.2)]
    exact uPr_prod_le (A := fun x : (A × (C → Wd)) × (Option (Dg × Msg) → Dg) =>
      ¬ G (σ x).1 (σ x).2) fun aw => D.bad_le hv aw.1 aw.2
  rw [hL]
  linarith

end XDeriv

/-! ## Model M at C1 with the response offsets derived

`soundness-final.md` E0, E1, E6: the response offset `o^(h)` of an attempt at L2 to L5 is read
on the attempt's preview at `F_h`, the side digest after the attempt nonce and the accepted
proof-of-work nonce, with tag (level `h`, object 1, group 0). Coordinate `i` is byte `i mod 4096`
of chunk `⌊i / 4096⌋`, reduced to the window. -/

namespace C1

open Samp

/-- The number of ring elements of the response of level `h` (E1: 131,072, 65,536, 32,768 and
16,384 coordinates at L2 to L5). No other level has response offsets. -/
def wP : ℕ → ℕ
  | 2 => 1024
  | 3 => 512
  | 4 => 256
  | 5 => 128
  | _ => 0

theorem wP_le (h : ℕ) : wP h ≤ 1024 := by
  unfold wP
  split <;> norm_num

theorem wP_lev {h : ℕ} (hh : 0 < wP h) : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by
  unfold wP at hh
  split at hh <;> omega

/-- 245,760 response offsets per verification (E1). -/
theorem wsite_total : ∑ h : Fin 7, wP h.val * 128 = 245760 := by decide

/-- 60 window chunks per verification; with the 168 `Z_q` chunks these are the 228 SHAKE256 calls
of E1. -/
theorem wchunks_total : ∑ h : Fin 7, wP h.val * 128 / 4096 = 60 := by decide

/-! ### The response sampler (E0) -/

/-- The four bytes of a word, little-endian. -/
def wordBytes : Word ≃ (Fin 4 → Fin 256) :=
  (finCongr (by norm_num : 2 ^ 32 = 256 ^ 4)).trans finFunctionFinEquiv.symm

theorem wordBytes_val (w : Word) (j : Fin 4) :
    (wordBytes w j).val = w.val / 256 ^ j.val % 256 := rfl

/-- Byte `p` of a stream is byte `p mod 4` of word `⌊p / 4⌋`. -/
def bytePos (p : Fin 4096) : Fin (8 * 4096) × Fin 4 :=
  (⟨p.val / 4, by have := p.isLt; omega⟩, ⟨p.val % 4, Nat.mod_lt _ (by norm_num)⟩)

theorem bytePos_inj : Function.Injective bytePos := by
  intro p p' h
  have h1 : p.val / 4 = p'.val / 4 := congrArg (fun t => t.1.val) h
  have h2 : p.val % 4 = p'.val % 4 := congrArg (fun t => t.2.val) h
  exact Fin.ext (by omega)

def chunkBytes : Chunk 4096 ≃ (Fin (8 * 4096) × Fin 4 → Fin 256) :=
  (Equiv.piCongrRight fun _ => wordBytes).trans
    (Equiv.curry (Fin (8 * 4096)) (Fin 4) (Fin 256)).symm

/-- Byte `p` of the stream, for the first 4,096 bytes: what a window chunk reads. -/
def byteAt (s : Chunk 4096) (p : Fin 4096) : Fin 256 := chunkBytes s (bytePos p)

theorem byteAt_val (s : Chunk 4096) (p : Fin 4096) :
    (byteAt s p).val = (s (bytePos p).1).val / 256 ^ (p.val % 4) % 256 := rfl

/-- The first 4,096 bytes of a uniform stream are independent uniform bytes. -/
theorem byteAt_bal : Bal byteAt :=
  (bal_comp_inj bytePos bytePos_inj).comp (bal_equiv chunkBytes)

/-- The low 5 bits of a byte (W_3). -/
def red32 (b : Fin 256) : Fin 32 := ((finProdFinEquiv (m := 8) (n := 32)).symm b).2

theorem red32_val (b : Fin 256) : (red32 b).val = b.val % 32 := rfl

theorem red32_bal : Bal red32 :=
  (bal_snd (α := Fin 8) (β := Fin 32)).comp (bal_equiv (finProdFinEquiv (m := 8) (n := 32)).symm)

/-- The low 6 bits of a byte (W_4, W_5). -/
def red64 (b : Fin 256) : Fin 64 := ((finProdFinEquiv (m := 4) (n := 64)).symm b).2

theorem red64_val (b : Fin 256) : (red64 b).val = b.val % 64 := rfl

theorem red64_bal : Bal red64 :=
  (bal_snd (α := Fin 4) (β := Fin 64)).comp (bal_equiv (finProdFinEquiv (m := 4) (n := 64)).symm)

/-- The bytes that the response offset of one attempt of level `h` reads. -/
abbrev WinB (h : ℕ) : Type := Fin (wP h) → Fin 128 → Fin 256

/-- The answers of one attempt with the response offset replaced by the window value of the
bytes `p.2` (E0 table: `b`, `b mod 32`, `b mod 64`, `b mod 64` at L2 to L5; the model adds the
lower window end, `ok2` to `try5`). The other levels have no response offset. -/
def setAt : (h : ℕ) → At h × WinB h → At h
  | 0, p => p.1
  | 1, p => p.1
  | 2, p => (p.1.1, p.2)
  | 3, p => (p.1.1, fun r k => red32 (p.2 r k))
  | 4, p => (p.1.1, fun r k => red64 (p.2 r k))
  | 5, p => (p.1.1, fun r k => red64 (p.2 r k))
  | _ + 6, p => p.1

/-- **The window sampler is exactly uniform**: on uniform bytes the replaced answers are
uniform. No sampler term arises for the response offsets. -/
theorem setAt_two : setAt 2
    = Prod.map (Prod.fst : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256) → _)
      (id : WinB 2 → WinB 2) := rfl

theorem setAt_three : setAt 3
    = Prod.map (Prod.fst : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) → _)
      (fun (w : Fin 512 → Fin 128 → Fin 256) (r : Fin 512) (k : Fin 128) => red32 (w r k)) := rfl

theorem setAt_four : setAt 4
    = Prod.map (Prod.fst : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) → _)
      (fun (w : Fin 256 → Fin 128 → Fin 256) (r : Fin 256) (k : Fin 128) => red64 (w r k)) := rfl

theorem setAt_five : setAt 5
    = Prod.map (Prod.fst : (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64) → _)
      (fun (w : Fin 128 → Fin 128 → Fin 256) (r : Fin 128) (k : Fin 128) => red64 (w r k)) := rfl

theorem bal_setAt : ∀ h, Bal (setAt h)
  | 0 => bal_fst (α := At 0) (β := WinB 0)
  | 1 => bal_fst (α := At 1) (β := WinB 1)
  | 2 => by
    rw [setAt_two]
    exact Bal.prodMap bal_fst bal_id
  | 3 => by
    rw [setAt_three]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red32) red32_bal)
  | 4 => by
    rw [setAt_four]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red64) red64_bal)
  | 5 => by
    rw [setAt_five]
    exact Bal.prodMap bal_fst (bal_pi2 (φ := red64) red64_bal)
  | n + 6 => bal_fst (α := At (n + 6)) (β := WinB (n + 6))

/-- The bytes of the response offsets of all attempts of all root phases. -/
abbrev WinV : Type := Fin 256 → (h : Fin 7) → Fin (C1Spec.Kx h + 1) → WinB h.val

/-- The answers that are not `Z_q` offsets, with every response offset replaced. -/
def setW (a : NonOff) (w : WinV) : NonOff :=
  (a.1, fun n => ((a.2 n).1, fun h => (((a.2 n).2 h).1,
    fun k => setAt h.val (((a.2 n).2 h).2 k, w n h k))))

/-- `setW` on the attempts of one level. -/
def setH (h : Fin 7)
    (p : ((Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h))
      × (Fin (C1Spec.Kx h + 1) → WinB h.val)) :
    (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h) :=
  (p.1.1, fun k => setAt h.val (p.1.2 k, p.2 k))

theorem bal_setH (h : Fin 7) : Bal (setH h) :=
  bal_keep (bal_zip fun _ : Fin (C1Spec.Kx h + 1) => bal_setAt h.val)

theorem bal_setG {S F : Type} [Fintype S] [Fintype F] :
    Bal (fun p : (S × (Fin 256 → F × ((h : Fin 7) →
        (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h)))) × WinV =>
      ((p.1.1, fun n => ((p.1.2 n).1, fun h => setH h ((p.1.2 n).2 h, p.2 n h))) :
        S × (Fin 256 → F × ((h : Fin 7) →
          (Fin (C1Spec.Kx h + 1) → C1Spec.Pw h) × (Fin (C1Spec.Kx h + 1) → C1Spec.At h))))) :=
  bal_keep (bal_zip fun _ : Fin 256 => bal_keep (bal_zip bal_setH))

set_option synthInstance.maxSize 4096 in
/-- **Replacing the response offsets by window values of uniform bytes leaves the answers
uniform.** -/
theorem bal_setW : Bal (fun p : NonOff × WinV => setW p.1 p.2) := bal_setG

theorem setAt_setAt : ∀ (h : ℕ) (a : At h) (w' w : WinB h),
    setAt h (setAt h (a, w'), w) = setAt h (a, w)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | 2, _, _, _ => rfl
  | 3, _, _, _ => rfl
  | 4, _, _, _ => rfl
  | 5, _, _, _ => rfl
  | _ + 6, _, _, _ => rfl

/-- Replacing the response offsets forgets their earlier values. -/
theorem setW_setW (a : NonOff) (w' w : WinV) : setW (setW a w') w = setW a w :=
  Prod.ext rfl (funext fun _ => Prod.ext rfl (funext fun h => Prod.ext rfl
    (funext fun _ => setAt_setAt h.val _ _ _)))

/-- The indices of the response offsets: root phase, level, attempt, ring element,
coefficient. -/
abbrev WinIx : Type :=
  Fin 256 × (Σ h : Fin 7, Fin (C1Spec.Kx h + 1) × Fin (wP h.val) × Fin 128)

def curryW : (WinIx → Fin 256) ≃ WinV where
  toFun b n h k p c := b (n, ⟨h, k, p, c⟩)
  invFun w i := w i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  left_inv b := by
    funext ⟨n, ⟨h, k, p, c⟩⟩
    rfl
  right_inv w := rfl

theorem Kx_le (h : ℕ) : C1Spec.Kx h + 1 ≤ 4096 := by
  show (if h = 0 then 0 else 4095) + 1 ≤ 4096
  split_ifs <;> norm_num

/-- The attempt nonce of an attempt (E5: 12 bits). -/
def kIx (h : Fin 7) (k : Fin (C1Spec.Kx h + 1)) : Fin 4096 := Fin.castLE (Kx_le h.val) k

/-- The response offsets that exist before the attempts of level `m` of root phase `p`: those
of the lower levels of that phase. The others are set to 0. -/
def pastW (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) : WinIx → Fin 256 := fun i =>
  if some i.1 = p ∧ i.2.1.val < m then b i else 0

theorem pastW_congr (p : Option (Fin 256)) {m m' : ℕ} (hm : m ≤ m') {b b' : WinIx → Fin 256}
    (h : ∀ i, i.2.1.val < m' → b i = b' i) : pastW p m b = pastW p m b' := by
  funext i
  unfold pastW
  split_ifs with hc
  · exact h i (lt_of_lt_of_le hc.2 hm)
  · rfl

/-- The answers that are not offsets, with the response offsets of the past. -/
def aM (a : NonOff) (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) : NonOff :=
  setW a (curryW (pastW p m b))

theorem aM_congr (a : NonOff) (p : Option (Fin 256)) {m m' : ℕ} (hm : m ≤ m')
    {b b' : WinIx → Fin 256} (h : ∀ i, i.2.1.val < m' → b i = b' i) : aM a p m b = aM a p m b' := by
  unfold aM
  rw [pastW_congr p hm h]

theorem aM_setW (a : NonOff) (w' : WinV) (p : Option (Fin 256)) (m : ℕ) (b : WinIx → Fin 256) :
    aM (setW a w') p m b = aM a p m b := setW_setW a w' _

/-- The `H_off` inputs of the response offsets before validation: root phase, level, attempt
nonce and chunk index. -/
abbrev WRaw : Type := Fin 256 × Fin 7 × Fin 4096 × Fin 32

/-- The chunk exists: chunk `j` serves coordinates `4096 j` to `4096 j + 4095` of `o^(h)`. -/
def IsWIn (c : WRaw) : Prop := 4096 * c.2.2.2.val < wP c.2.1.val * 128

/-- The `H_off` inputs of the response offsets of one run of P_256: one per attempt preview of
L2 to L5 and chunk. -/
abbrev WIn : Type := {c : WRaw // IsWIn c}

/-- The label of a response input: level `h`, object 1 (resp), group 0, chunk index (E0). -/
def labW (c : WIn) : OffLab :=
  (Fin.castLE (by norm_num) c.1.2.1, Fin.castLE (by norm_num) (1 : Fin 8), ⟨0, by norm_num⟩,
    Fin.castLE (by norm_num) c.1.2.2.2)

theorem slen_one : ∀ l : Fin 6, slen l 1 = 0 := by decide

/-- What the specification leaves open or fixes only through the code, for the transcript with
previews. The fields of `Wire0` keep their meaning, with one change: for `r = 2h + 1`,
`body n r` is the part of the absorbs between the keys of ranks `2h` and `2h + 1` that follows
`pub n h` (the kept attempt nonce and its accepted proof-of-work nonce).
* `wperm`: the linear order of the response coefficients inside `o^(h)` (R3: the order of π),
  any bijection.
* `pub n h`: in root phase `n`, the absorbs on the live channel after the key `E_h` and before
  the attempt nonce of level `h` (`v_pub^(h)`, ϑ). Every attempt preview of the level starts
  from this live state (E6).
* `ctr n h k`: the absorbed form of the accepted proof-of-work nonce of attempt `k` of level
  `h` (one `absorb` call, K4).
Each of the functions receives the answers with the response offsets of the past only
(`aM`, `past`): that is enforced below, not assumed. -/
structure WireR0 extends Wire0 where
  wperm : (h : ℕ) → Fin (wP h) × Fin 128 ≃ Fin (wP h * 128)
  pub : Fin 256 → ℕ → Request → NonOff → (OffIx → Zq) → List Msg
  ctr : Fin 256 → ℕ → Fin 4096 → Request → NonOff → (OffIx → Zq) → Msg

namespace WireR0

variable (W : WireR0)

/-- The coordinate of a response offset inside `o^(h)`. -/
def wcrd (i : WinIx) : ℕ := (W.wperm i.2.1.val (i.2.2.2.1, i.2.2.2.2)).val

theorem wcrd_lt (i : WinIx) : W.wcrd i < wP i.2.1.val * 128 := Fin.isLt _

/-- The `H_off` input of a response offset: the preview of its attempt, chunk `⌊i / 4096⌋`. -/
def chw (i : WinIx) : WIn :=
  ⟨(i.1, i.2.1, kIx i.2.1 i.2.2.1,
      ⟨W.wcrd i / 4096, by
        have := W.wcrd_lt i
        have := wP_le i.2.1.val
        omega⟩),
    by
      show 4096 * (W.wcrd i / 4096) < wP i.2.1.val * 128
      have := W.wcrd_lt i
      omega⟩

/-- The byte of the chunk: `i mod 4096` (E0). -/
def posw (i : WinIx) : Fin 4096 := ⟨W.wcrd i % 4096, Nat.mod_lt _ (by norm_num)⟩

/-- Distinct response offsets read distinct bytes. -/
theorem waddr_inj : Function.Injective fun i => (W.chw i, W.posw i) := by
  rintro ⟨n, ⟨h, k, p, c⟩⟩ ⟨n', ⟨h', k', p', c'⟩⟩ hh
  obtain ⟨hc, hp⟩ := Prod.mk.inj hh
  have hc' : (W.chw (n, ⟨h, k, p, c⟩)).val = (W.chw (n', ⟨h', k', p', c'⟩)).val :=
    congrArg Subtype.val hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have h1' : n = n' := h1
  have h3' : h = h' := h3
  subst h1' h3'
  have hk : k = k' := Fin.castLE_injective _ h5
  subst hk
  have hd : (W.wperm h.val (p, c)).val / 4096 = (W.wperm h.val (p', c')).val / 4096 :=
    congrArg Fin.val h6
  have hm : (W.wperm h.val (p, c)).val % 4096 = (W.wperm h.val (p', c')).val % 4096 :=
    congrArg Fin.val hp
  have hcrd : W.wperm h.val (p, c) = W.wperm h.val (p', c') := Fin.ext (by omega)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((W.wperm h.val).injective hcrd)
  rfl

/-- `pub n h` on the answers of the past: the response offsets of the levels below `h` and the
`Z_q` offsets of the keys up to `E_h`. -/
def pubM (n : Fin 256) (h : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  W.pub n h x (aM a (some n) h b) (past (some n) (2 * h + 1) v)

def ctrM (n : Fin 256) (h : ℕ) (k : Fin 4096) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : W.Msg :=
  W.ctr n h k x (aM a (some n) h b) (past (some n) (2 * h + 1) v)

/-- The absorbs of root phase `n` between the keys of ranks `r − 1` and `r`. For `r = 2h + 1`
they are `pub n h` and then `body n r`, which may read the response offsets of level `h`. -/
def stepX (n : Fin 256) (r : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  (if r % 2 = 1 then W.pubM n (r / 2) x a b v else [])
    ++ W.body n r x (aM a (some n) ((r + 1) / 2) b) (past (some n) r v)

/-- The absorbs of root phase `n` on the live channel after its fold-0 nonce, up to the key of
rank `r`. -/
def tailX (n : Fin 256) (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    ℕ → List W.Msg
  | 0 => []
  | r + 1 => tailX n x a b v r ++ W.stepX n (r + 1) x a b v

/-- The absorbed prefix at the `Z_q` key of rank `r` of the transcript of root phase `p`, as
`Wire0.preK`, with the response offsets among the answers that the absorbs read. -/
def preKX (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Option (Fin 256) → ℕ → List W.Msg
  | none, _ => W.head x (aM a none 0 b)
  | some n, r => W.head x (aM a none 0 b)
      ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)

/-- The live prefix from which the previews of level `h` of root phase `n` start. -/
def baseW (n : Fin 256) (h : ℕ) (x : Request) (a : NonOff) (b : WinIx → Fin 256)
    (v : OffIx → Zq) : List W.Msg :=
  W.preKX x a b v (some n) (2 * h) ++ W.pubM n h x a b v

/-- **The absorbed prefix at `F_h` on the preview of an attempt** (E6): the live prefix, the
attempt nonce, the accepted proof-of-work nonce. -/
def winPre (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) (c : WIn) :
    List W.Msg :=
  W.baseW c.1.1 c.1.2.1.val x a b v
    ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a b v]

/-- The absorbs of the transcript of root phase `n` up to the attempt nonce of L5. -/
def fullX (n : Fin 256) (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    List W.Msg :=
  W.preKX x a b v (some n) 10 ++ W.pubM n 5 x a b v

section Congr

variable (x : Request) (a : NonOff) {b b' : WinIx → Fin 256} {v v' : OffIx → Zq}

theorem pubM_congr (n : Fin 256) (h : ℕ) (hv : ∀ i, rkI i < 2 * h + 1 → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < h → b i = b' i) :
    W.pubM n h x a b v = W.pubM n h x a b' v' := by
  unfold pubM
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]

theorem ctrM_congr (n : Fin 256) (h : ℕ) (k : Fin 4096)
    (hv : ∀ i, rkI i < 2 * h + 1 → v i = v' i) (hb : ∀ i : WinIx, i.2.1.val < h → b i = b' i) :
    W.ctrM n h k x a b v = W.ctrM n h k x a b' v' := by
  unfold ctrM
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]

theorem stepX_congr (n : Fin 256) (r : ℕ) (hv : ∀ i, rkI i < r → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < (r + 1) / 2 → b i = b' i) :
    W.stepX n r x a b v = W.stepX n r x a b' v' := by
  unfold stepX
  rw [aM_congr a (some n) le_rfl hb, past_congr (some n) le_rfl hv]
  split_ifs with hr
  · rw [W.pubM_congr x a n (r / 2) (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]
  · rfl

theorem tailX_congr (n : Fin 256) :
    ∀ (r r' : ℕ), r ≤ r' → (∀ i, rkI i < r' → v i = v' i) →
      (∀ i : WinIx, i.2.1.val < (r' + 1) / 2 → b i = b' i) →
      W.tailX n x a b v r = W.tailX n x a b' v' r
  | 0, _, _, _, _ => rfl
  | r + 1, r', hr, hv, hb => by
    show W.tailX n x a b v r ++ W.stepX n (r + 1) x a b v
      = W.tailX n x a b' v' r ++ W.stepX n (r + 1) x a b' v'
    rw [tailX_congr n r r' (Nat.le_of_succ_le hr) hv hb,
      W.stepX_congr x a n (r + 1) (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]

/-- A `Z_q` key prefix reads only the offsets of keys of smaller rank and the response offsets
of the levels whose attempts are over. -/
theorem preKX_congr (p : Option (Fin 256)) (r : ℕ) (hr : p ≠ none → 1 ≤ r)
    (hv : ∀ i, rkI i < r → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < (r + 1) / 2 → b i = b' i) :
    W.preKX x a b v p r = W.preKX x a b' v' p r := by
  have h0 : aM a none 0 b = aM a none 0 b' :=
    aM_congr a none le_rfl fun i hi => absurd hi (Nat.not_lt_zero _)
  cases p with
  | none =>
    show W.head x (aM a none 0 b) = W.head x (aM a none 0 b')
    rw [h0]
  | some n =>
    show W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)
      = W.head x (aM a none 0 b')
        ++ (W.y0 x (aM a none 0 b') (past none 1 v') ++ W.nonce (ph n) :: W.tailX n x a b' v' r)
    rw [h0, past_congr none (hr (Option.some_ne_none n)) hv,
      W.tailX_congr x a n r r le_rfl hv hb]

/-- A preview prefix reads only the `Z_q` offsets of the keys up to `E_h` and the response
offsets of the lower levels. It reads no response offset of its own level. -/
theorem winPre_congr (c : WIn) (hv : ∀ i, rkI i < 2 * c.1.2.1.val + 1 → v i = v' i)
    (hb : ∀ i : WinIx, i.2.1.val < c.1.2.1.val → b i = b' i) :
    W.winPre x a b v c = W.winPre x a b' v' c := by
  unfold winPre baseW
  rw [W.pubM_congr x a _ _ hv hb, W.ctrM_congr x a _ _ _ hv hb,
    W.preKX_congr x a (some c.1.1) (2 * c.1.2.1.val)
      (fun _ => by
        have := wP_lev (h := c.1.2.1.val) (by
          have := c.2
          unfold IsWIn at this
          omega)
        omega)
      (fun i hi => hv i (by omega)) fun i hi => hb i (by omega)]

end Congr

section Prefix

variable (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq)

theorem tailX_prefix (n : Fin 256) {r r' : ℕ} (h : r ≤ r') :
    W.tailX n x a b v r <+: W.tailX n x a b v r' := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem preKX_prefix (p : Option (Fin 256)) (r : ℕ) (hr : r ≤ 10) :
    W.preKX x a b v p r <+: W.fullX (p.getD 0) x a b v := by
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  cases p with
  | none => exact List.prefix_append _ _
  | some n =>
    obtain ⟨t, ht⟩ := W.tailX_prefix x a b v n hr
    refine ⟨t, ?_⟩
    show (W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)) ++ t
      = W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v 10)
    rw [← ht]
    simp

/-- The live prefix of every preview is a prefix of the transcript of its root phase. -/
theorem baseW_prefix (n : Fin 256) (h : ℕ) (hh : h ≤ 5) :
    W.baseW n h x a b v <+: W.fullX n x a b v := by
  rcases Nat.lt_or_ge h 5 with h4 | h5
  · have e : W.preKX x a b v (some n) (2 * h + 1)
        = W.baseW n h x a b v
          ++ W.body n (2 * h + 1) x (aM a (some n) ((2 * h + 1 + 1) / 2) b)
            (past (some n) (2 * h + 1) v) := by
      show W.head x (aM a none 0 b)
          ++ (W.y0 x (aM a none 0 b) (past none 1 v)
            ++ W.nonce (ph n) :: (W.tailX n x a b v (2 * h) ++ W.stepX n (2 * h + 1) x a b v))
        = (W.head x (aM a none 0 b)
          ++ (W.y0 x (aM a none 0 b) (past none 1 v)
            ++ W.nonce (ph n) :: W.tailX n x a b v (2 * h)) ++ W.pubM n h x a b v) ++ _
      unfold stepX
      simp only [show (2 * h + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * h + 1) / 2 = h by omega]
      simp
    exact (List.prefix_append _ _).trans
      (e ▸ W.preKX_prefix x a b v (some n) (2 * h + 1) (by omega))
  · obtain rfl : h = 5 := le_antisymm hh h5
    exact List.prefix_rfl

end Prefix

section Unread

variable (x : Request) (a : NonOff) (w' : WinV) (b : WinIx → Fin 256) (v : OffIx → Zq)

theorem pubM_setW (n : Fin 256) (h : ℕ) : W.pubM n h x (setW a w') b v = W.pubM n h x a b v := by
  unfold pubM
  rw [aM_setW]

theorem ctrM_setW (n : Fin 256) (h : ℕ) (k : Fin 4096) :
    W.ctrM n h k x (setW a w') b v = W.ctrM n h k x a b v := by
  unfold ctrM
  rw [aM_setW]

theorem stepX_setW (n : Fin 256) (r : ℕ) :
    W.stepX n r x (setW a w') b v = W.stepX n r x a b v := by
  unfold stepX
  rw [aM_setW, pubM_setW]

theorem tailX_setW (n : Fin 256) : ∀ r, W.tailX n x (setW a w') b v r = W.tailX n x a b v r
  | 0 => rfl
  | r + 1 => by
    show W.tailX n x (setW a w') b v r ++ W.stepX n (r + 1) x (setW a w') b v
      = W.tailX n x a b v r ++ W.stepX n (r + 1) x a b v
    rw [tailX_setW n r, stepX_setW]

theorem preKX_setW (p : Option (Fin 256)) (r : ℕ) :
    W.preKX x (setW a w') b v p r = W.preKX x a b v p r := by
  cases p with
  | none =>
    show W.head x (aM (setW a w') none 0 b) = W.head x (aM a none 0 b)
    rw [aM_setW]
  | some n =>
    show W.head x (aM (setW a w') none 0 b)
        ++ (W.y0 x (aM (setW a w') none 0 b) (past none 1 v)
          ++ W.nonce (ph n) :: W.tailX n x (setW a w') b v r)
      = W.head x (aM a none 0 b)
        ++ (W.y0 x (aM a none 0 b) (past none 1 v) ++ W.nonce (ph n) :: W.tailX n x a b v r)
    rw [aM_setW, tailX_setW]

theorem winPre_setW (c : WIn) : W.winPre x (setW a w') b v c = W.winPre x a b v c := by
  unfold winPre baseW
  rw [preKX_setW, pubM_setW, ctrM_setW]

end Unread

/-! ### The combined layout: `Z_q` inputs and response inputs -/

/-- The absorbed prefix at the key of an `H_off` input. -/
def preX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    HIn ⊕ WIn → List W.Msg
  | .inl c => W.preKX x a o.2 o.1 c.1.1 (rk c.1.2.1 c.1.2.2.1)
  | .inr c => W.winPre x a o.2 o.1 c

def labX : HIn ⊕ WIn → OffLab
  | .inl c => lab c
  | .inr c => labW c

/-- The order of the keys of one transcript: `E_h` is `4h`, the previews of level `h` are
`4h + 1`, and `T_{h+1} = F_h` of the kept attempt is `4h + 2`. -/
def rankX : HIn ⊕ WIn → ℕ
  | .inl c => 2 * rk c.1.2.1 c.1.2.2.1
  | .inr c => 4 * c.1.2.1.val + 1

/-- **The offsets of model M on given streams**: the capped `Z_q` sampler on the chunks of the
`Z_q` inputs, and the bytes of the chunks of the response inputs (E0). -/
def decX (Ws : HIn ⊕ WIn → Chunk 4096) : (OffIx → Zq) × (WinIx → Fin 256) :=
  (fun i => capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i)),
    fun i => byteAt (Ws (.inr (W.chw i))) (W.posw i))

theorem sepZ (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Function.Injective fun c : HIn => (W.preKX x a b v c.1.1 (rk c.1.2.1 c.1.2.2.1), lab c) := by
  rintro ⟨⟨p, l, o, j⟩, hc⟩ ⟨⟨p', l', o', j'⟩, hc'⟩ h
  obtain ⟨hpre, hlab⟩ := Prod.mk.inj h
  obtain ⟨hl, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨ho, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hj⟩ := Prod.mk.inj hlab
  have hl' : l = l' := Fin.castLE_injective _ hl
  have ho' : o = o' := Fin.castLE_injective _ ho
  have hj' : j = j' := Fin.castLE_injective _ hj
  subst hl' ho' hj'
  have hp : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some n' => exact absurd (hc'.2.2 (hc.2.1 rfl)) (Option.some_ne_none n')
    | some n =>
      cases p' with
      | none => exact absurd (hc.2.2 (hc'.2.1 rfl)) (Option.some_ne_none n)
      | some n' =>
        have h1 := List.append_cancel_left hpre
        have h2 := List.append_cancel_left h1
        exact congrArg some (ph_inj (W.nonce_inj (List.cons.inj h2).1))
  subst hp
  rfl

theorem winPre_eq (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) (c : WIn) :
    W.winPre x a b v c
      = W.head x (aM a none 0 b) ++ (W.y0 x (aM a none 0 b) (past none 1 v)
        ++ W.nonce (ph c.1.1) :: (W.tailX c.1.1 x a b v (2 * c.1.2.1.val)
          ++ (W.pubM c.1.1 c.1.2.1.val x a b v
            ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a b v]))) := by
  show (W.head x (aM a none 0 b) ++ (W.y0 x (aM a none 0 b) (past none 1 v)
      ++ W.nonce (ph c.1.1) :: W.tailX c.1.1 x a b v (2 * c.1.2.1.val))
        ++ W.pubM c.1.1 c.1.2.1.val x a b v) ++ _ = _
  simp

/-- **Freshness of the response inputs.** Two attempt previews with equal tags are the same
level and chunk. In two root phases their prefixes differ at the fold-0 nonce; in one root
phase they start from the same live prefix and differ at the attempt nonce. -/
theorem sepW (x : Request) (a : NonOff) (b : WinIx → Fin 256) (v : OffIx → Zq) :
    Function.Injective fun c : WIn => (W.winPre x a b v c, labW c) := by
  rintro ⟨⟨n, h, k, j⟩, hc⟩ ⟨⟨n', h', k', j'⟩, hc'⟩ hh
  obtain ⟨hpre, hlab⟩ := Prod.mk.inj hh
  obtain ⟨hl, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hlab⟩ := Prod.mk.inj hlab
  obtain ⟨-, hj⟩ := Prod.mk.inj hlab
  have hl' : h = h' := Fin.castLE_injective _ hl
  have hj' : j = j' := Fin.castLE_injective _ hj
  subst hl' hj'
  rw [winPre_eq, winPre_eq] at hpre
  have h1 := List.append_cancel_left hpre
  have h2 := List.append_cancel_left h1
  obtain ⟨h3, h4⟩ := List.cons.inj h2
  have hn : n = n' := ph_inj (W.nonce_inj h3)
  subst hn
  have h5 := List.append_cancel_left (List.append_cancel_left h4)
  have hk : k = k' := W.nonce_inj (List.cons.inj h5).1
  subst hk
  rfl

/-- No key prefix reads a response offset of the ideal model. -/
theorem preX_setW (x : Request) (a : NonOff) (w' : WinV)
    (o : (OffIx → Zq) × (WinIx → Fin 256)) : W.preX x (setW a w') o = W.preX x a o := by
  funext c
  rcases c with c | c
  · exact W.preKX_setW x a w' o.2 o.1 _ _
  · exact W.winPre_setW x a w' o.2 o.1 c

/-- **Distinct `H_off` inputs of the run differ in prefix or in tag.** A response input and a
`Z_q` input differ in the object field. -/
theorem sepX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    Function.Injective fun c => (W.preX x a o c, labX c) := by
  have hobj : ∀ (c : HIn) (c' : WIn), lab c ≠ labW c' := by
    intro c c' h
    have ho : c.1.2.2.1 = 1 :=
      Fin.castLE_injective (by norm_num : 8 ≤ 2 ^ 32) (congrArg (fun t : OffLab => t.2.1) h)
    have h1 := c.2.1
    rw [ho, slen_one] at h1
    exact Nat.not_lt_zero _ h1
  rintro (c | c) (c' | c') h
  · exact congrArg Sum.inl (W.sepZ x a o.2 o.1 h)
  · exact absurd (Prod.mk.inj h).2 (hobj c c')
  · exact absurd (Prod.mk.inj h).2.symm (hobj c' c)
  · exact congrArg Sum.inr (W.sepW x a o.2 o.1 h)

end WireR0

/-- The layout data with the one count that is read from the code, as `Wire.len_le`
(`completeness-final.md` Lemma 1.2, steps 1 to 4): the live channel of one root phase makes at
most 75,245 `absorb` calls with non-empty input. -/
structure WireR extends WireR0 where
  len_le : ∀ n x a b v, (toWireR0.fullX n x a b v).length ≤ 75245

namespace WireR

variable (W : WireR)

/-- **`completeness-final.md` Lemma 1.2 for the digest chains of all `H_off` inputs.** They
make at most 256 · 75,246 + 2 · (256 · 4 · 4,096) = 27,651,584 `H_side` evaluations: per root
phase the live chain, and per attempt preview of L2 to L5 the two steps of the attempt nonce
and of the accepted proof-of-work nonce. -/
theorem countX (x : Request) (a : NonOff) (o : (OffIx → Zq) × (WinIx → Fin 256)) :
    #(prefixClosure (univ.image (W.preX x a o))) ≤ 27651584 := by
  let S1 : Finset (List W.Msg) :=
    (univ : Finset (Fin 256)).biUnion fun n => (W.fullX n x a o.2 o.1).inits.toFinset
  let S2 : Finset (List W.Msg) :=
    (univ : Finset (Fin 256 × Fin 4 × Fin 4096)).biUnion fun t =>
      {W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1 ++ [W.nonce t.2.2],
        W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1
          ++ [W.nonce t.2.2, W.ctrM t.1 (t.2.1.val + 2) t.2.2 x a o.2 o.1]}
  have hsub : prefixClosure (univ.image (W.preX x a o)) ⊆ S1 ∪ S2 := by
    intro ρ
    rw [mem_prefixClosure, Finset.mem_union]
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      Finset.mem_biUnion, List.mem_toFinset, List.mem_inits, Finset.mem_insert,
      Finset.mem_singleton]
    rintro ⟨c, hp⟩
    rcases c with c | c
    · refine Or.inl ⟨c.1.1.getD 0, ?_⟩
      exact hp.trans (W.preKX_prefix x a o.2 o.1 _ _ (Nat.lt_succ_iff.1 (rk_lt _ _)))
    · have hlev := wP_lev (h := c.1.2.1.val) (by
        have := c.2
        unfold IsWIn at this
        omega)
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, c.1.2.1.val = j.val + 2 :=
        ⟨⟨c.1.2.1.val - 2, by omega⟩, by
          show c.1.2.1.val = c.1.2.1.val - 2 + 2
          omega⟩
      have hp' : ρ <+: (W.baseW c.1.1 c.1.2.1.val x a o.2 o.1 ++ [W.nonce c.1.2.2.1])
          ++ [W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] := by
        have e : W.preX x a o (Sum.inr c)
            = (W.baseW c.1.1 c.1.2.1.val x a o.2 o.1 ++ [W.nonce c.1.2.2.1])
              ++ [W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] := by
          show W.baseW c.1.1 c.1.2.1.val x a o.2 o.1
              ++ [W.nonce c.1.2.2.1, W.ctrM c.1.1 c.1.2.1.val c.1.2.2.1 x a o.2 o.1] = _
          simp
        rw [← e]
        exact hp
      rcases List.prefix_concat_iff.1 hp' with h1 | h1
      · refine Or.inr ⟨(c.1.1, j, c.1.2.2.1), Or.inr ?_⟩
        rw [h1, hj]
        simp
      · rcases List.prefix_concat_iff.1 h1 with h2 | h2
        · refine Or.inr ⟨(c.1.1, j, c.1.2.2.1), Or.inl ?_⟩
          rw [h2, hj]
        · refine Or.inl ⟨c.1.1, ?_⟩
          exact h2.trans (W.baseW_prefix x a o.2 o.1 _ _ (by omega))
  have h1 : #S1 ≤ 19262976 :=
    calc #S1 ≤ ∑ n : Fin 256, #((W.fullX n x a o.2 o.1).inits.toFinset) := Finset.card_biUnion_le
      _ ≤ ∑ _n : Fin 256, 75246 := Finset.sum_le_sum fun n _ => by
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_inits]
          exact Nat.succ_le_succ (W.len_le n x a o.2 o.1)
      _ = 19262976 := by simp
  have h2 : #S2 ≤ 8388608 :=
    calc #S2 ≤ ∑ t : Fin 256 × Fin 4 × Fin 4096,
            #({W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1 ++ [W.nonce t.2.2],
              W.baseW t.1 (t.2.1.val + 2) x a o.2 o.1
                ++ [W.nonce t.2.2, W.ctrM t.1 (t.2.1.val + 2) t.2.2 x a o.2 o.1]}
              : Finset (List W.Msg)) := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin 256 × Fin 4 × Fin 4096, 2 := Finset.sum_le_sum fun t _ => Finset.card_le_two
      _ = 8388608 := by simp
  calc #(prefixClosure (univ.image (W.preX x a o))) ≤ #(S1 ∪ S2) := Finset.card_le_card hsub
    _ ≤ #S1 + #S2 := Finset.card_union_le _ _
    _ ≤ 27651584 := by omega

/-- The derivation of E0 and E1 for the request `x`, on the layout of the protocol with
previews. The second component of the answers, the ideal `Z_q` offsets, is not read. -/
def xd (x : Request) :
    XDeriv (NonOff × (OffIx → Zq)) ((OffIx → Zq) × (WinIx → Fin 256)) (HIn ⊕ WIn) W.Msg OffLab
      (Chunk 4096) where
  dec := W.decX
  lab := WireR0.labX
  rank := WireR0.rankX
  depth := 26
  w0 := fun _ => 0
  pre a o := W.preX x a.1 o

theorem validX (x : Request) : (W.xd x).Valid 27651584 where
  rank_lt c := by
    rcases c with c | c
    · show 2 * rk c.1.2.1 c.1.2.2.1 < 26
      have := rk_lt c.1.2.1 c.1.2.2.1
      omega
    · show 4 * c.1.2.1.val + 1 < 26
      have := c.1.2.1.isLt
      omega
  pre_past a Ws Ws' c h := by
    rcases c with c | c
    · refine W.preKX_congr x a.1 c.1.1 _ (fun hp => rk_pos _ _ fun e => hp (c.2.2.2 e))
        (fun i hi => ?_) fun i hi => ?_
      · show capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i))
          = capB (seqBlocks (Ws' (.inl (W.ch i))) (W.pos i))
        rw [h (.inl (W.ch i)) (by
          show 2 * rkI i < 2 * rk c.1.2.1 c.1.2.2.1
          omega)]
      · show byteAt (Ws (.inr (W.chw i))) (W.posw i) = byteAt (Ws' (.inr (W.chw i))) (W.posw i)
        rw [h (.inr (W.chw i)) (by
          show 4 * i.2.1.val + 1 < 2 * rk c.1.2.1 c.1.2.2.1
          omega)]
    · refine W.winPre_congr x a.1 c (fun i hi => ?_) fun i hi => ?_
      · show capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i))
          = capB (seqBlocks (Ws' (.inl (W.ch i))) (W.pos i))
        rw [h (.inl (W.ch i)) (by
          show 2 * rkI i < 4 * c.1.2.1.val + 1
          omega)]
      · show byteAt (Ws (.inr (W.chw i))) (W.posw i) = byteAt (Ws' (.inr (W.chw i))) (W.posw i)
        rw [h (.inr (W.chw i)) (by
          show 4 * i.2.1.val + 1 < 4 * c.1.2.1.val + 1
          omega)]
  sep a o := W.sepX x a.1 o
  count a o := W.countX x a.1 o

/-- The streams that the run reads: one chunk per `H_off` input. -/
def streams (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) : HIn ⊕ WIn → Chunk 4096 :=
  (W.xd x).words Hs Ho z

/-- The answers of the ideal format on which the run with derived offsets is `C1Ideal.run`:
the `Z_q` offsets and the response offsets are those of the streams. -/
def runOn (Ws : HIn ⊕ WIn → Chunk 4096) (a : NonOff) : IdealSp :=
  splitE.symm (setW a (curryW (W.decX Ws).2), (W.decX Ws).1)

/-- **The run with derived offsets reads no offset of the ideal model**: neither a `Z_q` offset
nor a response offset. Its input is the same after any change of both. -/
theorem runOn_unread (x : Request) (Hs : Option (Dg × W.Msg) → Dg)
    (Ho : Dg × OffLab → Chunk 4096) (a : NonOff) (w' : WinV) (v v' : OffIx → Zq) :
    W.runOn (W.streams x Hs Ho (setW a w', v')) (setW a w') = W.runOn (W.streams x Hs Ho (a, v)) a := by
  have hp : (W.xd x).pass Hs Ho (setW a w', v') = (W.xd x).pass Hs Ho (a, v) := by
    funext Ws c
    show Ho (dig Hs (W.preX x (setW a w') (W.decX Ws) c), WireR0.labX c)
      = Ho (dig Hs (W.preX x a (W.decX Ws) c), WireR0.labX c)
    rw [W.preX_setW]
  have hs : W.streams x Hs Ho (setW a w', v') = W.streams x Hs Ho (a, v) := by
    unfold streams XDeriv.words
    rw [hp]
  unfold runOn
  rw [hs, setW_setW]

/-- **The derivation rule for the `Z_q` offsets**, as `Enc.offsets_spec`, with the prefix
computed from the derived `Z_q` offsets and the derived response offsets. -/
theorem zoff_spec (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) (i : OffIx) :
    (W.decX (W.streams x Hs Ho z)).1 i
      = seqCap (Ho (dig Hs (W.preKX x z.1 (W.decX (W.streams x Hs Ho z)).2
          (W.decX (W.streams x Hs Ho z)).1 (adr i).1 (rkI i)), lab (W.ch i))) (W.pos i) := by
  have h := congrFun ((W.xd x).words_fix (W.validX x) Hs Ho z) (Sum.inl (W.ch i))
  rw [seqCap_eq]
  exact congrArg (fun s => capB (seqBlocks s (W.pos i))) h.symm

/-- **The derivation rule for the response offsets.** The byte of response offset `i` is byte
`posw i` of `H_off(d, ℓ)`, where `ℓ` is the tag of its level with object 1 and its chunk index,
and `d` is the side digest of the prefix at `F_h` on the preview of its attempt. -/
theorem woff_spec (x : Request) (Hs : Option (Dg × W.Msg) → Dg) (Ho : Dg × OffLab → Chunk 4096)
    (z : NonOff × (OffIx → Zq)) (i : WinIx) :
    (W.decX (W.streams x Hs Ho z)).2 i
      = byteAt (Ho (dig Hs (W.winPre x z.1 (W.decX (W.streams x Hs Ho z)).2
          (W.decX (W.streams x Hs Ho z)).1 (W.chw i)), labW (W.chw i))) (W.posw i) := by
  have h := congrFun ((W.xd x).words_fix (W.validX x) Hs Ho z) (Sum.inr (W.chw i))
  exact congrArg (fun s => byteAt s (W.posw i)) h.symm

/-- The tag, the chunk and the byte of a response offset, and its attempt. -/
theorem chw_spec (i : WinIx) :
    (labW (W.chw i)).1.val = i.2.1.val ∧ (labW (W.chw i)).2.1.val = 1
      ∧ (labW (W.chw i)).2.2.1.val = 0 ∧ (labW (W.chw i)).2.2.2.val = W.wcrd i / 4096
      ∧ (W.posw i).val = W.wcrd i % 4096 ∧ (W.chw i).1.1 = i.1
      ∧ (W.chw i).1.2.2.1.val = i.2.2.1.val :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A dummy `Deriv` on the `Z_q` inputs, to reuse `Deriv.ideal_le`: only its sampler fields and
`addr_inj` are read. -/
def d0 : Deriv (NonOff × (WIn → Chunk 4096)) OffIx HIn Zq Unit HIn (Chunk 4096) (Fin 4096) Blk where
  blocks := seqBlocks
  capB := capB
  sampB := sampB
  ch := W.ch
  pos := W.pos
  lab := id
  rank := fun _ => 0
  depth := 1
  z0 := 0
  pre := fun _ _ _ => []

theorem valid0 : W.d0.Valid ((99 / 2 ^ 32) ^ 8) 1 where
  blocks_bal := seqBlocks_bal 4096
  cap_of_samp := cap_of_samp
  samp_bal := samp_bal
  samp_none := uPr_fb.le
  addr_inj := W.addr_inj
  rank_lt _ := Nat.zero_lt_one
  pre_past _ _ _ _ _ := rfl
  sep _ _ := fun _ _ h => (Prod.mk.inj h).2
  count _ _ := card_prefixClosure_const _ fun _ => rfl

/-- The bytes that the response offsets read on uniform chunks are independent and uniform. -/
theorem wbytes_bal :
    Bal (fun Ww : WIn → Chunk 4096 => fun i => byteAt (Ww (W.chw i)) (W.posw i)) :=
  bal_read byteAt byteAt_bal (fun i => (W.chw i, W.posw i)) W.waddr_inj

set_option synthInstance.maxSize 4096 in
/-- **Sampler step of Lemma 1.1 (M_1 to M\*), with the response offsets.** On independent
uniform chunks, one per `H_off` input, the run with derived offsets aborts with at most the
ideal probability plus `ε_samp`. The `Z_q` offsets cost the cap of the sampler
(`Deriv.ideal_le`); the response offsets cost nothing (`bal_setW`, `wbytes_bal`). -/
theorem ideal_le (x : Request) :
    uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096))
        (fun y => C1Ideal.run x (W.runOn y.2 y.1.1).1 (W.runOn y.2 y.1.1).2 = none)
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp := by
  let Ab : (NonOff × (WIn → Chunk 4096)) × (OffIx → Zq) → Prop := fun z =>
    C1Ideal.run x
      (splitE.symm (setW z.1.1 (curryW fun i => byteAt (z.1.2 (W.chw i)) (W.posw i)), z.2)).1
      (splitE.symm (setW z.1.1 (curryW fun i => byteAt (z.1.2 (W.chw i)) (W.posw i)), z.2)).2
        = none
  have h1 := W.d0.ideal_le W.valid0 Ab Unit
  let σ : (NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)
      ≃ (((NonOff × (WIn → Chunk 4096)) × (OffIx → Zq)) × Unit) × (HIn → Chunk 4096) :=
    ⟨fun y => ((((y.1.1, fun c => y.2 (.inr c)), y.1.2), ()), fun c => y.2 (.inl c)),
      fun z => ((z.1.1.1.1, z.1.1.2), Sum.elim z.2 z.1.1.1.2),
      fun y => Prod.ext rfl (funext fun c => by cases c <;> rfl),
      fun _ => rfl⟩
  have h2 := (bal_equiv σ).uPr
    (fun y : (((NonOff × (WIn → Chunk 4096)) × (OffIx → Zq)) × Unit) × (HIn → Chunk 4096) =>
      Ab (y.1.1.1, W.d0.capvec y.2))
  have hΨ := bal_setW.comp
    (Bal.prodMap (bal_id (α := NonOff)) ((bal_equiv curryW).comp W.wbytes_bal))
  have h3 := (Bal.prodMap hΨ (bal_id (α := OffIx → Zq))).uPr
    (fun z : NonOff × (OffIx → Zq) => C1Ideal.run x (splitE.symm z).1 (splitE.symm z).2 = none)
  have h4 := (bal_equiv splitE.symm).uPr
    (fun ω : Pre × (Fin 256 → C1Spec.Phase) => C1Ideal.run x ω.1 ω.2 = none)
  have hc : (Fintype.card OffIx : ℝ) * (99 / 2 ^ 32) ^ 8 = epsSamp := by
    rw [card_offIx]
    unfold epsSamp
    norm_num
  rw [hc] at h1
  refine le_of_eq_of_le h2 (h1.trans_eq ?_)
  rw [← h4]
  exact congrArg (· + epsSamp) h3

end WireR

/-- **Model M at C1 with every offset derived.** The ideal part is `C1Ideal`. The derived run
reads the side digest table and the offset table, computes every `Z_q` offset and the response
offset of every attempt preview of L2 to L5 (`WireR.zoff_spec`, `WireR.woff_spec`), and runs
P_256 on these offsets and on the other answers. The offset coordinates of `Pre` and of the
phases, and the response offsets inside the attempt answers, are not read. -/
def C1DerivedR (W : WireR) : DerivedChainModel where
  toFoldChainModel := C1Ideal
  Derive := (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096)
  runDerived x g D ω :=
    C1Ideal.run x
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).1
      (W.runOn (W.streams x D.1 D.2 (splitE (g, ω))) (splitE (g, ω)).1).2

theorem C1DerivedR_ideal (W : WireR) : (C1DerivedR W).toFoldChainModel = C1Ideal := rfl

set_option synthInstance.maxSize 4096 in
set_option exponentiation.threshold 300 in
/-- **`completeness-final.md` Lemma 1.1, one-sided, at C1, with the response offsets derived.**
For every request, P_256 aborts with all offsets derived with probability at most its abort
probability with ideal offsets, plus `ε_samp`, plus `27,651,584² / 2^257`. -/
theorem transferR_N (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1DerivedR W).Pre × (Fin 256 → (C1DerivedR W).Phase))
          (fun ω => (C1DerivedR W).run x ω.1 ω.2 = none)
        + epsSamp + (27651584 : ℝ) ^ 2 / 2 ^ 257 := by
  let X : (NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096) → Prop := fun y =>
    C1Ideal.run x (W.runOn y.2 y.1.1).1 (W.runOn y.2 y.1.1).2 = none
  have h := (W.xd x).transfer (W.validX x) (Dg := Dg) X
  let e : (C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase)
      ≃ (NonOff × (OffIx → Zq)) × (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096) :=
    ⟨fun ω => (splitE (ω.1, ω.2.2), ω.2.1),
      fun y => ((splitE.symm y.1).1, y.2, (splitE.symm y.1).2),
      fun ω => by simp only [Prod.mk.eta, Equiv.symm_apply_apply],
      fun y => by simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  have hL := (bal_equiv e).uPr
    (fun y : (NonOff × (OffIx → Zq)) × (Option (Dg × W.Msg) → Dg) ×
        (Dg × OffLab → Chunk 4096) => X (y.1, (W.xd x).words y.2.1 y.2.2 y.1))
  have hI : uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)) X
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp := W.ideal_le x
  have hd : (2 : ℝ) * (Fintype.card Dg : ℝ) = 2 ^ 257 := by
    rw [Fintype.card_fin]
    norm_num
  have hN : ((27651584 : ℕ) : ℝ) = 27651584 := by norm_num
  rw [hd, hN] at h
  have h5 : uPr ((NonOff × (OffIx → Zq)) × (HIn ⊕ WIn → Chunk 4096)) X
        + (27651584 : ℝ) ^ 2 / 2 ^ 257
      ≤ uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Ideal.run x ω.1 ω.2 = none)
        + epsSamp + (27651584 : ℝ) ^ 2 / 2 ^ 257 := add_le_add hI le_rfl
  exact le_of_eq_of_le hL (h.trans h5)

/-- **The transfer hypothesis `hT` of `abortBound_of_transfer`** for the model with every
offset derived: 27,651,584 is below the count of `completeness-final.md` Lemma 1.2(a),
50,721,536, and so below the count of Lemma 1.2(c) in `epsColl`. -/
theorem hT_R (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ uPr ((C1DerivedR W).Pre × (Fin 256 → (C1DerivedR W).Phase))
          (fun ω => (C1DerivedR W).run x ω.1 ω.2 = none)
        + epsSamp + epsColl := by
  have h := transferR_N W x
  have h1 : (27651584 : ℝ) ^ 2 / 2 ^ 257 ≤ epsColl := by
    unfold epsColl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) 2
  exact h.trans (by gcongr)

/-- The count of the model is within the budget of Lemma 1.2(a) and of Lemma 1.2(c). -/
theorem count_le : 27651584 ≤ 50721536 ∧ 50721536 ≤ 4465382391808
    ∧ 27651584 = 256 * 75246 + 2 * (256 * 4 * 4096) := by norm_num

/-- **Theorem 8.1 for model M with the `Z_q` offsets and the response offsets derived, from
the ideal bound.** -/
theorem abortBound_R (W : WireR) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1DerivedR W) :=
  abortBound_of_transfer (C1DerivedR W) hI (hT_R W)

/-- **The layout data are not vacuous.** -/
theorem WireR.nonempty : Nonempty WireR :=
  ⟨{ Msg := Fin 8 → Fin 256
     nonce := lebWord
     nonce_inj := lebWord_inj
     perm := fun _ _ => Equiv.refl _
     head := fun _ _ => []
     y0 := fun _ _ _ => []
     body := fun _ _ _ _ _ => []
     wperm := fun _ => finProdFinEquiv
     pub := fun _ _ _ _ _ => []
     ctr := fun _ _ _ _ _ _ => fun _ => 0
     len_le := fun n x a b v => by
       simp [WireR0.fullX, WireR0.preKX, WireR0.tailX, WireR0.stepX, WireR0.pubM] }⟩

end C1

end AkitaOffset

end

#print axioms AkitaOffset.bal_piMap
#print axioms AkitaOffset.XDeriv.words_fix
#print axioms AkitaOffset.XDeriv.transfer
#print axioms AkitaOffset.C1.wsite_total
#print axioms AkitaOffset.C1.wchunks_total
#print axioms AkitaOffset.C1.byteAt_val
#print axioms AkitaOffset.C1.byteAt_bal
#print axioms AkitaOffset.C1.red32_bal
#print axioms AkitaOffset.C1.red64_bal
#print axioms AkitaOffset.C1.bal_setAt
#print axioms AkitaOffset.C1.bal_setW
#print axioms AkitaOffset.C1.WireR0.waddr_inj
#print axioms AkitaOffset.C1.WireR0.preKX_congr
#print axioms AkitaOffset.C1.WireR0.winPre_congr
#print axioms AkitaOffset.C1.WireR0.sepW
#print axioms AkitaOffset.C1.WireR0.sepX
#print axioms AkitaOffset.C1.WireR.countX
#print axioms AkitaOffset.C1.WireR.validX
#print axioms AkitaOffset.C1.WireR.zoff_spec
#print axioms AkitaOffset.C1.WireR.woff_spec
#print axioms AkitaOffset.C1.WireR.chw_spec
#print axioms AkitaOffset.C1.WireR.runOn_unread
#print axioms AkitaOffset.C1.WireR.wbytes_bal
#print axioms AkitaOffset.C1.WireR.ideal_le
#print axioms AkitaOffset.C1.C1DerivedR_ideal
#print axioms AkitaOffset.C1.transferR_N
#print axioms AkitaOffset.C1.hT_R
#print axioms AkitaOffset.C1.count_le
#print axioms AkitaOffset.C1.abortBound_R
#print axioms AkitaOffset.C1.WireR.nonempty
