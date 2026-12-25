import Mathlib

/-! The model `C1Ideal` of the F′ fold chain at configuration C1 under policy P_256, in the
ideal-offset model M\* of `offset/completeness-final.md` Section 1.1, with the deterministic part
of Theorem 8.1: the inclusion of `completeness-v2.md` Lemma 4.1, the covering of Lemma 4.4, the
product shape of Lemma 4.2, and the assembly "row bounds imply the abort bound".

`lean-check.sh` checks single files, so two blocks are restated with identical text: namespace
`Chain` from `offset/swarm/s15-lean-probability/Chain.lean` (lines 16 to 316), the definitions
`half`, `lowDigit` and `top` of `offset/lean/OffsetDigits.lean` (lines 19 to 26) and the
definitions of `offset/lean-plan/Target.lean` (lines 14 to 74). `model/build.sh` copies them. -/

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

/-- Row T_4in: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`
and `S_4`, one L2 attempt and one L3 attempt. -/
def Row4in (e4 τ : ℝ) : Prop :=
  ∀ (bl3 bl4 : BinLay) (s : S2),
    uPr ((Ph 2 × At 2) × (Ph 3 × At 3)) (E4loc bl3 bl4 e4 s) ≤ τ

/-- Row T_4ex: for every filter, layout and legal `S_4` with `E(S_4) ≤ E*_4`, all 4,096
attempts are rejected with probability at most `τ`. -/
def Row4ex (e4 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 F bl s (a k)) ≤ τ

/-- Row T_5in, energy: for every legal `S_4` with `E(S_4) ≤ E*_4`, over uniform field cells of
`S_5` and the 4,096 attempts, the first admitted attempt gives `E(S_5) > E*_5`. -/
def Row5inE (e4 e5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧ e5 < E5 s5)
      ≤ τ

/-- Row T_5in, range state: the same with `π_5(S_5) > θ_5`. -/
def Row5inS (e4 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧
        θ5 < pi5 F s5) ≤ τ

/-- Row T_5ex: for every legal `S_5 ∈ 𝒮_5`. -/
def Row5ex (e5 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Fin 4096 → At 5) (fun a => ∀ k, ¬ adm5 F s (a k)) ≤ τ

/-- Row T_Tin: for every legal `S_5 ∈ 𝒮_5`, over uniform field cells of `S_T` and the 4,096
attempts, the first admitted attempt gives `E(S_T) > x_T`. -/
def RowTin (e5 θ5 xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ s6, firstSome 4096 (fun k => try5 F s w.1 (w.2 k)) = some s6 ∧ xT < ET s6)
      ≤ τ

/-- Row T_Tex: for every legal `S_T` with `E(S_T) ≤ x_T`. -/
def RowTex (xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 6), Legal6 s → ET s ≤ xT →
    uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT F s (a k)) ≤ τ

/-- Row δ: a field pool of the phase runs out or a tensor factor is zero. -/
def RowDelta (δ : ℝ) : Prop := uPr Front frontZF ≤ δ

/-- Section 6.4: one search at a target from 1 to 57 fails with probability at most `e`. -/
def RowPow (e : ℝ) : Prop :=
  ∀ g, 1 ≤ g → g ≤ 57 → uPr (Search g) (fun a => ¬ searchOK g a) ≤ e

/-! ### The events of the rows on a root phase -/

variable (x : Request) (g : Pre)

def sh2 (f : Front) (s : S2) : Ph 2 ≃ Ph 2 := shiftEquiv (x.imgT2 g f s) (x.imgE2 g f s)

def sh3 (f : Front) (s : St 3) : Ph 3 ≃ Ph 3 := shiftEquiv (x.imgT3 g f s) (x.imgE3 g f s)

def sh4 (f : Front) (s : St 4) : Ph 4 ≃ Ph 4 := shiftEquiv (x.imgT4 g f s) (x.imgE4 g f s)

def sh5 (f : Front) (s : St 5) : Ph 5 ≃ Ph 5 := shiftEquiv (x.imgT5 g f s) (x.imgE5 g f s)

/-- X0: the L0 attempt of the phase is rejected. -/
def X0 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i0 (fun _ => True) fun _ s w => ¬ ok0 x.unrank0 s (w.2.2 0)

/-- X1: the chain's tests reach L1 and its attempt is rejected. -/
def X1 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i1 (fun _ => True) fun _ s w => ¬ ok1 s (w.2.2 0)

/-- X2. -/
def X2 : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i2 (fun _ => True) fun _ s w => ¬ ok2 s (w.2.2 0)

/-- X3: the chain's tests reach L2, its L2 attempt passes and its L3 attempt is rejected. -/
def X3 : C1Spec.Phase → Prop :=
  C1Spec.Ev2 x g i2 i3 (fun _ => True) fun f s w2 w3 =>
    X3loc x.binLay3 s ((sh2 x g f s w2.1, w2.2.2 0), w3.2.2 0)

/-- 𝔈_4: the chain's tests reach L4 and `E(S_4) > E*_4`. -/
def XE4 (e4 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev2 x g i2 i3 (fun _ => True) fun f s w2 w3 =>
    E4loc x.binLay3 x.binLay4 e4 s
      ((sh2 x g f s w2.1, w2.2.2 0),
        (sh3 x g f (mkWit (y2 s (w2.2.2 0)) (sh2 x g f s w2.1)) w3.1, w3.2.2 0))

/-- The good inputs of L4. -/
def Good4 (e4 : ℝ) (s : St 4) : Prop := Legal4 s ∧ E4 x.binLay4 s ≤ e4

/-- The good inputs of L5. -/
def Good5 (e5 θ5 : ℝ) (s : St 5) : Prop := Legal5 s ∧ In5 x.filter e5 θ5 s

/-- The good inputs of T. -/
def Good6 (xT : ℝ) (s : St 6) : Prop := Legal6 s ∧ ET s ≤ xT

/-- 𝔛_4: the tests reach L4, `S_4` is legal with `E(S_4) ≤ E*_4`, and all 4,096 attempts are
rejected. -/
def XX4 (e4 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun _ s w => ∀ k, ¬ adm4 x.filter x.binLay4 s (w.2.2 k)

/-- 𝔈_5, energy part: the tests reach L4 with `E(S_4) ≤ E*_4` and the kept attempt gives
`E(S_5) > E*_5`. -/
def XE5E (e4 e5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun f s w =>
    ∃ s5, firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g f s w.1) (w.2.2 k)) = some s5 ∧
      e5 < E5 s5

/-- 𝔈_5, range-state part: the kept attempt gives `π_5(S_5) > θ_5`. -/
def XE5S (e4 θ5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i4 (Good4 x e4) fun f s w =>
    ∃ s5, firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g f s w.1) (w.2.2 k)) = some s5 ∧
      θ5 < pi5 x.filter s5

/-- 𝔛_5: the tests reach L5 with `S_5 ∈ 𝒮_5` and all attempts are rejected. -/
def XX5 (e5 θ5 : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i5 (Good5 x e5 θ5) fun _ s w => ∀ k, ¬ adm5 x.filter s (w.2.2 k)

/-- 𝔈_T: the tests reach L5 with `S_5 ∈ 𝒮_5` and the kept attempt gives `E(S_T) > x_T`. -/
def XET (e5 θ5 xT : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i5 (Good5 x e5 θ5) fun f s w =>
    ∃ s6, firstSome _ (fun k => try5 x.filter s (sh5 x g f s w.1) (w.2.2 k)) = some s6 ∧
      xT < ET s6

/-- 𝔛_T: the tests reach T with `E(S_T) ≤ x_T` and all attempts are rejected. -/
def XXT (xT : ℝ) : C1Spec.Phase → Prop :=
  C1Spec.Ev1 x g i6 (Good6 xT) fun _ s w => ∀ k, ¬ admT x.filter s (w.2.2 k)

/-! ### What the chain's tests give at each stage -/

theorem reach3 (p : C1Spec.Phase) (s3 : St 3)
    (h : C1Spec.reach x g p.1 3 (by norm_num) p.2 = some s3) :
    ∃ s2 : S2, C1Spec.reach x g p.1 2 (by norm_num) p.2 = some s2 ∧ ok2 s2 ((p.2 i2).2.2 0) ∧
      s3 = mkWit (y2 s2 ((p.2 i2).2.2 0)) (sh2 x g p.1 s2 (p.2 i2).1) := by
  obtain ⟨s2, h2, hk⟩ := (C1Spec.reach_succ x g p.1 2 (by norm_num) p.2 s3).1 h
  have hk' : (if ok2 s2 ((p.2 i2).2.2 0) then
      some (mkWit (y2 s2 ((p.2 i2).2.2 0)) (sh2 x g p.1 s2 (p.2 i2).1)) else none) = some s3 :=
    (C1Spec.kept_one x g p.1 2 s2 _ (show (2 : ℕ) ≤ 3 by norm_num)).symm.trans hk
  obtain ⟨hok, hs⟩ := ite_some hk'
  exact ⟨s2, h2, hok, hs.symm⟩

theorem reach4 (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) :
    ∃ s3 : St 3, C1Spec.reach x g p.1 3 (by norm_num) p.2 = some s3 ∧
      ok3 x.binLay3 s3 ((p.2 i3).2.2 0) ∧
      s4 = mkWit (y3 x.binLay3 s3 ((p.2 i3).2.2 0)) (sh3 x g p.1 s3 (p.2 i3).1) := by
  obtain ⟨s3, h3, hk⟩ := (C1Spec.reach_succ x g p.1 3 (by norm_num) p.2 s4).1 h
  have hk' : (if ok3 x.binLay3 s3 ((p.2 i3).2.2 0) then
      some (mkWit (y3 x.binLay3 s3 ((p.2 i3).2.2 0)) (sh3 x g p.1 s3 (p.2 i3).1)) else none)
      = some s4 :=
    (C1Spec.kept_one x g p.1 3 s3 _ (show (3 : ℕ) ≤ 3 by norm_num)).symm.trans hk
  obtain ⟨hok, hs⟩ := ite_some hk'
  exact ⟨s3, h3, hok, hs.symm⟩

theorem reach5 (p : C1Spec.Phase) (s5 : St 5)
    (h : C1Spec.reach x g p.1 5 (by norm_num) p.2 = some s5) :
    ∃ s4 : St 4, C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4 ∧
      firstSome _ (fun k => try4 x.filter x.binLay4 s4 (sh4 x g p.1 s4 (p.2 i4).1)
        ((p.2 i4).2.2 k)) = some s5 := by
  obtain ⟨s4, h4, hk⟩ := (C1Spec.reach_succ x g p.1 4 (by norm_num) p.2 s5).1 h
  exact ⟨s4, h4,
    (C1Spec.kept_all x g p.1 4 s4 _ (show ¬ (4 : ℕ) ≤ 3 by norm_num)).symm.trans hk⟩

theorem reach6 (p : C1Spec.Phase) (s6 : St 6)
    (h : C1Spec.reach x g p.1 6 (by norm_num) p.2 = some s6) :
    ∃ s5 : St 5, C1Spec.reach x g p.1 5 (by norm_num) p.2 = some s5 ∧
      firstSome _ (fun k => try5 x.filter s5 (sh5 x g p.1 s5 (p.2 i5).1)
        ((p.2 i5).2.2 k)) = some s6 := by
  obtain ⟨s5, h5, hk⟩ := (C1Spec.reach_succ x g p.1 5 (by norm_num) p.2 s6).1 h
  exact ⟨s5, h5,
    (C1Spec.kept_all x g p.1 5 s5 _ (show ¬ (5 : ℕ) ≤ 3 by norm_num)).symm.trans hk⟩

omit x g in
theorem try4_legal {F : Filter} {bl : BinLay} {s : St 4} {c : Ph 4} {a : At 4} {s5 : St 5}
    (h : try4 F bl s c a = some s5) : Legal5 s5 := by
  unfold try4 at h
  obtain ⟨m, -, hC, rfl⟩ := bind_ite_some h
  exact hC.2

omit x g in
theorem try5_legal {F : Filter} {s : St 5} {c : Ph 5} {a : At 5} {s6 : St 6}
    (h : try5 F s c a = some s6) : Legal6 s6 := by
  unfold try5 at h
  obtain ⟨m, -, hC, rfl⟩ := bind_ite_some h
  exact hC.2

omit x g in
theorem try4_none {F : Filter} {bl : BinLay} {s : St 4} {c : Ph 4} {a : At 4}
    (h : try4 F bl s c a = none) : ¬ adm4 F bl s a := by
  rintro ⟨m, hm, hC⟩
  unfold try4 at h
  exact bind_ite_none h m hm hC

omit x g in
theorem try5_none {F : Filter} {s : St 5} {c : Ph 5} {a : At 5}
    (h : try5 F s c a = none) : ¬ adm5 F s a := by
  rintro ⟨m, hm, hC⟩
  unfold try5 at h
  exact bind_ite_none h m hm hC

omit x g in
theorem tryT_none {F : Filter} {s : St 6} {a : At 6} (h : tryT F s a = none) :
    ¬ admT F s a := by
  rintro ⟨m, hm, hC⟩
  unfold tryT at h
  exact bind_ite_none h m hm hC

/-- The chain's tests reach L4 with `E(S_4) > E*_4`: that is 𝔈_4. -/
theorem XE4_of (e4 : ℝ) (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) (he : e4 < E4 x.binLay4 s4) :
    XE4 x g e4 p := by
  obtain ⟨s3, h3, hok3, rfl⟩ := reach4 x g p s4 h
  obtain ⟨s2, h2, hok2, rfl⟩ := reach3 x g p s3 h3
  exact Exists.intro s2 (And.intro h2 (And.intro trivial (And.intro hok2 (And.intro hok3 he))))

theorem legal4_of (p : C1Spec.Phase) (s4 : St 4)
    (h : C1Spec.reach x g p.1 4 (by norm_num) p.2 = some s4) : Legal4 s4 := by
  obtain ⟨s3, -, hok3, rfl⟩ := reach4 x g p s4 h
  exact hok3

/-- **completeness-v2.md Lemma 4.4 (covering).** A failing candidate chain lies in the union of
the twelve row events, for every choice of the thresholds `E*_4`, `E*_5`, `θ_5` and `x_T`. -/
theorem cover_rows (e4 e5 θ5 xT : ℝ) (p : C1Spec.Phase) (h : C1Spec.chain x g p = .fail) :
    X0 x g p ∨ X1 x g p ∨ X2 x g p ∨ X3 x g p ∨ XE4 x g e4 p ∨ XX4 x g e4 p ∨
      XE5E x g e4 e5 p ∨ XE5S x g e4 θ5 p ∨ XX5 x g e5 θ5 p ∨ XET x g e5 θ5 xT p ∨
      XXT x g xT p ∨ frontZF p.1 := by
  rcases C1Spec.cover x g p h with hz | ⟨⟨j, hj⟩, s, hr, hk⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr hz))))))))))
  interval_cases j
  · refine Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_)))
    exact ite_none (a := x.build1 g p.1 s ((p.2 i0).2.2 0))
      ((C1Spec.kept_one x g p.1 0 s _ (show (0 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · refine Or.inr (Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_))))
    exact ite_none (a := x.build2 g p.1 s (p.2 i1).1 ((p.2 i1).2.2 0))
      ((C1Spec.kept_one x g p.1 1 s _ (show (1 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · refine Or.inr (Or.inr (Or.inl (Exists.intro s (And.intro hr (And.intro trivial ?_)))))
    exact ite_none (a := mkWit (y2 s ((p.2 i2).2.2 0)) (sh2 x g p.1 s (p.2 i2).1))
      ((C1Spec.kept_one x g p.1 2 s _ (show (2 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
  · have hn : ¬ ok3 x.binLay3 s ((p.2 i3).2.2 0) :=
      ite_none (a := mkWit (y3 x.binLay3 s ((p.2 i3).2.2 0)) (sh3 x g p.1 s (p.2 i3).1))
        ((C1Spec.kept_one x g p.1 3 s _ (show (3 : ℕ) ≤ 3 by norm_num)).symm.trans hk)
    obtain ⟨s2, h2, hok2, rfl⟩ := reach3 x g p s hr
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s2 (And.intro h2 (And.intro trivial (And.intro hok2 hn)))))))
  · by_cases he : e4 < E4 x.binLay4 s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s hr he)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s (And.intro hr (And.intro ⟨legal4_of x g p s hr, not_lt.1 he⟩ ?_))))))))
      have hk' : firstSome _ (fun k => try4 x.filter x.binLay4 s (sh4 x g p.1 s (p.2 i4).1)
          ((p.2 i4).2.2 k)) = none :=
        (C1Spec.kept_all x g p.1 4 s _ (show ¬ (4 : ℕ) ≤ 3 by norm_num)).symm.trans hk
      exact fun k => try4_none (firstSome_none _ _ hk' k)
  · obtain ⟨s4, h4, hf4⟩ := reach5 x g p s hr
    by_cases he : e4 < E4 x.binLay4 s4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s4 h4 he)))))
    have hg4 : Good4 x e4 s4 := ⟨legal4_of x g p s4 h4, not_lt.1 he⟩
    by_cases he5 : e5 < E5 s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4 (Exists.intro s (And.intro hf4 he5)))))))))))
    by_cases hs5 : θ5 < pi5 x.filter s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s (And.intro hf4 hs5))))))))))))
    obtain ⟨k4, hk4⟩ := firstSome_some _ _ _ hf4
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s (And.intro hr (And.intro
        ⟨try4_legal hk4, not_lt.1 he5, not_lt.1 hs5⟩ ?_)))))))))))
    have hk' : firstSome _ (fun k => try5 x.filter s (sh5 x g p.1 s (p.2 i5).1)
        ((p.2 i5).2.2 k)) = none :=
      (C1Spec.kept_all x g p.1 5 s _ (show ¬ (5 : ℕ) ≤ 3 by norm_num)).symm.trans hk
    exact fun k => try5_none (firstSome_none _ _ hk' k)
  · obtain ⟨s5, h5, hf5⟩ := reach6 x g p s hr
    obtain ⟨s4, h4, hf4⟩ := reach5 x g p s5 h5
    by_cases he : e4 < E4 x.binLay4 s4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XE4_of x g e4 p s4 h4 he)))))
    have hg4 : Good4 x e4 s4 := ⟨legal4_of x g p s4 h4, not_lt.1 he⟩
    by_cases he5 : e5 < E5 s5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s5 (And.intro hf4 he5)))))))))))
    by_cases hs5 : θ5 < pi5 x.filter s5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s4 (And.intro h4 (And.intro hg4
          (Exists.intro s5 (And.intro hf4 hs5))))))))))))
    obtain ⟨k4, hk4⟩ := firstSome_some _ _ _ hf4
    have hg5 : Good5 x e5 θ5 s5 := ⟨try4_legal hk4, not_lt.1 he5, not_lt.1 hs5⟩
    by_cases heT : xT < ET s
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Exists.intro s5 (And.intro h5 (And.intro hg5
          (Exists.intro s (And.intro hf5 heT))))))))))))))
    obtain ⟨k5, hk5⟩ := firstSome_some _ _ _ hf5
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Exists.intro s (And.intro hr (And.intro ⟨try5_legal hk5, not_lt.1 heT⟩ ?_)))))))))))))
    have hk' : firstSome _ (fun k => tryT x.filter s ((p.2 i6).2.2 k)) = none :=
      (C1Spec.kept_all x g p.1 6 s _ (show ¬ (6 : ℕ) ≤ 3 by norm_num)).symm.trans hk
    exact fun k => tryT_none (firstSome_none _ _ hk' k)

/-! ### Each row bound on the phase -/

theorem X0_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row0 ρ) : uPr C1Spec.Phase (X0 x g) ≤ ρ :=
  C1Spec.lift_one x g i0 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 0) (fun _ hw => hw) (h x.unrank0 s)

theorem X1_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row1 ρ) : uPr C1Spec.Phase (X1 x g) ≤ ρ :=
  C1Spec.lift_one x g i1 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 1) (fun _ hw => hw) (h s)

theorem X2_le {ρ : ℝ} (hρ : 0 ≤ ρ) (h : Row2 ρ) : uPr C1Spec.Phase (X2 x g) ≤ ρ :=
  C1Spec.lift_one x g i2 _ _ hρ fun _ s _ =>
    uPr_comp_le (C1Spec.bal_att0 2) (fun _ hw => hw) (h s)

theorem X3_le {π : ℝ} (hπ : 0 ≤ π) (h : Row3 π) : uPr C1Spec.Phase (X3 x g) ≤ π :=
  C1Spec.lift_two x g i2 i3 (by decide) _ _ hπ fun f s _ =>
    uPr_comp_le
      (Bal.prodMap
        ((bal_equiv ((sh2 x g f s).prodCongr (Equiv.refl (At 2)))).comp (C1Spec.bal_phi_att0 2))
        (C1Spec.bal_att0 3))
      (fun _ hw => hw) (h x.binLay3 s)

theorem XE4_le (e4 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row4in e4 τ) :
    uPr C1Spec.Phase (XE4 x g e4) ≤ τ :=
  C1Spec.lift_two x g i2 i3 (by decide) _ _ hτ fun f s _ =>
    uPr_comp_le
      ((bal_equiv (Equiv.prodShear ((sh2 x g f s).prodCongr (Equiv.refl (At 2)))
          fun u : Ph 2 × At 2 =>
            (sh3 x g f (mkWit (y2 s u.2) (sh2 x g f s u.1))).prodCongr (Equiv.refl (At 3)))).comp
        (Bal.prodMap (C1Spec.bal_phi_att0 2) (C1Spec.bal_phi_att0 3)))
      (fun _ hw => hw) (h x.binLay3 x.binLay4 s)

theorem XX4_le (e4 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row4ex e4 τ) :
    uPr C1Spec.Phase (XX4 x g e4) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 4) (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XE5E_le (e4 e5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5inE e4 e5 τ) :
    uPr C1Spec.Phase (XE5E x g e4 e5) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh4 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 4)))).comp
        (C1Spec.bal_phi_atts 4))
      (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XE5S_le (e4 θ5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5inS e4 θ5 τ) :
    uPr C1Spec.Phase (XE5S x g e4 θ5) ≤ τ :=
  C1Spec.lift_one x g i4 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh4 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 4)))).comp
        (C1Spec.bal_phi_atts 4))
      (fun _ hw => hw) (h x.filter x.binLay4 s hs.1 hs.2)

theorem XX5_le (e5 θ5 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : Row5ex e5 θ5 τ) :
    uPr C1Spec.Phase (XX5 x g e5 θ5) ≤ τ :=
  C1Spec.lift_one x g i5 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 5) (fun _ hw => hw) (h x.filter s hs.1 hs.2)

theorem XET_le (e5 θ5 xT : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : RowTin e5 θ5 xT τ) :
    uPr C1Spec.Phase (XET x g e5 θ5 xT) ≤ τ :=
  C1Spec.lift_one x g i5 _ _ hτ fun f s hs =>
    uPr_comp_le
      ((bal_equiv ((sh5 x g f s).prodCongr (Equiv.refl (Fin 4096 → At 5)))).comp
        (C1Spec.bal_phi_atts 5))
      (fun _ hw => hw) (h x.filter s hs.1 hs.2)

theorem XXT_le (xT : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (h : RowTex xT τ) :
    uPr C1Spec.Phase (XXT x g xT) ≤ τ :=
  C1Spec.lift_one x g i6 _ _ hτ fun _ s hs =>
    uPr_comp_le (C1Spec.bal_atts 6) (fun _ hw => hw) (h x.filter s hs.1 hs.2)

omit x g in
theorem Z_le {δ : ℝ} (h : RowDelta δ) : uPr C1Spec.Phase (fun p => frontZF p.1) ≤ δ :=
  uPr_comp_le (bal_fst (α := C1Spec.Front) (β := C1Spec.Om)) (fun _ hw => hw) h

/-! ### The assembly -/

/-- **The per-chain bound `Pr[R_n | 𝒢] ≤ B` of completeness-v2.md Section 4**, from the twelve
rows of the table of `completeness-final.md` Section 7. The thresholds are free: the rows are
needed for one choice of them. -/
theorem chain_le (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001) :
    uPr C1Spec.Phase (fun p => C1Spec.chain x g p = .fail) ≤ B := by
  refine (uPr_mono (cover_rows x g e4 e5 θ5 xT)).trans ?_
  refine (uPr_or_bound (X0_le x g (by norm_num) h0)
    (uPr_or_bound (X1_le x g (by norm_num) h1)
    (uPr_or_bound (X2_le x g (by norm_num) h2)
    (uPr_or_bound (X3_le x g (by norm_num) h3)
    (uPr_or_bound (XE4_le x g e4 (by norm_num) h4i)
    (uPr_or_bound (XX4_le x g e4 (by norm_num) h4x)
    (uPr_or_bound (XE5E_le x g e4 e5 (by norm_num) h5e)
    (uPr_or_bound (XE5S_le x g e4 θ5 (by norm_num) h5s)
    (uPr_or_bound (XX5_le x g e5 θ5 (by norm_num) h5x)
    (uPr_or_bound (XET_le x g e5 θ5 xT (by norm_num) hTi)
    (uPr_or_bound (XXT_le x g xT (by norm_num) hTx) (Z_le hδ)))))))))))).trans ?_
  norm_num [B]

omit x g in
theorem sites_target : ∀ h : Fin 7, ∀ t ∈ sites h.val, 1 ≤ t.1 ∧ t.1 ≤ 57 := by decide

omit x g in
theorem foldTarget_range : ∀ h : Fin 7, 1 ≤ foldTarget h.val ∧ foldTarget h.val ≤ 57 := by
  decide

omit x g in
/-- The 498 once-only searches of a phase. -/
theorem frontPow_le {e : ℝ} (h : RowPow e) : uPr Front frontPow ≤ 498 * e := by
  unfold frontPow
  refine (uPr_exists_le _).trans ?_
  have h1 : ∀ hh : Fin 7, uPr Front (fun f => ∃ i, ¬ searchOK _ (f hh i).1)
      ≤ ((sites hh.val).length : ℝ) * e := by
    intro hh
    refine (uPr_exists_le _).trans ?_
    have h2 : ∀ i : Fin (sites hh.val).length,
        uPr Front (fun f => ¬ searchOK _ (f hh i).1) ≤ e := by
      intro i
      have ht := sites_target hh _ (List.getElem_mem i.2)
      exact uPr_comp_le (A := fun a => ¬ searchOK _ a)
        ((bal_fst (α := Search ((sites hh.val)[i.val]).1)
            (β := PoolAns ((sites hh.val)[i.val]).2)).comp
          ((bal_eval (W := fun i : Fin (sites hh.val).length =>
              Search ((sites hh.val)[i.val]).1 × PoolAns ((sites hh.val)[i.val]).2) i).comp
            (bal_eval (W := fun h : Fin 7 => (i : Fin (sites h.val).length) →
              Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2) hh)))
        (fun _ hw => hw) (h _ ht.1 ht.2)
    calc ∑ i, _ ≤ ∑ _i : Fin (sites hh.val).length, e := sum_le_sum fun i _ => h2 i
      _ = _ := by simp
  calc ∑ hh, _ ≤ ∑ hh : Fin 7, ((sites hh.val).length : ℝ) * e := sum_le_sum fun hh _ => h1 hh
    _ = 498 * e := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast sites_total

omit x g in
/-- The `1 + 6·4,096 + 498 = 25,075` searches of a phase (Section 6.4). -/
theorem powAny_le {e : ℝ} (h : RowPow e) : uPr C1Spec.Phase C1Spec.powAny ≤ 25075 * e := by
  have hK : ∑ hh : Fin 7, ((C1Spec.Kx hh.val + 1 : ℕ) : ℝ) = 24577 := by
    have h0 : ∑ hh : Fin 7, (C1Spec.Kx hh.val + 1) = 24577 := by decide
    exact_mod_cast h0
  have h1 := C1Spec.powAny_le (frontPow_le h)
    (fun hh => h _ (foldTarget_range hh).1 (foldTarget_range hh).2)
  refine h1.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, hK]
  ring

omit g in
/-- P_256 aborts with probability at most `B^256 + ε_pow` on the uniform law of
`Pre × (Fin 256 → Phase)`. -/
theorem abort_le_of_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001)
    (hp : RowPow (Real.exp (-128))) :
    uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Spec.run x ω.1 256 ω.2 = none)
      ≤ B ^ 256 + epsPow := by
  have h := C1Spec.abort_le x 256
    (fun g => chain_le x g e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ) (powAny_le hp)
  have he : ((256 : ℕ) : ℝ) * (25075 * Real.exp (-128)) = epsPow := by
    unfold epsPow
    push_cast
    ring
  rw [← he]
  exact h

omit x g in
/-- **Assembly, model M\*.** The twelve row bounds of Section 7 (slices 5 to 12), the δ row and
the per-search proof-of-work bound (slice 14) give `AbortBoundIdeal C1Ideal`. -/
theorem abortBoundIdeal_of_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600) (h1 : Row1 0.000000001500)
    (h2 : Row2 0.008561429385) (h3 : Row3 0.119194) (h4i : Row4in e4 0.089525291961)
    (h4x : Row4ex e4 0.000000000001) (h5e : Row5inE e4 e5 0.001466622266)
    (h5s : Row5inS e4 θ5 0.229019266418) (h5x : Row5ex e5 θ5 0.000441711531)
    (hTi : RowTin e5 θ5 xT 0.000000000001) (hTx : RowTex xT 0.000000000001)
    (hδ : RowDelta 0.000000000001)
    (hp : RowPow (Real.exp (-128))) : AbortBoundIdeal C1Ideal := by
  intro x _
  exact (uniformPr_eq_uPr _).trans_le
    (abort_le_of_rows x e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ hp)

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

/-- **Row bounds imply `AbortBound`** for every model with derived offsets whose ideal part is
`C1Ideal`, given the transfer of Lemma 1.1. -/
theorem C1.abortBound_of_rows (M : DerivedChainModel) (hM : M.toFoldChainModel = C1Ideal)
    (hT : ∀ x : M.Request,
      uPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
          (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none)
        ≤ uPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none)
          + epsSamp + epsColl)
    (e4 e5 θ5 xT : ℝ) (h0 : C1.Row0 0.003279282600) (h1 : C1.Row1 0.000000001500)
    (h2 : C1.Row2 0.008561429385) (h3 : C1.Row3 0.119194) (h4i : C1.Row4in e4 0.089525291961)
    (h4x : C1.Row4ex e4 0.000000000001) (h5e : C1.Row5inE e4 e5 0.001466622266)
    (h5s : C1.Row5inS e4 θ5 0.229019266418) (h5x : C1.Row5ex e5 θ5 0.000441711531)
    (hTi : C1.RowTin e5 θ5 xT 0.000000000001) (hTx : C1.RowTex xT 0.000000000001)
    (hδ : C1.RowDelta 0.000000000001)
    (hp : C1.RowPow (Real.exp (-128))) : AbortBound M :=
  abortBound_of_transfer M
    (hM ▸ C1.abortBoundIdeal_of_rows e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx hδ hp) hT

end AkitaOffset

end

#print axioms AkitaOffset.Spec.inclusion
#print axioms AkitaOffset.Spec.cover
#print axioms AkitaOffset.Spec.all_fail_le
#print axioms AkitaOffset.Spec.abort_le
#print axioms AkitaOffset.C1.overlap_392
#print axioms AkitaOffset.C1.cover_rows
#print axioms AkitaOffset.C1.chain_le
#print axioms AkitaOffset.C1.powAny_le
#print axioms AkitaOffset.C1.abortBoundIdeal_of_rows
#print axioms AkitaOffset.abortBound_of_transfer
#print axioms AkitaOffset.C1.abortBound_of_rows

/-! ## Slice 14: the small terms of `offset/completeness-final.md` Section 6

Everything above this line is `Model.lean`, copied verbatim by `smallterms/build.sh`, because
`lean-check.sh` checks single files. This part proves the two row predicates of the model that
Section 6 is responsible for, and records that the model has no pre-root event.

* `C1.rowPow : C1.RowPow (Real.exp (-128))` is Section 6.4.
* `C1.rowDelta : C1.RowDelta 0.000000000001` is the δ row of Section 7, through
  `C1.frontZF_le : uPr Front frontZF ≤ 94 / q ^ 4 + 498 * (1 / 2) ^ 161` (Sections 6.1 to 6.3).
* `C1.block_zero` and `C1.abort_inclusion` are `M_0 = 0` (Section 6.2, K5). -/

noncomputable section

open Finset
open scoped Classical

namespace AkitaOffset

theorem uPr_le_one {α : Type} [Fintype α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [uPr_def]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_le_univ _

/-- An event inside a finite set has probability at most the size of the set over the size of
the space. -/
theorem uPr_le_card_div {α : Type} [Fintype α] (A : α → Prop) (T : Finset α)
    (h : ∀ a, A a → a ∈ T) : uPr α A ≤ (#T : ℝ) / Fintype.card α := by
  rw [uPr_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => h a (by simpa using ha)

/-- The uniform law on `Fin (n + 1) → α` is the first coordinate, uniform, followed by the
uniform law on `Fin n → α`. -/
theorem uPr_cons {α : Type} [Fintype α] [Nonempty α] (n : ℕ) (A : (Fin (n + 1) → α) → Prop) :
    uPr (Fin (n + 1) → α) A
      = ∑ x : α, 1 / (Fintype.card α : ℝ) * uPr (Fin n → α) (fun t => A (Fin.cons x t)) := by
  have h1 : uPr (α × (Fin n → α)) (fun p => A (Fin.cons p.1 p.2)) = uPr (Fin (n + 1) → α) A :=
    (bal_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α)).uPr A
  have hw : ∀ p, ((unif α).prod fun _ => unif (Fin n → α)).w p
      = 1 / Fintype.card (α × (Fin n → α)) := by
    intro p
    simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
    rw [one_div_mul_one_div]
  rw [← h1, ← Pr_eq_uPr_of_const _ hw, Chain.FinProb.Pr_prod]
  simp only [Chain.FinProb.E, unif_Pr]
  rfl

/-- An average over `Fin M` of a function bounded by `A` on `[q, M)`, by `C` at `0`, plus `B`. -/
theorem avg_le {M q : ℕ} (hM : 0 < M) (hq : q ≤ M) (g : Fin M → ℝ) (A B C : ℝ)
    (h : ∀ x, g x ≤ (if q ≤ x.val then A else 0) + (if x.val = 0 then C else 0) + B) :
    ∑ x : Fin M, 1 / (M : ℝ) * g x ≤ ((M : ℝ) - q) / M * A + C / M + B := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : #(univ.filter fun x : Fin M => q ≤ x.val) = M - q := by
    have h0 : #(univ.filter fun x : Fin M => x.val < q) = q := by
      rw [Fin.card_filter_val_lt]
      exact min_eq_right hq
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun x : Fin M => x.val < q)
    rw [h0, card_univ, Fintype.card_fin] at h2
    have h3 : (univ.filter fun x : Fin M => ¬ x.val < q) = univ.filter fun x : Fin M => q ≤ x.val :=
      filter_congr fun x _ => not_lt
    rw [h3] at h2
    omega
  have h2 : #(univ.filter fun x : Fin M => x.val = 0) = 1 := by
    rw [card_eq_one]
    refine ⟨⟨0, hM⟩, ?_⟩
    ext x
    simp [Fin.ext_iff]
  calc ∑ x : Fin M, 1 / (M : ℝ) * g x
      ≤ ∑ x : Fin M, 1 / (M : ℝ)
          * ((if q ≤ x.val then A else 0) + (if x.val = 0 then C else 0) + B) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)
    _ = 1 / (M : ℝ) * ((#(univ.filter fun x : Fin M => q ≤ x.val) : ℝ) * A
          + (#(univ.filter fun x : Fin M => x.val = 0) : ℝ) * C + M * B) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
          sum_const, sum_const, card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
    _ = ((M : ℝ) - q) / M * A + C / M + B := by
        rw [h1, h2, Nat.cast_sub hq]
        field_simp
        ring

namespace C1

/-! ### Section 6.4: proof-of-work exhaustion -/

/-- At least `2^(64 − g)` of the `2^64` check words have their low `g` bits zero. -/
theorem card_good (g : ℕ) (hg : g ≤ 64) :
    2 ^ (64 - g) ≤ #(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) := by
  have hlt : ∀ k : Fin (2 ^ (64 - g)), k.val * 2 ^ g < 2 ^ 64 := by
    intro k
    calc k.val * 2 ^ g < 2 ^ (64 - g) * 2 ^ g :=
          Nat.mul_lt_mul_of_pos_right k.2 (Nat.two_pow_pos g)
      _ = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel hg]
  have h := card_le_card_of_injOn (s := (univ : Finset (Fin (2 ^ (64 - g)))))
    (t := univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0)
    (fun k => ⟨k.val * 2 ^ g, hlt k⟩)
    (fun k _ => by simp)
    (fun a _ b _ hab => by
      have h1 : a.val * 2 ^ g = b.val * 2 ^ g := congrArg Fin.val hab
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos g) h1))
  simpa using h

/-- **Section 6.4, exact form.** A search at target `g ≤ 64` over `2^(g+7)` counters with
independent uniform 64-bit check words fails with probability at most `(1 − 2^-g)^(2^(g+7))`. -/
theorem search_fail_le (g : ℕ) (hg : g ≤ 64) :
    uPr (Search g) (fun a => ¬ searchOK g a) ≤ (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) := by
  have hset : ∀ a : Search g, ¬ searchOK g a ↔
      a ∈ Fintype.piFinset fun _ : Fin (2 ^ (g + 7)) =>
          univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0 := by
    intro a
    simp [searchOK, Fintype.mem_piFinset]
  have hbad : (#(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) : ℝ)
      ≤ (2 : ℝ) ^ 64 - 2 ^ (64 - g) := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ 64))))
      (fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 := card_good g hg
    have h4 : (#(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) : ℝ)
        + #(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) = 2 ^ 64 := by
      exact_mod_cast h2
    have h5 : ((2 : ℝ) ^ (64 - g)) ≤ #(univ.filter fun w : Fin (2 ^ 64) => w.val % 2 ^ g = 0) := by
      exact_mod_cast h3
    linarith
  have hsplit : (2 : ℝ) ^ 64 = 2 ^ (64 - g) * 2 ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hg]
  have key : (#(univ.filter fun w : Fin (2 ^ 64) => ¬ w.val % 2 ^ g = 0) : ℝ) / 2 ^ 64
      ≤ 1 - 1 / (2 : ℝ) ^ g := by
    rw [div_le_iff₀ (by positivity)]
    refine hbad.trans (le_of_eq ?_)
    have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (64 - g) = 2 ^ 64 / 2 ^ g := by
      rw [hsplit]
      field_simp
    rw [h3]
    ring
  refine (uPr_le_card_div _ _ fun a ha => (hset a).1 ha).trans ?_
  rw [Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [← div_pow, show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num]
  exact pow_le_pow_left₀ (by positivity) key _

/-- `(1 − 2^-g)^(2^(g+7)) ≤ e^-128`, by `1 − x ≤ e^-x`. -/
theorem exhaust_le_exp (g : ℕ) : (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) ≤ Real.exp (-128) := by
  have h2g : (0 : ℝ) < 2 ^ g := by positivity
  have h1 : (1 : ℝ) - 1 / 2 ^ g ≤ Real.exp (-(1 / 2 ^ g)) := by
    have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ g))
    linarith
  have h0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ g := by
    rw [sub_nonneg, div_le_one h2g]
    exact one_le_pow₀ (by norm_num)
  calc (1 - 1 / (2 : ℝ) ^ g) ^ 2 ^ (g + 7) ≤ Real.exp (-(1 / 2 ^ g)) ^ 2 ^ (g + 7) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-128) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        rw [pow_add]
        field_simp
        norm_num

/-- **Section 6.4.** Every search with target `g` in `1..57` fails with probability at most
`e^-128` (the bound holds for every `g ≤ 64`). -/
theorem rowPow : RowPow (Real.exp (-128)) :=
  fun g _ hg => (search_fail_le g (by omega)).trans (exhaust_le_exp g)

/-! ### Section 6.1: a field pool runs out -/

/-- Among `n` independent uniform 32-bit candidates, at least `r` are rejected (`≥ q`) with
probability at most `C(n, r)·(99/2^32)^r`. -/
theorem rej_le : ∀ n r : ℕ,
    uPr (Fin n → Fin (2 ^ 32))
        (fun a => r ≤ (List.ofFn a).countP fun w => decide (q ≤ w.val))
      ≤ (n.choose r : ℝ) * (99 / 2 ^ 32) ^ r
  | n, 0 => by
    simpa using uPr_le_one _
  | 0, r + 1 => by
    have h : ∀ a : Fin 0 → Fin (2 ^ 32),
        (r + 1 ≤ (List.ofFn a).countP fun w => decide (q ≤ w.val)) ↔ False := by
      intro a
      simp
    rw [uPr_congr h, uPr_false]
    positivity
  | n + 1, r + 1 => by
    rw [uPr_cons]
    have hstep := avg_le (M := 2 ^ 32) (q := q) (by norm_num) (by norm_num [q])
      (fun x => uPr (Fin n → Fin (2 ^ 32))
        (fun t => r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
          fun w => decide (q ≤ w.val)))
      ((n.choose r : ℝ) * (99 / 2 ^ 32) ^ r) ((n.choose (r + 1) : ℝ) * (99 / 2 ^ 32) ^ (r + 1)) 0
      (fun x => by
        by_cases hx : q ≤ x.val
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              (r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
                fun w => decide (q ≤ w.val))
              ↔ r ≤ (List.ofFn t).countP fun w => decide (q ≤ w.val) := by
            intro t
            rw [List.ofFn_cons, List.countP_cons]
            simp [hx]
          rw [uPr_congr h]
          have h1 := rej_le n r
          have h2 : (0 : ℝ) ≤ (n.choose (r + 1) : ℝ) * (99 / 2 ^ 32) ^ (r + 1) := by positivity
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              (r + 1 ≤ (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))).countP
                fun w => decide (q ≤ w.val))
              ↔ r + 1 ≤ (List.ofFn t).countP fun w => decide (q ≤ w.val) := by
            intro t
            rw [List.ofFn_cons, List.countP_cons]
            simp [hx]
          rw [uPr_congr h]
          have h1 := rej_le n (r + 1)
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith)
    simp only [Fintype.card_fin]
    refine hstep.trans (le_of_eq ?_)
    rw [Nat.choose_succ_succ]
    push_cast
    norm_num [q]
    ring

/-- The bound of Section 6.1 for a message of `len` elements, with the pool the model squeezes:
more than `poolCands len − 4·len` rejections. -/
def poolBound (len : ℕ) : ℝ :=
  ((poolCands len).choose (poolCands len + 1 - 4 * len) : ℝ)
    * (99 / 2 ^ 32) ^ (poolCands len + 1 - 4 * len)

theorem le_poolCands (len : ℕ) : 4 * len ≤ poolCands len := by
  unfold poolCands
  omega

/-- **Section 6.1.** The pool of a field message runs out with probability at most
`C(B, B + 1 − 4·len)·ρ^(B + 1 − 4·len)`, where `B` is the number of candidates. -/
theorem pool_fail_le (len : ℕ) : uPr (PoolAns len) (fun a => ¬ poolOK len a) ≤ poolBound len := by
  refine (uPr_mono fun a ha => ?_).trans (rej_le (poolCands len) (poolCands len + 1 - 4 * len))
  unfold poolOK at ha
  have h1 := List.length_eq_countP_add_countP (fun w : Fin (2 ^ 32) => decide (w.val < q))
    (l := List.ofFn a)
  have h2 : (List.ofFn a).countP (fun w : Fin (2 ^ 32) => decide (w.val < q))
      = #(univ.filter fun i => (a i).val < q) := by
    rw [List.countP_ofFn]
    congr 1
  have h3 : (List.ofFn a).countP (fun w : Fin (2 ^ 32) => decide ¬ (decide (w.val < q) = true))
      = (List.ofFn a).countP fun w : Fin (2 ^ 32) => decide (q ≤ w.val) := by
    congr 1
    ext w
    simp
  rw [List.length_ofFn, h2, h3] at h1
  omega

/-! ### Section 6.3: a challenge element is zero -/

/-- The accepted candidates number `k, ..., k + m − 1` of a list exist and are zero. -/
def zeroRun : List (Fin (2 ^ 32)) → ℕ → ℕ → Prop
  | _, _, 0 => True
  | [], _, _ + 1 => False
  | x :: l, 0, m + 1 => if q ≤ x.val then zeroRun l 0 (m + 1) else x.val = 0 ∧ zeroRun l 0 m
  | x :: l, k + 1, m + 1 => if q ≤ x.val then zeroRun l (k + 1) (m + 1) else zeroRun l k (m + 1)

theorem zeroRun_zero (l : List (Fin (2 ^ 32))) (k : ℕ) : zeroRun l k 0 := by
  cases l <;> cases k <;> simp [zeroRun]

theorem zeroRun_of_getD : ∀ (l : List (Fin (2 ^ 32))) (k m : ℕ),
    k + m ≤ (l.filter fun w => decide (w.val < q)).length →
    (∀ c < m, ((l.filter fun w => decide (w.val < q)).getD (k + c) 0).val = 0) → zeroRun l k m
  | l, k, 0, _, _ => zeroRun_zero l k
  | [], k, m + 1, hl, _ => by simp at hl
  | x :: l, k, m + 1, hl, hz => by
    by_cases hx : q ≤ x.val
    · have hf : ((x :: l).filter fun w => decide (w.val < q))
          = l.filter fun w => decide (w.val < q) := by
        rw [List.filter_cons_of_neg]
        simpa using hx
      rw [hf] at hl hz
      have ih := zeroRun_of_getD l k (m + 1) hl hz
      cases k <;> simpa [zeroRun, hx] using ih
    · have hf : ((x :: l).filter fun w => decide (w.val < q))
          = x :: l.filter fun w => decide (w.val < q) := by
        rw [List.filter_cons_of_pos]
        simpa using hx
      rw [hf] at hl hz
      simp only [List.length_cons] at hl
      cases k with
      | zero =>
        have h0 := hz 0 (Nat.succ_pos m)
        simp only [Nat.add_zero, List.getD_cons_zero] at h0
        have ih := zeroRun_of_getD l 0 m (by omega) (fun c hc => by
          have := hz (c + 1) (by omega)
          simpa [Nat.zero_add] using this)
        simp only [zeroRun, hx, ↓reduceIte]
        exact ⟨h0, ih⟩
      | succ k =>
        have ih := zeroRun_of_getD l k (m + 1) (by omega) (fun c hc => by
          have := hz c hc
          rw [show k + 1 + c = (k + c) + 1 by omega, List.getD_cons_succ] at this
          exact this)
        simpa [zeroRun, hx] using ih

/-- Under independent uniform candidates, `m` prescribed accepted positions are all zero with
probability at most `q^-m`: given the acceptance pattern, accepted values are uniform below `q`
(the codec comment cited in Section 6.1). -/
theorem zeroRun_le : ∀ n k m : ℕ,
    uPr (Fin n → Fin (2 ^ 32)) (fun a => zeroRun (List.ofFn a) k m) ≤ (1 / (q : ℝ)) ^ m
  | n, k, 0 => by
    simpa using uPr_le_one _
  | 0, k, m + 1 => by
    have h : ∀ a : Fin 0 → Fin (2 ^ 32), zeroRun (List.ofFn a) k (m + 1) ↔ False := by
      intro a
      simp [zeroRun]
    rw [uPr_congr h, uPr_false]
    positivity
  | n + 1, 0, m + 1 => by
    rw [uPr_cons]
    have hstep := avg_le (M := 2 ^ 32) (q := q) (by norm_num) (by norm_num [q])
      (fun x => uPr (Fin n → Fin (2 ^ 32))
        (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)))
      ((1 / (q : ℝ)) ^ (m + 1)) 0 ((1 / (q : ℝ)) ^ m)
      (fun x => by
        have hA : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ (m + 1) := by positivity
        have hC : (0 : ℝ) ≤ (1 / (q : ℝ)) ^ m := by positivity
        by_cases hx : q ≤ x.val
        · have h : ∀ t : Fin n → Fin (2 ^ 32),
              zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)
                ↔ zeroRun (List.ofFn t) 0 (m + 1) := by
            intro t
            rw [List.ofFn_cons]
            simp [zeroRun, hx]
          rw [uPr_congr h]
          have h1 := zeroRun_le n 0 (m + 1)
          simp only [hx, ↓reduceIte]
          split_ifs <;> linarith
        · by_cases hx0 : x.val = 0
          · have h1 := zeroRun_le n 0 m
            have h2 : uPr (Fin n → Fin (2 ^ 32))
                (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1))
                ≤ uPr (Fin n → Fin (2 ^ 32)) (fun t => zeroRun (List.ofFn t) 0 m) :=
              uPr_mono fun t ht => by
                rw [List.ofFn_cons] at ht
                simp only [zeroRun, hx, ↓reduceIte] at ht
                exact ht.2
            split_ifs
            linarith
          · have h : ∀ t : Fin n → Fin (2 ^ 32),
                zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) 0 (m + 1)
                  ↔ False := by
              intro t
              rw [List.ofFn_cons]
              simp [zeroRun, hx, hx0]
            rw [uPr_congr h, uPr_false]
            split_ifs
            linarith)
    simp only [Fintype.card_fin]
    refine hstep.trans (le_of_eq ?_)
    have hq : (q : ℝ) ≠ 0 := by norm_num [q]
    rw [pow_succ (1 / (q : ℝ)) m]
    generalize (1 / (q : ℝ)) ^ m = t
    push_cast
    field_simp
    ring
  | n + 1, k + 1, m + 1 => by
    rw [uPr_cons]
    have hterm : ∀ x : Fin (2 ^ 32), uPr (Fin n → Fin (2 ^ 32))
        (fun t => zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1))
        ≤ (1 / (q : ℝ)) ^ (m + 1) := by
      intro x
      by_cases hx : q ≤ x.val
      · have h : ∀ t : Fin n → Fin (2 ^ 32),
            zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1)
              ↔ zeroRun (List.ofFn t) (k + 1) (m + 1) := by
          intro t
          rw [List.ofFn_cons]
          simp [zeroRun, hx]
        rw [uPr_congr h]
        exact zeroRun_le n (k + 1) (m + 1)
      · have h : ∀ t : Fin n → Fin (2 ^ 32),
            zeroRun (List.ofFn (Fin.cons x t : Fin (n + 1) → Fin (2 ^ 32))) (k + 1) (m + 1)
              ↔ zeroRun (List.ofFn t) k (m + 1) := by
          intro t
          rw [List.ofFn_cons]
          simp [zeroRun, hx]
        rw [uPr_congr h]
        exact zeroRun_le n k (m + 1)
    calc ∑ x : Fin (2 ^ 32), 1 / (Fintype.card (Fin (2 ^ 32)) : ℝ) * _
        ≤ ∑ _x : Fin (2 ^ 32), 1 / (Fintype.card (Fin (2 ^ 32)) : ℝ) * (1 / (q : ℝ)) ^ (m + 1) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hterm x) (by positivity)
      _ = (1 / (q : ℝ)) ^ (m + 1) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          field_simp

/-- If the pool does not run out and element `j < len` of the message is the zero of `F_{q^4}`,
then accepted candidates `4j, ..., 4j + 3` are zero. -/
theorem zeroRun_of_elt (len : ℕ) (a : PoolAns len) (hok : poolOK len a) (j : ℕ) (hj : j < len)
    (hz : ∀ c, poolElt len a j c = 0) : zeroRun (List.ofFn a) (4 * j) 4 := by
  have hlen : 4 * len ≤ ((List.ofFn a).filter fun w => decide (w.val < q)).length := by
    unfold poolOK at hok
    rw [← List.countP_eq_length_filter, List.countP_ofFn]
    refine hok.trans (le_of_eq ?_)
    congr 1
  refine zeroRun_of_getD _ _ _ (by omega) fun c hc => ?_
  have hz' := hz ⟨c, hc⟩
  unfold poolElt at hz'
  have hi : 4 * j + c < ((List.ofFn a).filter fun w => decide (w.val < q)).length := by omega
  have hmem := List.getElem_mem hi
  rw [List.mem_filter] at hmem
  have hlt : (((List.ofFn a).filter fun w => decide (w.val < q))[4 * j + c]).val < q := by
    simpa using hmem.2
  rw [List.getD_eq_getElem _ _ hi] at hz' ⊢
  rw [ZMod.natCast_eq_zero_iff] at hz'
  exact Nat.eq_zero_of_dvd_of_lt hz' hlt

/-- **Sections 6.1 and 6.3 at one site.** The pool runs out, or (at a site that carries
tensor-factor challenges) one of its `len` elements is zero: probability at most
`poolBound len + len/q^4`. -/
theorem site_le (len : ℕ) (E : Prop) [Decidable E] :
    uPr (PoolAns len)
        (fun a => ¬ poolOK len a ∨ (E ∧ ∃ j < len, ∀ c, poolElt len a j c = 0))
      ≤ poolBound len + ((if E then len else 0 : ℕ) : ℝ) * (1 / (q : ℝ)) ^ 4 := by
  have hcov : ∀ a : PoolAns len,
      (¬ poolOK len a ∨ (E ∧ ∃ j < len, ∀ c, poolElt len a j c = 0)) →
      ¬ poolOK len a ∨ (E ∧ ∃ j : Fin len, zeroRun (List.ofFn a) (4 * j.val) 4) := by
    intro a ha
    by_cases hok : poolOK len a
    · rcases ha with ha | ⟨hE, j, hj, hz⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hE, ⟨j, hj⟩, zeroRun_of_elt len a hok j hj hz⟩
    · exact Or.inl hok
  refine (uPr_le_add_of_imp hcov).trans (add_le_add (pool_fail_le len) ?_)
  by_cases hE : E
  · simp only [hE, true_and, ↓reduceIte]
    refine (uPr_exists_le _).trans ?_
    calc ∑ j : Fin len, uPr (PoolAns len) (fun a => zeroRun (List.ofFn a) (4 * j.val) 4)
        ≤ ∑ _j : Fin len, (1 / (q : ℝ)) ^ 4 := sum_le_sum fun j _ => zeroRun_le _ _ _
      _ = (len : ℝ) * (1 / (q : ℝ)) ^ 4 := by simp
  · simp only [hE, false_and, ↓reduceIte, Nat.cast_zero, zero_mul]
    exact (uPr_false).le

/-! ### The δ row -/

/-- The number of tensor-factor challenge elements at site `i` of block `h`. -/
def eorLen (h : Fin 7) (i : Fin (sites h.val).length) : ℕ :=
  if (sites h.val).length - eorSites h.val ≤ i.val then ((sites h.val)[i.val]).2 else 0

/-- The tensor-factor challenge elements of a root phase: 22 + 20 + 18 + 17 + 17 = 94. -/
theorem eorLen_total : ∑ h : Fin 7, ∑ i : Fin (sites h.val).length, eorLen h i = 94 := by
  decide +kernel

/-- Every field message of a root phase has one of nine lengths (K1). -/
theorem sites_len : ∀ h : Fin 7, ∀ t ∈ sites h.val,
    t.2 ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ) := by decide

/-- **Section 6.1 at C1**: each of those lengths has failure probability at most `2^-161`. -/
theorem poolBound_le (len : ℕ) (h : len ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ)) :
    poolBound len ≤ (1 / 2) ^ 161 := by
  have hc : ∀ l ∈ ([1, 2, 4, 5, 17, 18, 20, 22, 26] : List ℕ),
      (poolCands l).choose (poolCands l + 1 - 4 * l) * 99 ^ (poolCands l + 1 - 4 * l) * 2 ^ 161
        ≤ (2 ^ 32) ^ (poolCands l + 1 - 4 * l) := by
    decide +kernel
  have h1 := hc len h
  unfold poolBound
  rw [div_pow, div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast h1

/-- **The δ row, exact form (Sections 6.1 to 6.3).** In one root phase a field pool runs out or
one of the 94 tensor-factor challenge elements is zero with probability at most
`94/q^4 + M_1·2^-161`, with `M_1 = 498`. -/
theorem frontZF_le : uPr Front frontZF ≤ 94 / (q : ℝ) ^ 4 + 498 * (1 / 2) ^ 161 := by
  unfold frontZF
  refine (uPr_exists_le _).trans ?_
  have h1 : ∀ hh : Fin 7,
      uPr Front (fun f => ∃ i, ¬ poolOK _ (f hh i).2 ∨ tensorZero hh i (f hh i).2)
      ≤ ∑ i : Fin (sites hh.val).length,
          ((1 / 2 : ℝ) ^ 161 + (eorLen hh i : ℝ) * (1 / (q : ℝ)) ^ 4) := by
    intro hh
    refine (uPr_exists_le _).trans (sum_le_sum fun i _ => ?_)
    have hs := site_le ((sites hh.val)[i.val]).2 ((sites hh.val).length - eorSites hh.val ≤ i.val)
    have hb := poolBound_le _ (sites_len hh _ (List.getElem_mem i.2))
    refine (uPr_comp_le (A := fun a => ¬ poolOK _ a ∨
          ((sites hh.val).length - eorSites hh.val ≤ i.val ∧
            ∃ j < ((sites hh.val)[i.val]).2, ∀ c, poolElt _ a j c = 0))
        ((bal_snd (α := Search ((sites hh.val)[i.val]).1)
            (β := PoolAns ((sites hh.val)[i.val]).2)).comp
          ((bal_eval (W := fun i : Fin (sites hh.val).length =>
              Search ((sites hh.val)[i.val]).1 × PoolAns ((sites hh.val)[i.val]).2) i).comp
            (bal_eval (W := fun h : Fin 7 => (i : Fin (sites h.val).length) →
              Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2) hh)))
        (fun _ hw => hw) hs).trans ?_
    unfold eorLen
    linarith
  calc ∑ hh : Fin 7, uPr Front (fun f => ∃ i, ¬ poolOK _ (f hh i).2 ∨ tensorZero hh i (f hh i).2)
      ≤ ∑ hh : Fin 7, ∑ i : Fin (sites hh.val).length,
          ((1 / 2 : ℝ) ^ 161 + (eorLen hh i : ℝ) * (1 / (q : ℝ)) ^ 4) :=
        sum_le_sum fun hh _ => h1 hh
    _ = 94 / (q : ℝ) ^ 4 + 498 * (1 / 2) ^ 161 := by
        have ht : ((∑ hh : Fin 7, ∑ i : Fin (sites hh.val).length, eorLen hh i : ℕ) : ℝ) = 94 := by
          exact_mod_cast eorLen_total
        have hl : ((∑ hh : Fin 7, (sites hh.val).length : ℕ) : ℝ) = 498 := by
          exact_mod_cast sites_total
        push_cast at ht hl
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← sum_mul]
        rw [ht, hl]
        ring

/-- **The δ row of Section 7.** -/
theorem rowDelta : RowDelta 0.000000000001 := by
  refine frontZF_le.trans ?_
  norm_num [q]

/-! ### Section 6.2: no pre-root event (`M_0 = 0`) -/

/-- K5 in the model: no once-only site, so no field message and no search, before the attempts
of fold 0. -/
theorem sites_zero : sites 0 = [] := by decide

/-- The number of field messages before the root loop. -/
theorem M0_eq_zero : (sites 0).length = 0 := by decide

/-- The block before fold 0 reads no answer and cannot fail. -/
theorem block_zero (f : Front) : block 0 f = .ok () := by
  have h : List.finRange (sites 0).length = [] := by decide
  unfold block
  simp only [Nat.ofNat_pos, ↓reduceDIte, h, siteScan]

/-- **Lemma 4.1 at C1 with an empty `Pre` event.** For every request and every value of the
answers outside the root phases, an abort of P_256 is a failing proof-of-work search or the
failure of all 256 candidate chains. No third event is needed: `Pr[Pre] = M_0·2^-161 = 0`. -/
theorem abort_inclusion (x : Request) (g : Pre) (ω : Fin 256 → C1Spec.Phase)
    (h : C1Ideal.run x g ω = none) :
    C1Spec.Pow x g 256 ω ∨ ∀ n, C1Spec.chain x g (ω n) = .fail :=
  C1Spec.inclusion x g 256 ω h

/-- **Assembly with the small terms discharged.** The eleven numeric rows of Section 7 give
`AbortBoundIdeal C1Ideal`; the δ row and the proof-of-work row are proved above. -/
theorem abortBoundIdeal_of_eleven_rows (e4 e5 θ5 xT : ℝ) (h0 : Row0 0.003279282600)
    (h1 : Row1 0.000000001500) (h2 : Row2 0.008561429385) (h3 : Row3 0.119194)
    (h4i : Row4in e4 0.089525291961) (h4x : Row4ex e4 0.000000000001)
    (h5e : Row5inE e4 e5 0.001466622266) (h5s : Row5inS e4 θ5 0.229019266418)
    (h5x : Row5ex e5 θ5 0.000441711531) (hTi : RowTin e5 θ5 xT 0.000000000001)
    (hTx : RowTex xT 0.000000000001) : AbortBoundIdeal C1Ideal :=
  abortBoundIdeal_of_rows e4 e5 θ5 xT h0 h1 h2 h3 h4i h4x h5e h5s h5x hTi hTx rowDelta rowPow

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.search_fail_le
#print axioms AkitaOffset.C1.rowPow
#print axioms AkitaOffset.C1.pool_fail_le
#print axioms AkitaOffset.C1.zeroRun_le
#print axioms AkitaOffset.C1.site_le
#print axioms AkitaOffset.C1.frontZF_le
#print axioms AkitaOffset.C1.rowDelta
#print axioms AkitaOffset.C1.block_zero
#print axioms AkitaOffset.C1.abort_inclusion
#print axioms AkitaOffset.C1.abortBoundIdeal_of_eleven_rows
