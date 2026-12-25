import Mathlib

/-! The terminal rows of `offset/completeness-final.md` Section 7 for the model of `Model.lean`:
`C1.RowTin` (completeness.md Lemma 7.9, completeness-v2.md Section 7.6), `C1.RowTex`
(completeness.md Lemmas 7.8 and 7.10, completeness-v2.md Section 7.7) and `C1.Row5inE`
(completeness-v2.md Section 7.4, energy).

`lean-check.sh` checks single files, so four blocks are restated with identical text:
`offset/lean-plan/Model.lean` lines 13 to 2088 (the model and the `Row…` predicates),
`offset/swarm/s15-lean-probability/Chain.lean` lines 318 to 526 (Lemma 5.3′),
`offset/lean/OffsetDigits.lean` lines 28 to 187 (D1 to D3) and `offset/lean-plan/Bernstein.lean`
lines 17 to 227 and 318 to 713. `terminal/build.sh` copies them; the proofs of this slice follow
the copied blocks. -/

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

end C1

end AkitaOffset

namespace Chain

open FinProb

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

end Chain

namespace OffsetDigit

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

section BernsteinCopy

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

namespace Chain


/-! ### The bridge between `FinProb` and measures -/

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

end BernsteinCopy

/-! ## Terminal rows: tools -/

namespace Chain

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- `E (X - c)² = Var X + (E X - c)²`. -/
theorem E_sq_sub (X : Ω → ℝ) (c : ℝ) :
    P.E (fun ω => (X ω - c) ^ 2) = P.Var X + (P.E X - c) ^ 2 := by
  unfold Var
  set μ := P.E X with hμ
  have hμ' : ∑ ω, P.w ω * X ω = μ := rfl
  have hs := P.sum_one
  have key : ∀ ω, P.w ω * (X ω - c) ^ 2
      = P.w ω * (X ω - μ) ^ 2 + 2 * (μ - c) * (P.w ω * X ω) - (2 * (μ - c) * μ - (μ - c) ^ 2) * P.w ω :=
    fun ω => by ring
  simp only [E, key, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ', hs]
  ring

theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : P.Var X ≤ P.E (fun ω => (X ω - c) ^ 2) := by
  rw [E_sq_sub]
  nlinarith [sq_nonneg (P.E X - c)]

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  have h := P.E_sq_sub X 0
  simp only [sub_zero] at h
  linarith

theorem Var_const_mul (a : ℝ) (X : Ω → ℝ) : P.Var (fun ω => a * X ω) = a ^ 2 * P.Var X := by
  have h : (fun ω => (a * X ω - a * P.E X) ^ 2) = fun ω => a ^ 2 * (X ω - P.E X) ^ 2 :=
    funext fun ω => by ring
  unfold Var
  rw [E_const_mul, h, E_const_mul]

/-- Minkowski's inequality for two standard deviations, in squared form. -/
theorem Var_add_le (X Y : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hX : P.Var X ≤ a ^ 2)
    (hY : P.Var Y ≤ b ^ 2) : P.Var (fun ω => X ω + Y ω) ≤ (a + b) ^ 2 := by
  unfold Var at *
  rw [E_add]
  have hpt : ∀ ω, (X ω + Y ω - (P.E X + P.E Y)) ^ 2
      ≤ (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2 := by
    intro ω
    have e : (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2
        - (X ω + Y ω - (P.E X + P.E Y)) ^ 2
        = (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by
      field_simp
      ring
    have h0 : 0 ≤ (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by positivity
    linarith
  have h1 : 0 ≤ 1 + b / a := by positivity
  have h2 : 0 ≤ 1 + a / b := by positivity
  calc P.E (fun ω => (X ω + Y ω - (P.E X + P.E Y)) ^ 2)
      ≤ P.E (fun ω => (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2) :=
        P.E_mono hpt
    _ = (1 + b / a) * P.E (fun ω => (X ω - P.E X) ^ 2)
          + (1 + a / b) * P.E (fun ω => (Y ω - P.E Y) ^ 2) := by
        rw [E_add, E_const_mul, E_const_mul]
    _ ≤ (1 + b / a) * a ^ 2 + (1 + a / b) * b ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hX h1) (mul_le_mul_of_nonneg_left hY h2)
    _ = (a + b) ^ 2 := by
        field_simp
        ring

theorem uniform_E {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    (uniform Ω).E X = (∑ ω, X ω) / Fintype.card Ω := by
  simp only [E, uniform, ← mul_sum]
  ring

end FinProb

end Chain

namespace AkitaOffset

namespace C1

open OffsetDigit

/-! ### The packing map: `PᵀP = diag(w)` and the entry bound -/

/-- The packing coefficient of logical digit `a` in committed coordinate `p`. -/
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

/-- `PᵀP = diag(w)`: the columns of the packing map are orthogonal with squared norms `wLog`. -/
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

/-- Every committed coordinate reads at most two logical digits, each with coefficient `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ a : Fin 128, |pc a p| ≤ 2 := by
  decide +kernel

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

theorem pack_abs_le {l : Fin 128 → ℤ} {B : ℤ} (h : ∀ a, |l a| ≤ B) (p : Fin 128) :
    |pack l p| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [pack_eq]
  calc |∑ a : Fin 128, pc a p * l a| ≤ ∑ a : Fin 128, |pc a p * l a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 128, |pc a p| * B := sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)
    _ = (∑ a : Fin 128, |pc a p|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (pc_abs p) hB

theorem energy_eq (n : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy n c = ((∑ m ∈ range n, ∑ a : Fin 128, wLog a.val * c m a ^ 2 : ℤ) : ℝ) := by
  unfold energy
  simp only [pack_sq_sum]

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_sq_sum : ∑ a : Fin 128, wLog a.val ^ 2 = 416 := by decide +kernel

theorem wLog_pos (j : ℕ) : 1 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem wLog_le (j : ℕ) : wLog j ≤ 2 := by
  unfold wLog
  split_ifs <;> norm_num

/-! ### Sums over the 64 response offsets -/

theorem half_64 : half 64 = 32 := by norm_num [half]

theorem even_64 : Even 64 := by decide

theorem sum_fin_offsets {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ o : Fin 64, g ((o.val : ℤ) - 32) = ∑ u ∈ offsets 64, g u := by
  have hn : ((32 : ℤ) - -32).toNat = 64 := by norm_num
  rw [offsets, half_64, Int.Ico_eq_finset_map, sum_map, hn, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun o _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  exact congrArg g (by ring)

theorem off_mem (o : Fin 64) : ((o.val : ℤ) - 32) ∈ offsets 64 := by
  have h := o.isLt
  rw [offsets, half_64, mem_Ico]
  omega

end C1

end AkitaOffset

/-! ## The independent units of the energy of a base-64 stage input

completeness.md Lemma 7.9: the energy of `S_T` (and of `S_5`) is a sum of independent units, one
per coordinate of the tested value and one per field cell. -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Response units (D1, D2, D3 at base 64) -/

/-- The low digit of `x + u`, with `u = o - 32` the response offset. -/
def lowR (x : ℤ) (o : Fin 64) : ℝ := ((lowDigit 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The top digit of `x + u`. -/
def topR (x : ℤ) (o : Fin 64) : ℝ := ((top 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The unit of one response coordinate with logical weight `w`: `w (l² + t²)`. -/
def respUnit (w : ℝ) (x : ℤ) (o : Fin 64) : ℝ := w * (lowR x o ^ 2 + topR x o ^ 2)

theorem sum_lowR_sq (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 2 = 21856 := by
  have h := twelve_mul_sum_lowDigit_sq even_64 (by norm_num) x
  have e := sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 2)
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 = 21856 := by
    rw [e]
    push_cast at h
    linarith
  unfold lowR
  exact_mod_cast h'

theorem sum_lowR_four (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 4 = 13443616 := by
  have h0 : ∑ o : Fin 64, ((o.val : ℤ) - 32) ^ 4 = 13443616 := by decide +kernel
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 4 = 13443616 :=
    (sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 4)).trans
      ((sum_lowDigit even_64 (by norm_num) x (fun d => d ^ 4)).trans
        ((sum_fin_offsets (fun d => d ^ 4)).symm.trans h0))
  unfold lowR
  exact_mod_cast h'

theorem lowR_sq_le (x : ℤ) (o : Fin 64) : lowR x o ^ 2 ≤ 1024 := by
  have h := lowDigit_mem even_64 (by norm_num) (x + ((o.val : ℤ) - 32))
  rw [offsets, half_64, mem_Ico] at h
  have h' : lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 ≤ 1024 := by nlinarith [h.1, h.2]
  unfold lowR
  exact_mod_cast h'

theorem top_cases (x : ℤ) (o : Fin 64) :
    top 64 (x + ((o.val : ℤ) - 32)) = x / 64 ∨ top 64 (x + ((o.val : ℤ) - 32)) = x / 64 + 1 := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  exact top_add_offset_cases even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num)) (off_mem o)

theorem sum_top_sq_fin (x : ℤ) :
    ∑ o : Fin 64, top 64 (x + ((o.val : ℤ) - 32)) ^ 2
      = 64 * (x / 64) ^ 2 + x % 64 * (2 * (x / 64) + 1) := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  have h := sum_top_sq even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num))
  rw [sum_fin_offsets (fun u => top 64 (x + u) ^ 2), h]
  push_cast
  ring

/-- The quotient and remainder of `x` by 64 as reals. -/
theorem divmod_real (x : ℤ) :
    (x : ℝ) = 64 * ((x / 64 : ℤ) : ℝ) + ((x % 64 : ℤ) : ℝ) ∧ 0 ≤ ((x % 64 : ℤ) : ℝ)
      ∧ ((x % 64 : ℤ) : ℝ) ≤ 64 := by
  have h := Int.mul_ediv_add_emod x 64
  have h0 : 0 ≤ x % 64 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨?_, by exact_mod_cast h0, by exact_mod_cast h1.le⟩
  have : (x : ℝ) = ((64 * (x / 64) + x % 64 : ℤ) : ℝ) := by rw [h]
  rw [this]
  push_cast
  ring

theorem topR_cases (x : ℤ) (o : Fin 64) :
    topR x o = ((x / 64 : ℤ) : ℝ) ∨ topR x o = ((x / 64 : ℤ) : ℝ) + 1 := by
  unfold topR
  rcases top_cases x o with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; push_cast; ring)

theorem sum_topR_sq (x : ℤ) :
    ∑ o : Fin 64, topR x o ^ 2
      = 64 * ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) := by
  have h := sum_top_sq_fin x
  unfold topR
  exact_mod_cast h

/-- `|2⌊x/64⌋ + 1| ≤ 2|x|/64 + 1`. -/
theorem abs_two_floor (x : ℤ) :
    |2 * ((x / 64 : ℤ) : ℝ) + 1| ≤ 2 * |(x : ℝ)| / 64 + 1 := by
  obtain ⟨hx, h0, h1⟩ := divmod_real x
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x : ℝ), neg_abs_le (x : ℝ)]

theorem uE64 (X : Fin 64 → ℝ) : (FinProb.uniform (Fin 64)).E X = (∑ o, X o) / 64 := by
  rw [FinProb.uniform_E, Fintype.card_fin]
  norm_num

theorem E_lowR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => lowR x o ^ 2) = 683 / 2 := by
  rw [uE64, sum_lowR_sq]
  norm_num

theorem E_topR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => topR x o ^ 2)
    = ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64 := by
  rw [uE64, sum_topR_sq]
  ring

theorem E_respUnit (w : ℝ) (x : ℤ) : (FinProb.uniform (Fin 64)).E (respUnit w x)
    = w * (683 / 2 + (((x / 64 : ℤ) : ℝ) ^ 2
        + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64)) := by
  unfold respUnit
  rw [FinProb.E_const_mul, FinProb.E_add, E_lowR_sq, E_topR_sq]

/-- Lemma 7.9 (1), one response unit: D1 and D2. -/
theorem respUnit_mean {w : ℝ} (hw : 0 ≤ w) (x : ℤ) :
    (FinProb.uniform (Fin 64)).E (respUnit w x) ≤ w * (1367 / 4 + (x : ℝ) ^ 2 / 4096) := by
  rw [E_respUnit]
  obtain ⟨hx, -, -⟩ := divmod_real x
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [hx]
  nlinarith [sq_nonneg (((x % 64 : ℤ) : ℝ) / 64 - 1 / 2)]

/-- Lemma 7.9 (3), one response unit: `l² ≤ 1024` and D3. -/
theorem respUnit_centered {w : ℝ} (hw : 0 ≤ w) (x : ℤ) (o : Fin 64) :
    respUnit w x o - (FinProb.uniform (Fin 64)).E (respUnit w x)
      ≤ w * (1367 / 2 + 2 * |(x : ℝ)| / 64) := by
  rw [E_respUnit]
  unfold respUnit
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hw
  obtain ⟨-, h0, h1⟩ := divmod_real x
  have hl := lowR_sq_le x o
  have ha := abs_two_floor x
  set M := ((x / 64 : ℤ) : ℝ)
  set R := ((x % 64 : ℤ) : ℝ)
  have habs0 := abs_nonneg (2 * M + 1)
  have habs1 := le_abs_self (2 * M + 1)
  have habs2 := neg_abs_le (2 * M + 1)
  have hθ0 : 0 ≤ R / 64 := by positivity
  have hθ1 : R / 64 ≤ 1 := by linarith
  have ht : topR x o ^ 2 - (M ^ 2 + R * (2 * M + 1) / 64) ≤ |2 * M + 1| := by
    rcases topR_cases x o with h | h
    · rw [h]
      nlinarith
    · rw [h]
      nlinarith
  linarith

/-- Lemma 7.9 (2), one response unit: `sd(l² + t²) ≤ sd(l²) + |x|/64 + 1/2`. -/
theorem respUnit_var (w : ℝ) (x : ℤ) {rv : ℝ} (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) :
    (FinProb.uniform (Fin 64)).Var (respUnit w x)
      ≤ w ^ 2 * (rv + (|(x : ℝ)| / 64 + 1 / 2)) ^ 2 := by
  unfold respUnit
  rw [FinProb.Var_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
  have hb : 0 < |(x : ℝ)| / 64 + 1 / 2 := by positivity
  refine FinProb.Var_add_le _ _ _ hrv0 hb ?_ ?_
  · rw [FinProb.Var_eq, E_lowR_sq]
    have h4 : (fun o => (lowR x o ^ 2) ^ 2) = fun o => lowR x o ^ 4 := funext fun o => by ring
    rw [h4, uE64, sum_lowR_four]
    linarith
  · set M := ((x / 64 : ℤ) : ℝ) with hM
    refine (FinProb.Var_le_E_sq_sub _ _ (M ^ 2 + M + 1 / 2)).trans ?_
    have ha := abs_two_floor x
    rw [← hM] at ha
    have hsq : (M + 1 / 2) ^ 2 ≤ (|(x : ℝ)| / 64 + 1 / 2) ^ 2 := by
      rw [← sq_abs (M + 1 / 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have e : |M + 1 / 2| = |2 * M + 1| / 2 := by
        rw [show 2 * M + 1 = 2 * (M + 1 / 2) by ring, abs_mul]
        norm_num
      rw [e]
      linarith
    refine (FinProb.E_le_of_le _ fun o => ?_).trans hsq
    rcases topR_cases x o with h | h
    · rw [h]
      apply le_of_eq
      ring
    · rw [h]
      apply le_of_eq
      ring

/-! ### Field units -/

/-- The energy of the six base-64 digits of one field coefficient, without its weight. -/
def f64 (v : Zq) : ℤ := ∑ d ∈ range 6, digit 64 6 (fieldRep 64 6 v) d ^ 2

/-- **Hypothesis (slice 11, field digits).** The exact first two moments and a bound on the
digit energy of a uniform element of `Z_q` at base 64 and depth 6
(`budget.field_stats(64, 6)`: `E f = 7340099066751/q = 1709.0000296`,
`Var f = 467173.4707`, and the sum of the per-digit maxima `5·1024 + 4`). -/
structure FieldLaw64 : Prop where
  sum : ∑ v : Zq, f64 v = 7340099066751
  sumSq : ∑ v : Zq, f64 v ^ 2 = 14550724254099567
  max : ∀ v : Zq, f64 v ≤ 5124

/-- The unit of one field coefficient with logical weight `w`. -/
def fieldUnit (w : ℝ) (v : Zq) : ℝ := w * (f64 v : ℝ)

theorem uEq (X : Zq → ℝ) : (FinProb.uniform Zq).E X = (∑ v, X v) / 4294967197 := by
  rw [FinProb.uniform_E, ZMod.card]
  norm_num [q]

theorem E_f64 (h : FieldLaw64) :
    (FinProb.uniform Zq).E (fun v => (f64 v : ℝ)) = 7340099066751 / 4294967197 := by
  rw [uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) = 7340099066751 := by exact_mod_cast h.sum
  rw [e]

theorem E_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).E (fieldUnit w) = w * (7340099066751 / 4294967197) := by
  unfold fieldUnit
  rw [FinProb.E_const_mul, E_f64 h]

theorem fieldUnit_centered (h : FieldLaw64) {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2) (v : Zq) :
    fieldUnit w v - (FinProb.uniform Zq).E (fieldUnit w) ≤ 6830 := by
  rw [E_fieldUnit h]
  unfold fieldUnit
  have hm : (f64 v : ℝ) ≤ 5124 := by exact_mod_cast h.max v
  have h1 : w * (f64 v : ℝ) ≤ w * 5124 := mul_le_mul_of_nonneg_left hm hw
  nlinarith

theorem Var_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).Var (fieldUnit w)
      = w ^ 2 * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
  unfold fieldUnit
  rw [FinProb.Var_const_mul, FinProb.Var_eq, E_f64 h, uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) ^ 2 = 14550724254099567 := by exact_mod_cast h.sumSq
  rw [e]

/-! ### The energy of a base-64 stage input as a sum of units -/

section Energy

variable {nR nF : ℕ}

theorem cells_resp (S : Wit nR nF (0 + 0)) (m : Fin nR) (e : Fin 2) (a : Fin 128) :
    cells lay5 noBin S (e.val + 2 * m.val) a = digit 64 2 (S.y m a) e.val := by
  have hm := m.isLt
  have he := e.isLt
  have h : e.val + 2 * m.val < nR * lay5.dr := by
    show e.val + 2 * m.val < nR * 2
    omega
  have h1 : (e.val + 2 * m.val) / 2 = m.val := by omega
  have h2 : (e.val + 2 * m.val) % 2 = e.val := by omega
  unfold cells
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_fld (S : Wit nR nF (0 + 0)) (f : Fin nF) (d : Fin 6) (a : Fin 128) :
    cells lay5 noBin S (nR * 2 + (d.val + 6 * f.val)) a
      = digit 64 6 (fieldRep 64 6 (S.fld f a)) d.val := by
  have hf := f.isLt
  have hd := d.isLt
  have h : ¬ nR * 2 + (d.val + 6 * f.val) < nR * lay5.dr := by
    show ¬ nR * 2 + (d.val + 6 * f.val) < nR * 2
    omega
  have h' : nR * 2 + (d.val + 6 * f.val) - nR * lay5.dr < nF * lay5.df := by
    show nR * 2 + (d.val + 6 * f.val) - nR * 2 < nF * 6
    omega
  have h1 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) / 6 = f.val := by omega
  have h2 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) % 6 = d.val := by omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h')]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_zero (S : Wit nR nF (0 + 0)) (n : ℕ) (hn : nR * 2 + nF * 6 ≤ n) (a : Fin 128) :
    cells lay5 noBin S n a = 0 := by
  have h : ¬ n < nR * lay5.dr := by
    show ¬ n < nR * 2
    omega
  have h' : ¬ n - nR * lay5.dr < nF * lay5.df := by
    show ¬ n - nR * 2 < nF * 6
    omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
    dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero _))]

theorem digit2_zero (x : ℤ) : digit 64 2 x 0 = lowDigit 64 x := by
  simp [digit]

theorem digit2_one (x : ℤ) : digit 64 2 x 1 = top 64 x := by
  simp [digit]

/-- completeness.md Section 2.4 for a base-64 stage input: the physical energy is the weighted
sum of the squared logical digits, two per response coordinate and six per field coefficient. -/
theorem energy_lay5 (S : Wit nR nF (0 + 0)) (N : ℕ) (hN : nR * 2 + nF * 6 ≤ N) :
    energy N (cells lay5 noBin S)
      = ∑ p : Fin nR, ∑ a : Fin 128, (wLog a.val : ℝ)
          * (((lowDigit 64 (S.y p a) : ℤ) : ℝ) ^ 2 + ((top 64 (S.y p a) : ℤ) : ℝ) ^ 2)
        + ∑ f : Fin nF, ∑ a : Fin 128, (wLog a.val : ℝ) * (f64 (S.fld f a) : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = nR * 2 + (nF * 6 + K) := ⟨N - (nR * 2 + nF * 6), by omega⟩
  rw [energy_eq, sum_range_add, sum_range_add]
  have h3 : ∑ x ∈ range K, ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + (nF * 6 + x)) a ^ 2 = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun a _ => by
      rw [cells_zero S _ (by omega)]
      ring
  have h1 : ∑ n ∈ range (nR * 2), ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2
      = ∑ p : Fin nR, ∑ a : Fin 128,
          wLog a.val * (lowDigit 64 (S.y p a) ^ 2 + top 64 (S.y p a) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2) (nR * 2),
      ← (finProdFinEquiv (m := nR) (n := 2)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_two, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have e0 : ((finProdFinEquiv (p, (0 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (0 : Fin 2).val + 2 * p.val := rfl
    have e1 : ((finProdFinEquiv (p, (1 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (1 : Fin 2).val + 2 * p.val := rfl
    rw [e0, e1, cells_resp, cells_resp]
    simp only [Fin.val_zero, Fin.val_one, digit2_zero, digit2_one]
    ring
  have h2 : ∑ n ∈ range (nF * 6), ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2
      = ∑ f : Fin nF, ∑ a : Fin 128, wLog a.val * f64 (S.fld f a) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2) (nF * 6),
      ← (finProdFinEquiv (m := nF) (n := 6)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    unfold f64
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun d => wLog a.val * digit 64 6 (fieldRep 64 6 (S.fld f a)) d ^ 2) 6]
    refine sum_congr rfl fun d _ => ?_
    have e : ((finProdFinEquiv (f, d) : Fin (nF * 6)) : ℕ) = d.val + 6 * f.val := rfl
    rw [e, cells_fld]
  rw [h1, h2, h3]
  push_cast
  ring

end Energy

end C1

end AkitaOffset

/-! ## The energy tail of a base-64 stage input (completeness.md Lemma 7.9 with Bernstein) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- The logical weight as a real. -/
def wR (k : Fin 128) : ℝ := ((wLog k.val : ℤ) : ℝ)

theorem wR_pos (k : Fin 128) : 1 ≤ wR k := by
  unfold wR
  exact_mod_cast wLog_pos k.val

theorem wR_le (k : Fin 128) : wR k ≤ 2 := by
  unfold wR
  exact_mod_cast wLog_le k.val

theorem wR_sum : ∑ k : Fin 128, wR k = 224 := by
  unfold wR
  exact_mod_cast wLog_sum

theorem wR_sq_sum : ∑ k : Fin 128, wR k ^ 2 = 416 := by
  unfold wR
  exact_mod_cast wLog_sq_sum

theorem sum_wR_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 = n * 224 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_wR_sq_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sq_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_sq_prod {n : ℕ} (z : Fin n → Fin 128 → ℤ) :
    ∑ i : Fin n × Fin 128, (z i.1 i.2 : ℝ) ^ 2 = (normSq z : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold normSq
  push_cast
  rfl

theorem sq_le_normSq {n : ℕ} (z : Fin n → Fin 128 → ℤ) (i : Fin n × Fin 128) :
    (z i.1 i.2 : ℝ) ^ 2 ≤ (normSq z : ℝ) := by
  rw [← sum_sq_prod]
  exact Finset.single_le_sum (f := fun i : Fin n × Fin 128 => (z i.1 i.2 : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The field cells of the next stage input as one family of uniform coefficients: openings
(key `E_h`) first, then images (key `T_h`), as in `mkWit`. -/
def fldEquiv (nT nE : ℕ) : Offs nT 0 × Offs nE 0 ≃ (Fin (nE + nT) × Fin 128 → Zq) where
  toFun c := fun j =>
    (if h : j.1.val < nE then c.2.1 ⟨j.1.val, h⟩ else c.1.1 ⟨j.1.val - nE, by omega⟩) j.2
  invFun φ := ((fun t k => φ (⟨nE + t.val, by omega⟩, k), fun i => i.elim0),
    (fun e k => φ (⟨e.val, by omega⟩, k), fun i => i.elim0))
  left_inv c := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) (Prod.ext ?_ (funext fun i => i.elim0))
    · funext t k
      simp
    · funext e k
      simp
  right_inv φ := by
    funext j
    obtain ⟨f, k⟩ := j
    by_cases h : f.val < nE
    · simp [h]
    · have e : (⟨nE + (f.val - nE), by omega⟩ : Fin (nE + nT)) = f := Fin.ext (by simp; omega)
      simp [h, e]

theorem mkWit_fld {nR nT nE : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT 0 × Offs nE 0)
    (f : Fin (nE + nT)) (k : Fin 128) : (mkWit y c).fld f k = fldEquiv nT nE c (f, k) := rfl

/-- The energy of the next stage input as a sum of units: one per response coordinate, a
function of its offset, and one per field coefficient. -/
theorem stage_energy {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) (c : Offs nT 0 × Offs nE 0)
    (o : Fin nR → Fin 128 → Fin 64) :
    energy N (cells lay5 noBin (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 32)) c))
      = ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (o i.1 i.2)
        + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (fldEquiv nT nE c j) := by
  rw [energy_lay5 _ _ hN, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- **completeness.md Lemma 7.9 and the Bernstein tail of Lemma 7.10**, for a base-64 stage
input with `nR` response elements and `nE + nT` field elements. Fix the response `z` with
`‖z‖² ≤ cap`. Over the uniform response offset and the uniform field cells, the energy exceeds
`m + t` with probability at most `exp(-t²/(2(V + M t/3)))`, where `m`, `V` and `M` bound the
mean, the variance sum and the centered units. `rv`, `lam` and `B` are rational stand-ins for
`√Var(l²)`, `√(4 cap/(416 nR))` and `√cap`. -/
theorem stage_tail (hF : FieldLaw64) {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) {cap rv lam B m V M t : ℝ} (hz : (normSq z : ℝ) ≤ cap)
    (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) (hlam : 0 < lam) (hB0 : 0 ≤ B)
    (hB : cap ≤ B ^ 2) (hMr : 1367 + B / 16 ≤ M) (hMf : 6830 ≤ M)
    (hm : nR * 224 * (1367 / 4) + cap * (2 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) ≤ m)
    (hV : nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
      + cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 416
        * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) ≤ V)
    (hV0 : 0 < V) (ht : 0 ≤ t) :
    uPr ((Offs nT 0 × Offs nE 0) × (Fin nR → Fin 128 → Fin 64))
        (fun w => m + t ≤ energy N (cells lay5 noBin
          (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1)))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hw0 : ∀ k, 0 ≤ wR k := fun k => zero_le_one.trans (wR_pos k)
  have hcap0 : 0 ≤ cap := by
    refine le_trans ?_ hz
    rw [← sum_sq_prod]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < rv + 1 / 2 := by positivity
  have hmean : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ m := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_mean (hw0 i.2) _).trans ?_
        have h2 := wR_le i.2
        have h3 := sq_nonneg (z i.1 i.2 : ℝ)
        nlinarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096))
        = nR * 224 * (1367 / 4) + (normSq z : ℝ) * (2 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) := by
      simp only [E_fieldUnit hF]
      rw [← sum_mul, sum_wR_prod]
    have h4 : (normSq z : ℝ) * (2 / 4096) ≤ cap * (2 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by norm_num)
    linarith
  have hM₁ : ∀ (i : Fin nR × Fin 128) (d : Fin 64), respUnit (wR i.2) (z i.1 i.2) d
      - (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2)) ≤ M := by
    intro i d
    refine (respUnit_centered (hw0 i.2) _ d).trans ?_
    have habs : |(z i.1 i.2 : ℝ)| ≤ B :=
      abs_le_of_sq_le_sq ((sq_le_normSq z i).trans (hz.trans hB)) hB0
    have h1 : wR i.2 * (1367 / 2 + 2 * |(z i.1 i.2 : ℝ)| / 64) ≤ 2 * (1367 / 2 + 2 * B / 64) :=
      mul_le_mul (wR_le i.2) (by linarith) (by positivity) (by norm_num)
    linarith
  have hM₂ : ∀ (j : Fin (nE + nT) × Fin 128) (d : Zq),
      fieldUnit (wR j.2) d - (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ M :=
    fun j d => (fieldUnit_centered hF (hw0 j.2) (wR_le j.2) d).trans hMf
  have hVar : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2)) ≤ V := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_var (wR i.2) (z i.1 i.2) hrv0 hrv).trans ?_
        have hsq : |(z i.1 i.2 : ℝ)| ^ 2 = (z i.1 i.2 : ℝ) ^ 2 := sq_abs _
        rw [← hsq]
        set a := |(z i.1 i.2 : ℝ)| with ha
        have ha0 : 0 ≤ a := abs_nonneg _
        have hw4 : wR i.2 ^ 2 ≤ 4 := by nlinarith [wR_le i.2, hw0 i.2]
        have hA : 0 ≤ a ^ 2 / lam := by positivity
        have hal : a ≤ (lam + a ^ 2 / lam) / 2 := by
          have e : (lam + a ^ 2 / lam) / 2 - a = (a - lam) ^ 2 / (2 * lam) := by
            field_simp
            ring
          have h0 : 0 ≤ (a - lam) ^ 2 / (2 * lam) := by positivity
          linarith
        have t1 : wR i.2 ^ 2 * a ≤ wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2) :=
          mul_le_mul_of_nonneg_left hal (sq_nonneg _)
        have t2 : wR i.2 ^ 2 * (a ^ 2 / lam) ≤ 4 * (a ^ 2 / lam) :=
          mul_le_mul_of_nonneg_right hw4 hA
        have t3 : wR i.2 ^ 2 * a ^ 2 ≤ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hw4 (sq_nonneg a)
        have t4 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
            ≤ 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2)) :=
          mul_le_mul_of_nonneg_left t1 (by positivity)
        have t5 : (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam))
            ≤ (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) :=
          mul_le_mul_of_nonneg_left t2 (by positivity)
        have e1 : wR i.2 ^ 2 * (rv + (a / 64 + 1 / 2)) ^ 2
            = wR i.2 ^ 2 * (rv + 1 / 2) ^ 2 + 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
              + wR i.2 ^ 2 * a ^ 2 / 4096 := by ring
        have e2 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2))
            = wR i.2 ^ 2 * ((rv + 1 / 2) * lam / 64)
              + (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam)) := by ring
        have e3 : a ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
            = (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) + 4 * a ^ 2 / 4096 := by
          field_simp
        rw [e1, e3]
        linarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096))
        = nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_sq_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 416
          * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
      simp only [Var_fieldUnit hF]
      rw [← sum_mul, sum_wR_sq_prod]
    have h4 : (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
        ≤ cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    linarith
  have hM0 : 0 ≤ M := le_trans (by norm_num) hMf
  have hb := FinProb.bernstein_two_blocks
    (fun _ : Fin nR × Fin 128 => FinProb.uniform (Fin 64))
    (fun _ : Fin (nE + nT) × Fin 128 => FinProb.uniform Zq)
    (fun i => respUnit (wR i.2) (z i.1 i.2)) (fun j => fieldUnit (wR j.2))
    hmean hM₁ hM₂ hVar hV0 hM0 ht
  rw [FinProb.piD_uniform, FinProb.piD_uniform] at hb
  have hp := FinProb.Pr_prod (FinProb.uniform (Fin nR × Fin 128 → Fin 64))
    (fun _ => FinProb.uniform (Fin (nE + nT) × Fin 128 → Zq))
    (fun w => m + t ≤ ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (w.1 i)
      + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (w.2 j))
  rw [FinProb.prod_uniform, FinProb.uniform_Pr, uniformPr_eq_uPr] at hp
  have hfin := hp.trans_le hb
  refine le_trans (le_of_eq ?_) hfin
  rw [← (bal_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr
    (Equiv.curry (Fin nR) (Fin 128) (Fin 64)).symm (fldEquiv nT nE)))).uPr]
  refine uPr_congr fun w => ?_
  rw [stage_energy z N hN]
  rfl

/-- completeness-v2.md Section 7.6: for every `z_5` with `‖z_5‖² ≤ cap_L5 = 1,603,011,704`,
`Pr[E(S_T) > 36,098,785] ≤ 2.189·10⁻²¹` over the response offset and the field cells of `S_T`.
Here `m* ≤ 34,698,785`, `V_T ≤ 17,413,516,453` and `M_T ≤ 6,830`. -/
theorem entryT (hF : FieldLaw64) (z : Fin 128 → Fin 128 → ℤ) (hz : normSq z ≤ 1603011704) :
    uPr ((Offs 56 0 × Offs 7 0) × (Fin 128 → Fin 128 → Fin 64))
        (fun w => 36098785 < ET (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := by
  have hz' : (normSq z : ℝ) ≤ 1603011704 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 7) z 640 (by norm_num) (cap := 1603011704)
    (rv := 305670165374379 / 1000000000000) (lam := 86753439 / 250000) (B := 40038)
    (m := 34698785) (V := 17413516453) (M := 6830) (t := 1400000) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) (h.trans Bernstein.tail_T_le)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e]
  exact hw.le

/-- The mean bound `μ_5` of completeness-v2.md Section 7.4 as an exact rational,
`44,476,455.4656…`: `57,344·341.5 + 14,336 + 64·224·E f_64 + 2·cap_L4/4096`. -/
def mu5 : ℝ :=
  256 * 224 * (1367 / 4) + 776026197 * (2 / 4096) + 64 * 224 * (7340099066751 / 4294967197)

/-- completeness-v2.md Section 7.4, energy: for every `z_4` with
`‖z_4‖² ≤ cap_L4 = 776,026,197` and every `e5 ≥ μ_5 + 572,607`, `Pr[E(S_5) > e5]` is at most
the Bernstein tail at `V_5 ≤ 22,595,696,813`, `M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem entry5 (hF : FieldLaw64) (z : Fin 256 → Fin 128 → ℤ) (hz : normSq z ≤ 776026197)
    {e5 : ℝ} (he5 : mu5 + 572607 ≤ e5) :
    uPr ((Offs 56 0 × Offs 8 0) × (Fin 256 → Fin 128 → Fin 64))
        (fun w => e5 < E5 (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) := by
  have hz' : (normSq z : ℝ) ≤ 776026197 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 8) z 896 (by norm_num) (cap := 776026197)
    (rv := 305670165374379 / 1000000000000) (lam := 10670421 / 62500) (B := 27858)
    (m := mu5) (V := 22595696813) (M := 6830) (t := 572607) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold mu5; norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) h
  exact he5.trans hw.le

end C1

end AkitaOffset

/-! ## Terminal acceptance (completeness.md Lemma 7.8) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Masks have 31 entries `±1` -/

theorem signedMask_abs_sum {n : ℕ} (S : Finset (Fin n)) (σ : ℕ) :
    ∑ i, |signedMask S σ i| = (#S : ℤ) := by
  have h : ∀ i, |signedMask S σ i| = if i ∈ S then 1 else 0 := by
    intro i
    unfold signedMask
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_boole]
  simp

theorem card_colexSet_le (n m r : ℕ) : #(colexSet n m r) ≤ m := by
  unfold colexSet
  split_ifs with h
  · have hmem : (colexSets n m).orderEmbOfFin rfl ⟨r, h⟩
        ∈ (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding :=
      Finset.orderEmbOfFin_mem (colexSets n m) rfl ⟨r, h⟩
    obtain ⟨S, hS, hSe⟩ := mem_map.1 hmem
    rw [← hSe]
    exact (mem_powersetCard.1 hS).2.le
  · simp

theorem mask31_abs_sum (cand : ℕ) : ∑ i, |mask31 cand i| ≤ 31 := by
  unfold mask31
  rw [signedMask_abs_sum]
  exact_mod_cast card_colexSet_le 128 31 _

theorem poolMasks_mask {F : Filter} {n W : ℕ} {pool : Fin n → Fin (2 ^ 130)}
    {m : Fin W → Fin 128 → ℤ} (h : poolMasks F W pool = some m) (r : Fin W) :
    ∃ cand, m r = mask31 cand := by
  unfold poolMasks at h
  split_ifs at h with hW
  obtain rfl := Option.some.inj h
  exact ⟨_, rfl⟩

/-! ### The response is small -/

theorem negMul_abs_le {d : ℕ} (c s : Fin d → ℤ) {B : ℤ} (hs : ∀ j, |s j| ≤ B) (k : Fin d) :
    |negMul c s k| ≤ (∑ i, |c i|) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hs k)
  unfold negMul
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin d,
      |if (i.val + j.val) % d = k.val then
          (if i.val + j.val < d then c i * s j else -(c i * s j)) else 0|
        ≤ if (i.val + j.val) % d = k.val then |c i| * B else 0 := by
    intro j
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · simp
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hcard : #(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have h : (i.val + a.val) % d = (i.val + b.val) % d := ha.trans hb.symm
    have h' : a.val % d = b.val % d := Nat.ModEq.add_left_cancel' i.val h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
    exact Fin.ext h'
  have hc : (#(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) : ℤ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [mul_nonneg (abs_nonneg (c i)) hB]

theorem foldZ_abs_le {R P : ℕ} (masks : Fin R → Fin 128 → ℤ)
    (hm : ∀ r, ∃ cand, masks r = mask31 cand) (c : ℕ → Fin 128 → ℤ) (hc : ∀ n j, |c n j| ≤ 32)
    (p : Fin P) (k : Fin 128) : |foldZ masks c p k| ≤ R * 1984 := by
  unfold foldZ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ r : Fin R, |negMul (masks r) (pack (c (r.val * P + p.val))) k| ≤ 1984 := by
    intro r
    obtain ⟨cand, hr⟩ := hm r
    rw [hr]
    refine (negMul_abs_le _ _ (B := 64) (fun j => ?_) k).trans ?_
    · have := pack_abs_le (hc (r.val * P + p.val)) j
      linarith
    · have := mask31_abs_sum cand
      linarith
  refine (sum_le_sum fun r _ => h r).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Legal stage inputs have digits in `[-32, 32]` -/

theorem lowDigit_abs (x : ℤ) : |lowDigit 64 x| ≤ 32 := by
  have h := lowDigit_mem even_64 (by norm_num) x
  rw [offsets, half_64, mem_Ico] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem top_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 32 ≤ 64 * B') :
    -B' ≤ top 64 x ∧ top 64 x ≤ B' := by
  rw [top_eq (by norm_num), half_64]
  push_cast
  constructor <;> omega

theorem fieldRep_bound (b δ : ℕ) (v : Zq) :
    -4294967296 ≤ fieldRep b δ v ∧ fieldRep b δ v ≤ 4294967296 := by
  have h : v.val < 4294967197 := ZMod.val_lt v
  have hq : ((q : ℕ) : ℤ) = 4294967197 := by norm_num [q]
  unfold fieldRep
  rw [hq]
  split_ifs <;> constructor <;> omega

theorem top5_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 64)^[5] x| ≤ 32 := by
  have h1 := top_bound h (B' := 67108865) (by norm_num)
  have h2 := top_bound h1 (B' := 1048577) (by norm_num)
  have h3 := top_bound h2 (B' := 16385) (by norm_num)
  have h4 := top_bound h3 (B' := 257) (by norm_num)
  have h5 := top_bound h4 (B' := 5) (by norm_num)
  show |top 64 (top 64 (top 64 (top 64 (top 64 x))))| ≤ 32
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

theorem digit6_abs (v : Zq) (d : ℕ) : |digit 64 6 (fieldRep 64 6 v) d| ≤ 32 := by
  unfold digit
  split_ifs
  · exact lowDigit_abs _
  · exact top5_abs (fieldRep_bound 64 6 v)

theorem cells_abs_le {nR nF : ℕ} (S : Wit nR nF (0 + 0)) (hy : InRange (-2080) 2015 S.y)
    (n : ℕ) (j : Fin 128) : |cells lay5 noBin S n j| ≤ 32 := by
  by_cases h1 : n < nR * 2
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < nR, ∃ e < 2, n = e + 2 * m :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay5 noBin S (e + 2 * m) j = digit 64 2 (S.y ⟨m, hm⟩ j) e from
      cells_resp S ⟨m, hm⟩ ⟨e, he⟩ j]
    interval_cases e
    · rw [digit2_zero]
      exact lowDigit_abs _
    · rw [digit2_one, top_eq (by norm_num), half_64]
      have h := hy ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < nR * 2 + nF * 6
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < nF, ∃ d < 6, n = nR * 2 + (d + 6 * f) :=
        ⟨(n - nR * 2) / 6, by omega, (n - nR * 2) % 6, by omega, by omega⟩
      rw [show cells lay5 noBin S (nR * 2 + (d + 6 * f)) j
        = digit 64 6 (fieldRep 64 6 (S.fld ⟨f, hf⟩ j)) d from cells_fld S ⟨f, hf⟩ ⟨d, hd⟩ j]
      exact digit6_abs _ _
    · rw [cells_zero S n (by omega)]
      norm_num

/-! ### The payload fits -/

theorem riceBits_le (z : Fin 128 → Fin 128 → ℤ) (hn : normSq z ≤ 1135350370) :
    riceBits z ≤ 8 * 24576 := by
  have key : ∀ p k, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
      else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) ≤ 69169 + z p k ^ 2 := by
    intro p k
    split_ifs with h0
    · have h1 : (((2 * z p k).toNat / 256 : ℕ) : ℤ) * 256 ≤ 2 * z p k := by
        have := Nat.div_mul_le_self (2 * z p k).toNat 256
        have e : (((2 * z p k).toNat : ℕ) : ℤ) = 2 * z p k := Int.toNat_of_nonneg (by linarith)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k - 263)]
    · have h1 : (((-2 * z p k - 1).toNat / 256 : ℕ) : ℤ) * 256 ≤ -2 * z p k - 1 := by
        have := Nat.div_mul_le_self (-2 * z p k - 1).toNat 256
        have e : (((-2 * z p k - 1).toNat : ℕ) : ℤ) = -2 * z p k - 1 :=
          Int.toNat_of_nonneg (by omega)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k + 263)]
  have h2 : (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
      ≤ 16384 * 69169 + normSq z := by
    calc (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
          (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
        = ∑ p : Fin 128, ∑ k : Fin 128, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
            else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) := by
          push_cast
          simp only [mul_sum]
      _ ≤ ∑ p : Fin 128, ∑ k : Fin 128, (69169 + z p k ^ 2) :=
          sum_le_sum fun p _ => sum_le_sum fun k _ => key p k
      _ = 16384 * 69169 + normSq z := by
          unfold normSq
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have h3 : riceBits z = 147456 + ∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 := by
    unfold riceBits
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h3]
  omega

/-- **completeness.md Lemma 7.8.** For a legal `S_T`, a terminal attempt whose pool gives five
masks and whose response passes the cap `‖z_T‖² ≤ 1,135,350,370` is admitted: every coordinate
has magnitude at most `5·31·64 = 9,920 < 2^15`, and the Rice payload is at most
`147,456 + 33,694` bits. -/
theorem admT_of_cap (F : Filter) (s : St 6) (hs : Legal6 s) (a : At 6)
    (m : Fin 5 → Fin 128 → ℤ) (hm : poolMasks F 5 a = some m)
    (hcap : normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : admT F s a := by
  refine ⟨m, hm, fun p k => ?_, riceBits_le _ hcap, hcap⟩
  have h := foldZ_abs_le m (poolMasks_mask hm) (cells lay5 noBin s) (cells_abs_le s hs) p k
  rw [abs_le] at h
  push_cast at h
  constructor <;> linarith [h.1, h.2]

/-! ### The Markov identity on the inner set (completeness.md Section 2.3) -/

/-- The masks of weight 31: entries in `{0, ±1}`, exactly 31 of them nonzero. -/
def Shell31 (c : Fin 128 → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #(univ.filter fun i => c i ≠ 0) = 31

/-- A family of masks with mean zero and second-moment matrix `(31/128)·Id`
(`admissionlaw/orbit.md` line 16; archive `proof.md`, "Why the outer family is exactly
isotropic", applied to the inner level set). -/
structure Isotropic (I : Finset (Fin 128 → ℤ)) : Prop where
  mean : ∀ i, ∑ c ∈ I, c i = 0
  cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0
  diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31

/-- The sampling law of one attempt with a pool of `n` candidates and `W` masks, relative to a
set `I` of masks (archive `proof.md`, "Why the paper's inputs satisfy the assumptions", last
paragraph; `orbit.md` lines 12 to 16): the event `G` that the pool gives `W` masks, all in `I`,
has probability at least `g`, and on `G` the masks are independent and uniform on `I`. Stated as
one inequality: `Pr[G and A(masks)] ≥ g · Pr_{I^W}[A]` for every event `A`. -/
def PoolLaw (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) (g : ℝ) : Prop :=
  ∀ A : (Fin W → Fin 128 → ℤ) → Prop,
    g * (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ)
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)

/-- **Hypothesis (slice 3, challenge filter).** The inner set `I = {ρ < 13 − 351·2^-48}` of the
shell is nonempty and isotropic, and for every filter between the two level sets one attempt
with a pool of `n` candidates has the sampling law above with constant `g`. -/
def MaskLaw (W n : ℕ) (g : ℝ) : Prop :=
  ∃ I : Finset (Fin 128 → ℤ), (∀ c, c ∈ I ↔ Shell31 c ∧ Inner c) ∧ I.Nonempty ∧ Isotropic I ∧
    ∀ F : Filter, PoolLaw F I W n g

/-- The signed shift of `s` by `i` positions in `ℤ[X]/(X^128 + 1)`. -/
def shiftT (s : Fin 128 → ℤ) (i k : Fin 128) : ℤ :=
  ∑ j : Fin 128, if (i.val + j.val) % 128 = k.val then
    (if i.val + j.val < 128 then s j else -s j) else 0

theorem negMul_eq (c s : Fin 128 → ℤ) (k : Fin 128) :
    negMul c s k = ∑ i, c i * shiftT s i k := by
  unfold negMul shiftT
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem sum_sq_of_injective {f : Fin 128 → Fin 128} (hf : Function.Injective f)
    (a : Fin 128 → ℤ) :
    ∑ k, (∑ j, if f j = k then a j else 0) * (∑ j, if f j = k then a j else 0)
      = ∑ j, a j * a j := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ k, ∑ j', (if f j = k then a j else 0) * (if f j' = k then a j' else 0)
      = if f j = k then a j * ∑ j', (if f j' = k then a j' else 0) else 0 := by
    intro k
    split_ifs
    · rw [mul_sum]
    · simp
  simp only [h, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_eq_single j (fun b _ hb => by
    have : f b ≠ f j := fun h => hb (hf h)
    simp [this]) (by simp)]
  simp

theorem shiftT_sq_sum (s : Fin 128 → ℤ) (i : Fin 128) :
    ∑ k, shiftT s i k * shiftT s i k = ∑ j, s j * s j := by
  have hf : Function.Injective fun j : Fin 128 =>
      (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) := by
    intro a b hab
    have h : (i.val + a.val) % 128 = (i.val + b.val) % 128 := Fin.mk.inj hab
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  have h := sum_sq_of_injective hf fun j => if i.val + j.val < 128 then s j else -s j
  have e1 : ∀ k : Fin 128, shiftT s i k
      = ∑ j : Fin 128, if (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) = k
          then (if i.val + j.val < 128 then s j else -s j) else 0 := by
    intro k
    unfold shiftT
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.ext_iff]
  simp only [e1]
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem iso_mean_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ)
    (k : Fin 128) : ∑ c ∈ I, negMul c s k = 0 := by
  simp only [negMul_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hI.mean, zero_mul, sum_const_zero]

/-- One row: `Σ_{c ∈ I} ‖c·s‖² = 31·|I|·‖s‖²`. -/
theorem iso_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ) :
    ∑ c ∈ I, ∑ k, negMul c s k * negMul c s k = #I * 31 * ∑ j, s j * s j := by
  have h1 : ∀ c : Fin 128 → ℤ, ∑ k, negMul c s k * negMul c s k
      = ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k := by
    intro c
    simp only [negMul_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [h1]
  have h2 : ∑ c ∈ I, ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k
      = ∑ i, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
  rw [h2]
  have h3 : ∀ i : Fin 128, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k
      = (∑ c ∈ I, c i ^ 2) * ∑ j, s j * s j := by
    intro i
    rw [Finset.sum_eq_single i (fun i' _ h => by rw [hI.cross i i' (Ne.symm h), zero_mul])
      (by simp), shiftT_sq_sum]
    simp only [sq]
  simp only [h3]
  rw [← Finset.sum_mul]
  have h4 : (128 : ℤ) * ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = 128 * (#I * 31) := by
    rw [mul_sum]
    simp only [hI.diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h5 : ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = #I * 31 := by linarith
  rw [h5]

theorem pi_sum_single {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g : (Fin 128 → ℤ) → ℤ) (r : Fin W) :
    (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r)
      = (#I : ℤ) ^ W * ∑ c ∈ I, g c := by
  cases W with
  | zero => exact r.elim0
  | succ W' =>
    have h := Finset.prod_univ_sum (fun _ : Fin (W' + 1) => I)
      (fun i c => if i = r then g c else 1)
    have h1 : ∀ m : Fin (W' + 1) → Fin 128 → ℤ,
        ∏ i, (if i = r then g (m i) else 1) = g (m r) := fun m => by
      rw [Finset.prod_ite_eq' univ r fun i => g (m i)]
      simp
    simp only [h1] at h
    rw [← h]
    have h2 : ∀ i : Fin (W' + 1), ∑ c ∈ I, (if i = r then g c else (1 : ℤ))
        = Function.update (fun _ => (#I : ℤ)) r (∑ c ∈ I, g c) i := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp
      · simp [hi]
    simp only [h2]
    rw [Finset.prod_update_of_mem (mem_univ r), prod_const, Finset.card_univ_sdiff,
      Fintype.card_fin, card_singleton, Nat.add_sub_cancel]
    ring

theorem pi_sum_pair_zero {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g h : (Fin 128 → ℤ) → ℤ)
    {r r' : Fin W} (hr : r ≠ r') (hg : ∑ c ∈ I, g c = 0) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r) * h (m r') = 0 := by
  have hp := Finset.prod_univ_sum (fun _ : Fin W => I)
    (fun i c => (if i = r then g c else 1) * (if i = r' then h c else 1))
  have h1 : ∀ m : Fin W → Fin 128 → ℤ,
      ∏ i, ((if i = r then g (m i) else 1) * (if i = r' then h (m i) else 1))
        = g (m r) * h (m r') := fun m => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ r fun i => g (m i),
      Finset.prod_ite_eq' univ r' fun i => h (m i)]
    simp
  simp only [h1] at hp
  rw [← hp]
  refine Finset.prod_eq_zero (mem_univ r) ?_
  simp [hr, hg]

/-- **The Markov identity** of completeness.md Section 2.3 for masks independent and uniform
on an isotropic set: `Σ_{m ∈ I^W} ‖z‖² = |I|^W · 31 · E(S)`, with `z = foldZ m c` over `P`
positions and `E(S)` the physical energy of the `W·P` cells. -/
theorem iso_normSq {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (hne : I.Nonempty) (W P : ℕ)
    (c : ℕ → Fin 128 → ℤ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), normSq (foldZ (P := P) m c)
      = (#I : ℤ) ^ W * (31 * ∑ p : Fin P, ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) := by
  have hI0 : (0 : ℤ) < #I := by exact_mod_cast card_pos.2 hne
  have hp : ∀ p : Fin P, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
      ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) * ((#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j)) := by
    intro p
    have h1 : ∀ m : Fin W → Fin 128 → ℤ, ∑ k, foldZ m c p k ^ 2
        = ∑ k, ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
            * negMul (m r') (pack (c (r'.val * P + p.val))) k := by
      intro m
      unfold foldZ
      simp only [sq, Finset.sum_mul_sum]
    simp only [h1]
    rw [Finset.sum_comm, mul_sum]
    have h2 : ∀ k : Fin 128, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
        ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
          * negMul (m r') (pack (c (r'.val * P + p.val))) k
        = ∑ r : Fin W, (#I : ℤ) ^ W * ∑ x ∈ I,
            negMul x (pack (c (r.val * P + p.val))) k
              * negMul x (pack (c (r.val * P + p.val))) k := by
      intro k
      rw [Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single r (fun r' _ hr' =>
        pi_sum_pair_zero I (fun x => negMul x (pack (c (r.val * P + p.val))) k)
          (fun x => negMul x (pack (c (r'.val * P + p.val))) k) (Ne.symm hr')
          (iso_mean_row hI _ k)) (by simp)]
      exact pi_sum_single I
        (fun x => negMul x (pack (c (r.val * P + p.val))) k
          * negMul x (pack (c (r.val * P + p.val))) k) r
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [← mul_sum]
    have h3 : ∀ r : Fin W, ∑ k, ∑ x ∈ I, negMul x (pack (c (r.val * P + p.val))) k
        * negMul x (pack (c (r.val * P + p.val))) k
        = #I * 31 * ∑ j, pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j :=
      fun r => by rw [Finset.sum_comm, iso_row hI]
    simp only [h3, ← mul_sum]
    ring
  have hp' : ∀ p : Fin P, ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) :=
    fun p => mul_left_cancel₀ hI0.ne' (hp p)
  unfold normSq
  rw [Finset.sum_comm]
  simp only [hp', ← mul_sum]

/-- The physical energy of `W·P` cells, by position and row. -/
theorem energy_rows (W P : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy (W * P) c = ((∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j : ℤ) : ℝ) := by
  unfold energy
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun n => ∑ j : Fin 128, pack (c n) j ^ 2) (W * P),
    ← (finProdFinEquiv (m := W) (n := P)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  have e : ((finProdFinEquiv (r, p) : Fin (W * P)) : ℕ) = r.val * P + p.val := by
    show p.val + P * r.val = r.val * P + p.val
    ring
  rw [e]
  exact sum_congr rfl fun j _ => sq _

/-! ### One terminal attempt and the 4,096 retries (completeness.md Lemma 7.10) -/

/-- One terminal attempt on a legal `S_T` with `E(S_T) ≤ x` is admitted with probability at
least `g (1 − 31 x / cap_T)`: Lemma 7.8 and Markov with the identity on `I`. -/
theorem admT_prob {g : ℝ} (hL : MaskLaw 5 151 g) (hg : 0 ≤ g) (F : Filter) (s : St 6)
    (hs : Legal6 s) {x : ℝ} (hE : ET s ≤ x) :
    g * (1 - 31 * x / 1135350370) ≤ uPr (At 6) (admT F s) := by
  obtain ⟨I, -, hne, hI, hlaw⟩ := hL
  have hlaw' := hlaw F (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ 5 := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hmono : uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 5 => I) ∧
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ uPr (At 6) (admT F s) :=
    uPr_mono fun a ⟨m, hm, _, hcap⟩ => admT_of_cap F s hs a m hm hcap
  have hsum := iso_normSq hI hne 5 128 (cells lay5 noBin s)
  have hEn : ET s = ((∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j : ℤ) : ℝ) :=
    energy_rows 5 128 (cells lay5 noBin s)
  set En : ℤ := ∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j with hEnd
  set Pi5 := Fintype.piFinset fun _ : Fin 5 => I with hPi5
  have hcardPi5 : (#Pi5 : ℝ) = (#I : ℝ) ^ 5 := by
    rw [hPi5, Fintype.card_piFinset]
    simp
  have hbad : (1135350370 : ℤ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℤ) ^ 5 * (31 * En) := by
    rw [← hsum]
    calc (1135350370 : ℤ) * #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
        = ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370), 1135350370 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370),
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi5, normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi5.filter fun m =>
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
      + #(Pi5.filter fun m => ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      = (#I : ℝ) ^ 5 := by
    rw [← hcardPi5]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (1135350370 : ℝ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℝ) ^ 5 * (31 * x) := by
    have h1 : ((1135350370 : ℤ) * #(Pi5.filter fun m =>
        ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
        ≤ (((#I : ℤ) ^ 5 * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ 5 * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ 5 * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
      ≤ #(Pi5.filter fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
    have e : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
        = (#I : ℝ) ^ 5 - (#I : ℝ) ^ 5 * (31 * x) / 1135350370 := by ring
    rw [e]
    have h3 : (#I : ℝ) ^ 5 * (31 * x) / 1135350370
        ≥ #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
      ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := by
    calc (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
        = g * ((#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)) := by ring
      _ ≤ g * #(Pi5.filter fun m =>
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ 5 * uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
            m ∈ Pi5 ∧
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
          convert hlaw'
      _ ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := mul_le_mul_of_nonneg_left hmono hI0.le
  exact le_of_mul_le_mul_left h4 hI0

/-- `K` independent uniform attempts are all rejected with probability `(1 − p)^K`. -/
theorem uPr_exhaust {α : Type} [Fintype α] [Nonempty α] (adm : α → Prop) (K : ℕ) :
    uPr (Fin K → α) (fun x => ∀ k, ¬ adm (x k)) = (1 - uPr α adm) ^ K := by
  rw [← unif_Pr adm, ← Chain.Pr_exhaust (unif α) adm K]
  symm
  refine Pr_eq_uPr_of_const _ (fun x => ?_) _
  simp only [Chain.attempts, Chain.FinProb.pi, unif, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow]
  rw [one_div_pow]

theorem uPr_le_one {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [← unif_Pr]
  exact (unif α).Pr_le_one A

/-- The constant `g_5 = (1 − 2^-79)(1 − 0.00091)^5` of completeness.md Section 2.3. -/
def g5 : ℝ := (1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ 5

/-- **Row `T_Tex`** (completeness-v2.md Section 7.7, completeness.md Lemmas 7.8 and 7.10): for
every legal `S_T` with `E(S_T) ≤ x_T ≤ 36,098,785`, all 4,096 terminal attempts are rejected
with probability at most `(1 − g_5 (1 − 31 x_T/cap_T))^4096 ≤ 3.9·10⁻²⁶`. -/
theorem rowTex (hL : MaskLaw 5 151 g5) {xT : ℝ} (hx : xT ≤ 36098785) :
    RowTex xT (3.9 / 10 ^ 26) := by
  intro F s hs hE
  have hg : (0.9954 : ℝ) ≤ g5 := by
    unfold g5
    norm_num
  have hp := admT_prob hL (le_trans (by norm_num) hg) F s hs (hE.trans hx)
  have hp1 := uPr_le_one (admT F s)
  have hlow : (0.01428 : ℝ) ≤ uPr (At 6) (admT F s) := by
    refine le_trans ?_ hp
    have h1 : (0.9954 : ℝ) * (1 - 31 * 36098785 / 1135350370)
        ≤ g5 * (1 - 31 * 36098785 / 1135350370) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ h1
    norm_num
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - uPr (At 6) (admT F s) ≤ 1 - 0.01428)
    4096).trans ?_
  have h1 : ((1 : ℝ) - 0.01428) ^ 16 ≤ 0.7945 := by norm_num
  have h2 : (0.7945 : ℝ) ^ 16 ≤ 0.02521 := by norm_num
  have h3 : (0.02521 : ℝ) ^ 16 ≤ 3.9 / 10 ^ 26 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.01428) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.01428) ^ 4096 = ((((1 : ℝ) - 0.01428) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.7945 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.02521 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 3.9 / 10 ^ 26 := h3

end C1

end AkitaOffset

/-! ## The rows `T_Tin` and `T_5in` (energy) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- One attempt read as (pool, (field cells, response offset)). -/
def attemptEquiv (Φ Pool O : Type) : Φ × (Pool × O) ≃ Pool × (Φ × O) where
  toFun v := (v.2.1, (v.1, v.2.2))
  invFun u := (u.2.1, (u.1, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- One L5 attempt: the pool gives masks whose response passes the cap, and the next stage
input has `E(S_T) > 36,098,785`. The range test is dropped (completeness.md Lemma 6.4). -/
theorem attemptT (hF : FieldLaw64) (F : Filter) (s : St 5) :
    uPr (Ph 5 × At 5) (fun v => ∃ m, poolMasks F 7 v.2.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((v.2.2 p k).val : ℤ) - 32)) v.1))
      ≤ 2.189 / 10 ^ 21 := by
  refine uPr_comp_le (bal_equiv (attemptEquiv (Offs 56 0 × Offs 7 0) (Fin 165 → Fin (2 ^ 130))
    (Fin 128 → Fin 128 → Fin 64)))
    (A := fun u => ∃ m, poolMasks F 7 u.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((u.2.2 p k).val : ℤ) - 32)) u.2.1))
    (fun _ h => h) ?_
  refine uPr_prod_le fun pool => ?_
  cases hpm : poolMasks F 7 pool with
  | none =>
    refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
    rintro b ⟨m, hm, -⟩
    exact absurd (hpm.symm.trans hm) (by simp)
  | some m =>
    by_cases hC : normSq (z5 s m) ≤ 1603011704
    · refine (uPr_mono ?_).trans (entryT hF (z5 s m) hC)
      rintro b ⟨m', hm', -, h⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact h
    · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
      rintro b ⟨m', hm', hC', -⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact hC hC'

/-- **Row `T_Tin`** (completeness-v2.md Section 7.6, completeness.md Lemma 7.9), with a union
bound over the 4,096 attempts in place of the ratio form of Lemma 5.3′: the bound is
`4096 · 2.189·10⁻²¹ ≤ 9·10⁻¹⁸` and holds for every `S_5`, so it uses neither `E*_5` nor
`θ_5`. -/
theorem rowTin (hF : FieldLaw64) (e5 θ5 : ℝ) {xT : ℝ} (hx : 36098785 ≤ xT) :
    RowTin e5 θ5 xT (9 / 10 ^ 18) := by
  intro F s _ _
  have h1 := attemptT hF F s
  have h2 : ∀ k : Fin 4096, uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
        36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := fun k =>
    uPr_comp_le (Bal.prodMap (bal_id (α := Ph 5)) (bal_eval (W := fun _ : Fin 4096 => At 5) k))
      (fun _ h => h) h1
  refine (uPr_mono (B := fun w => ∃ k : Fin 4096, ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧
    normSq (z5 s m) ≤ 1603011704 ∧
    36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1)) ?_).trans
    ((uPr_exists_le _).trans ?_)
  · rintro w ⟨s6, hs, hE⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ hs
    obtain ⟨m, hm, hC, rfl⟩ := bind_ite_some hk
    exact ⟨k, m, hm, hC.1, hx.trans_lt hE⟩
  · refine (sum_le_sum fun k _ => h2 k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Row `T_Tin` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTin_table (hF : FieldLaw64) (e5 θ5 : ℝ) :
    RowTin e5 θ5 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTin hF e5 θ5 le_rfl F s h1 h2).trans (by norm_num)

/-- Row `T_Tex` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTex_table (hL : MaskLaw 5 151 g5) : RowTex 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTex hL le_rfl F s h1 h2).trans (by norm_num)

end C1

end AkitaOffset

/-! ## The row `T_5in`, energy, in the ratio form of Lemma 5.3′ -/

namespace AkitaOffset

namespace C1

open Chain

section Ratio

variable {α β : Type} [Fintype α] [Fintype β]

theorem unif_E_prod [Nonempty α] [Nonempty β] (X : α × β → ℝ) :
    (unif (α × β)).E X = (unif α).E fun a => (unif β).E fun b => X (a, b) := by
  rw [← Chain.FinProb.E_prod (unif α) (fun _ => unif β) X]
  unfold Chain.FinProb.E
  refine sum_congr rfl fun p _ => ?_
  simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
  rw [one_div_mul_one_div]

theorem uPr_pos_of [Nonempty α] {A : α → Prop} {a : α} (h : A a) : 0 < uPr α A := by
  rw [uPr_def]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast card_pos.2 ⟨a, by simp [h]⟩

/-- On attempts `x`, if the first admitted attempt gives `s` with `B s`, the selector of
`Chain.sel` reads `1`. -/
theorem sel_firstSome {W σ : Type} (adm : W → Prop) (t : W → Option σ) (B : σ → Prop)
    (h1 : ∀ a s, t a = some s → adm a) (h2 : ∀ a, t a = none → ¬ adm a) :
    ∀ (K : ℕ) (x : Fin K → W) (s : σ), firstSome K (fun k => t (x k)) = some s → B s →
      Chain.sel adm (fun a => if ∃ s, t a = some s ∧ B s then (1 : ℝ) else 0) K x = 1
  | 0, _, _, h, _ => by simp [firstSome] at h
  | K + 1, x, s, h, hB => by
    unfold firstSome at h
    beta_reduce at h
    cases ht : t (x 0) with
    | some s' =>
      rw [ht] at h
      have hs : s' = s := Option.some.inj h
      have hex : ∃ s, t (x 0) = some s ∧ B s := ⟨s, hs ▸ ht, hB⟩
      simp only [Chain.sel, h1 _ _ ht, hex, ↓reduceIte]
    | none =>
      rw [ht] at h
      simp only [Chain.sel, h2 _ ht, ↓reduceIte]
      exact sel_firstSome adm t B h1 h2 K (Fin.tail x) s h hB

/-- A pool event `A0` and, for every pool in `A0`, a bound `c` on the probability of `Bad` over
the rest: `Pr[A0 and Bad] ≤ Pr[A0] · c`. -/
theorem uPr_cond_le {P O Φ : Type} [Fintype P] [Fintype O] [Fintype Φ] [Nonempty P] [Nonempty O]
    [Nonempty Φ] (A0 : P → Prop) (Bad : P → O × Φ → Prop) {c : ℝ}
    (h : ∀ p, A0 p → uPr (O × Φ) (Bad p) ≤ c) :
    uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × O) (fun a => A0 a.1) * c := by
  have h0 : uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × (O × Φ)) (fun u => A0 u.1 ∧ Bad u.1 u.2) :=
    uPr_comp_le (bal_equiv (Equiv.prodAssoc P O Φ))
      (A := fun u : P × (O × Φ) => A0 u.1 ∧ Bad u.1 u.2) (fun _ hw => hw) le_rfl
  refine h0.trans ?_
  rw [← unif_Pr, ← unif_Pr]
  unfold Chain.FinProb.Pr
  rw [← Chain.FinProb.E_mul_const, unif_E_prod, unif_E_prod]
  refine Chain.FinProb.E_mono _ fun p => ?_
  by_cases hA : A0 p
  · simp only [hA, true_and, ↓reduceIte, one_mul]
    rw [Chain.FinProb.E_const]
    have h1 := h p hA
    rw [← unif_Pr] at h1
    exact h1
  · simp only [hA, false_and, ↓reduceIte, zero_mul]
    rw [Chain.FinProb.E_const, Chain.FinProb.E_const]

/-- Lemma 5.3′ in ratio form on uniform attempts: `t φ a` is the next stage input of attempt `a`
on field cells `φ`, `adm` its admission, and `A' ⊇ adm`. If `Pr_1[A' and B] ≤ Pr_1[A'] · c`
and `Pr_1[A'] ≤ r · Pr_1[adm]`, the first admitted of `K` attempts has `B` with probability at
most `r · c`. -/
theorem uPr_firstSome_ratio {W Φ σ : Type} [Fintype W] [Fintype Φ] [Nonempty W] [Nonempty Φ]
    (adm A' : W → Prop) (t : Φ → W → Option σ) (B : σ → Prop)
    (h1 : ∀ φ a s, t φ a = some s → adm a) (h2 : ∀ φ a, t φ a = none → ¬ adm a)
    (hsub : ∀ a, adm a → A' a) (K : ℕ) {r c : ℝ} (hr0 : 0 ≤ r) (hc : 0 ≤ c)
    (hcond : uPr (W × Φ) (fun p => A' p.1 ∧ ∃ s, t p.2 p.1 = some s ∧ B s) ≤ uPr W A' * c)
    (hr : uPr W A' ≤ r * uPr W adm) :
    uPr (Φ × (Fin K → W)) (fun w => ∃ s, firstSome K (fun k => t w.1 (w.2 k)) = some s ∧ B s)
      ≤ r * c := by
  by_cases hex : ∃ a, adm a
  swap
  · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (mul_nonneg hr0 hc))
    rintro w ⟨s, h, -⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ h
    exact hex ⟨_, h1 _ _ _ hk⟩
  obtain ⟨a0, ha0⟩ := hex
  have hp : 0 < (unif W).Pr adm := by
    rw [unif_Pr]
    exact uPr_pos_of ha0
  let f : W → Φ → ℝ := fun a φ => if ∃ s, t φ a = some s ∧ B s then 1 else 0
  have hf : ∀ a φ, 0 ≤ f a φ := fun a φ => by
    change (0 : ℝ) ≤ if _ then 1 else 0
    split_ifs <;> norm_num
  have hr' : (unif W).Pr A' ≤ r * (unif W).Pr adm := by
    rw [unif_Pr, unif_Pr]
    exact hr
  have hcond' : (unif W).E (fun a => if A' a then (unif Φ).E (f a) else 0)
      ≤ (unif W).Pr A' * c := by
    rw [unif_Pr]
    refine le_trans (le_of_eq ?_) hcond
    rw [← unif_Pr]
    unfold Chain.FinProb.Pr
    rw [unif_E_prod]
    refine congrArg _ (funext fun a => ?_)
    by_cases hA : A' a
    · simp only [hA, true_and, ↓reduceIte]
      rfl
    · simp only [hA, false_and, ↓reduceIte]
      exact ((unif Φ).E_const 0).symm
  have hmain := Chain.first_admitted_ratio_bound (unif Φ) (unif W) adm A' f K hp hsub hf hc
    hcond' hr'
  refine le_trans ?_ hmain
  rw [← chainSpace_unif_Pr K]
  unfold Chain.FinProb.Pr
  refine Chain.FinProb.E_mono _ fun w => ?_
  split_ifs with h
  · obtain ⟨s, h5, hB⟩ := h
    exact (sel_firstSome adm (t w.1) B (h1 w.1) (h2 w.1) K w.2 s h5 hB).ge
  · exact Chain.sel_nonneg _ _ (fun a => hf a w.1) K w.2

end Ratio

/-- **Hypothesis (completeness-v2.md Section 7.3; slices 3 and 9).** At L4, for every legal
`S_4` with `E(S_4) ≤ E*_4`, one attempt passes the pool and the cap with probability at most
`r4` times the probability that it is admitted: `Pr_1[A'_4] ≤ r̄_4 · p_4`. -/
def L4Ratio (e4 r4 : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
      ≤ r4 * uPr (At 4) (adm4 F bl s)

theorem try4_some_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4) (s5 : St 5)
    (h : try4 F bl s c a = some s5) : adm4 F bl s a := by
  obtain ⟨m, hm, hC, -⟩ := bind_ite_some h
  exact ⟨m, hm, hC.1, hC.2⟩

theorem try4_none_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4)
    (h : try4 F bl s c a = none) : ¬ adm4 F bl s a := by
  rintro ⟨m, hm, hC1, hC2⟩
  unfold try4 at h
  rw [hm] at h
  have h' : (if normSq (z4 bl s m) ≤ 776026197 ∧
      InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) c) else none) = none := h
  exact ite_none h' ⟨hC1, hC2⟩

/-- **Row `T_5in`, energy** (completeness-v2.md Section 7.4 with Lemma 5.3′, ratio form): for
`e5 ≥ μ_5 + 572,607`, the row holds with `r̄_4` times the Bernstein tail of `entry5`. -/
theorem row5inE (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) :
    Row5inE e4 e5
      (r4 * Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3)))) := by
  intro F bl s hs hE
  refine uPr_firstSome_ratio (adm4 F bl s)
    (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 F bl s φ a) (fun s5 => e5 < E5 s5)
    (fun φ a s5 => try4_some_adm F bl s φ a s5) (fun φ a => try4_none_adm F bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (Real.exp_pos _).le ?_ (hR F bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks F 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 F bl s u.2 (pool, u.1) = some s5 ∧ e5 < E5 s5) ?_
  rintro pool ⟨m, hm, hC⟩
  refine uPr_comp_le (bal_equiv (Equiv.prodComm (Fin 256 → Fin 128 → Fin 64) (Ph 4)))
    (A := fun u : Ph 4 × (Fin 256 → Fin 128 → Fin 64) =>
      e5 < E5 (mkWit (fun p k => z4 bl s m p k + (((u.2 p k).val : ℤ) - 32)) u.1))
    ?_ (entry5 hF (z4 bl s m) hC he5)
  rintro p ⟨s5, h, hE5⟩
  obtain ⟨m', hm', -, rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact hE5

/-- The same with the tail in decimals: `exp(−δ²/(2(V_5 + M_5 δ/3))) ≤ 0.001049355`. -/
theorem row5inE_dec (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) : Row5inE e4 e5 (r4 * 0.001049355) := fun F bl s h1 h2 =>
  (row5inE hF hR hr0 he5 F bl s h1 h2).trans
    (mul_le_mul_of_nonneg_left Bernstein.tail_5_le hr0)

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.stage_tail
#print axioms AkitaOffset.C1.entryT
#print axioms AkitaOffset.C1.entry5
#print axioms AkitaOffset.C1.admT_of_cap
#print axioms AkitaOffset.C1.iso_normSq
#print axioms AkitaOffset.C1.admT_prob
#print axioms AkitaOffset.C1.uPr_firstSome_ratio
#print axioms AkitaOffset.C1.rowTin
#print axioms AkitaOffset.C1.rowTex
#print axioms AkitaOffset.C1.rowTin_table
#print axioms AkitaOffset.C1.rowTex_table
#print axioms AkitaOffset.C1.row5inE
#print axioms AkitaOffset.C1.row5inE_dec
