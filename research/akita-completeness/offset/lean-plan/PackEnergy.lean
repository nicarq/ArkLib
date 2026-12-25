import Mathlib

/-! The packing link: `PᵀP = diag(w)` and `PPᵀ = diag(ω)` for the model's `pack`
(`completeness-final.md` layout facts L2 and L3), the model's `energy` as a weighted sum of
squared logical digits, the identification of `TopRows.pack128` with `pack`, and `E4`, `E5`, `ET`
split into response, field and binary parts with the field part in `FieldDigits.fE` units.

`lean-check.sh` checks single files, so three blocks are restated with identical text:
`offset/lean-plan/Model.lean` lines 13 to 1968 (the model up to `ET`), `TopRows.lean` lines 913 to
925 and 1316 to 1393 (`Packing`, `pack128`), and `FieldDigits.lean` lines 683 to 684 (`fE`).
`packenergy/build.sh` copies them. The proof of `pc_gram` follows the support argument of
`terminal/part1_tools.lean`. -/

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

end C1

end AkitaOffset

namespace TopRows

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

end TopRows

namespace FieldDigits

open OffsetDigit AkitaOffset AkitaOffset.C1 Chain

/-- The digit energy as a real random variable on `Z_q`. -/
def fE (b δ : ℕ) (v : Zq) : ℝ := ∑ i ∈ range δ, (digit b δ (fieldRep b δ v) i : ℝ) ^ 2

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

/-- The cell energy of `TopRows.Packing`, stated for the model's `pack` and `wLog`. -/
theorem pack_energy_real (l : Fin 128 → ℤ) :
    ∑ p, ((pack l p : ℤ) : ℝ) ^ 2 = ∑ j : Fin 128, (wLog j.val : ℝ) * (l j : ℝ) ^ 2 := by
  have h := pack_sq_sum l
  exact_mod_cast h

/-! ### The energy of a stage input by blocks -/

theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a b : ℕ) :
    ∑ n ∈ range (a * b), F n = ∑ m ∈ range a, ∑ d ∈ range b, F (m * b + d) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

section Cells

variable {nR nF nB nBc : ℕ} (L : Lay) (bl : Fin nBc × Fin 128 → Fin nB × Fin 32)
  (S : Wit nR nF nB)

theorem block_lt {n d : ℕ} (m : Fin n) {i : ℕ} (hi : i < d) : m.val * d + i < n * d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt m.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem block_div {m d i : ℕ} (hi : i < d) : (m * d + i) / d = m := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi,
    Nat.zero_add]

theorem block_mod {m d i : ℕ} (hi : i < d) : (m * d + i) % d = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem cells_resp (m : Fin nR) {d : ℕ} (hd : d < L.dr) (j : Fin 128) :
    cells L bl S (m.val * L.dr + d) j = digit L.br L.dr (S.y m j) d := by
  have h := block_lt m hd
  simp only [cells, h, ↓reduceDIte, block_div hd, block_mod hd]

theorem cells_field (f : Fin nF) {i : ℕ} (hi : i < L.df) (j : Fin 128) :
    cells L bl S (nR * L.dr + (f.val * L.df + i)) j
      = digit L.bf L.df (fieldRep L.bf L.df (S.fld f j)) i := by
  have h0 : ¬ nR * L.dr + (f.val * L.df + i) < nR * L.dr := by omega
  have h1 : nR * L.dr + (f.val * L.df + i) - nR * L.dr = f.val * L.df + i := by omega
  have h2 := block_lt f hi
  simp only [cells, h0, h1, h2, ↓reduceDIte, block_div hi, block_mod hi]

theorem cells_bin (n : Fin nBc) (j : Fin 128) :
    cells L bl S (nR * L.dr + nF * L.df + n.val) j
      = digit 2 32 (fieldRep 2 32 (S.bin (bl (n, j)).1)) (bl (n, j)).2.val := by
  have h0 : ¬ nR * L.dr + nF * L.df + n.val < nR * L.dr := by omega
  have h1 : ¬ nR * L.dr + nF * L.df + n.val - nR * L.dr < nF * L.df := by omega
  have h2 : nR * L.dr + nF * L.df + n.val - nR * L.dr - nF * L.df = n.val := by omega
  simp only [cells, h0, h1, h2, Fin.is_lt, ↓reduceDIte]

theorem cells_zero (i : ℕ) (j : Fin 128) :
    cells L bl S (nR * L.dr + nF * L.df + nBc + i) j = 0 := by
  have h0 : ¬ nR * L.dr + nF * L.df + nBc + i < nR * L.dr := by omega
  have h1 : ¬ nR * L.dr + nF * L.df + nBc + i - nR * L.dr < nF * L.df := by omega
  have h2 : ¬ nR * L.dr + nF * L.df + nBc + i - nR * L.dr - nF * L.df < nBc := by omega
  simp only [cells, h0, h1, h2, ↓reduceDIte]

/-- The response part of the energy: both digits of every response coefficient, weighted. -/
def respZ (L : Lay) {nR : ℕ} (y : Fin nR → Fin 128 → ℤ) : ℤ :=
  ∑ m : Fin nR, ∑ j : Fin 128, wLog j.val * ∑ d ∈ range L.dr, digit L.br L.dr (y m j) d ^ 2

/-- The field part of the energy: all digits of every field coefficient, weighted. -/
def fieldZ (L : Lay) {nF : ℕ} (fld : Fin nF → Fin 128 → Zq) : ℤ :=
  ∑ f : Fin nF, ∑ j : Fin 128,
    wLog j.val * ∑ i ∈ range L.df, digit L.bf L.df (fieldRep L.bf L.df (fld f j)) i ^ 2

/-- The binary part of the energy. -/
def binZ {nB nBc : ℕ} (bl : Fin nBc × Fin 128 → Fin nB × Fin 32) (bin : Fin nB → Zq) : ℤ :=
  ∑ n : Fin nBc, ∑ j : Fin 128,
    wLog j.val * digit 2 32 (fieldRep 2 32 (bin (bl (n, j)).1)) (bl (n, j)).2.val ^ 2

theorem wsum_comm (δ : ℕ) (g : ℕ → Fin 128 → ℤ) :
    ∑ d ∈ range δ, ∑ j : Fin 128, wLog j.val * g d j ^ 2
      = ∑ j : Fin 128, wLog j.val * ∑ d ∈ range δ, g d j ^ 2 := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- The energy of the first `N` cells of a stage input, when `N` covers the response, field and
binary cells: the weighted squared digits of the three blocks. -/
theorem energy_cells {N : ℕ} (hN : nR * L.dr + nF * L.df + nBc ≤ N) :
    energy N (cells L bl S) = ((respZ L S.y + fieldZ L S.fld + binZ bl S.bin : ℤ) : ℝ) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [energy_eq, sum_range_add, sum_range_add, sum_range_add, sum_range_mul_add,
    ← Fin.sum_univ_eq_sum_range
      (fun m => ∑ d ∈ range L.dr, ∑ a : Fin 128, wLog a.val * cells L bl S (m * L.dr + d) a ^ 2) nR,
    sum_range_mul_add,
    ← Fin.sum_univ_eq_sum_range
      (fun f => ∑ i ∈ range L.df,
        ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + (f * L.df + i)) a ^ 2) nF,
    ← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + nF * L.df + n) a ^ 2) nBc]
  have hr : ∀ m : Fin nR,
      ∑ d ∈ range L.dr, ∑ a : Fin 128, wLog a.val * cells L bl S (m.val * L.dr + d) a ^ 2
        = ∑ j : Fin 128, wLog j.val * ∑ d ∈ range L.dr, digit L.br L.dr (S.y m j) d ^ 2 := by
    intro m
    rw [← wsum_comm]
    exact sum_congr rfl fun d hd => sum_congr rfl fun j _ => by
      rw [cells_resp L bl S m (mem_range.1 hd)]
  have hf : ∀ f : Fin nF,
      ∑ i ∈ range L.df,
          ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + (f.val * L.df + i)) a ^ 2
        = ∑ j : Fin 128, wLog j.val *
            ∑ i ∈ range L.df, digit L.bf L.df (fieldRep L.bf L.df (S.fld f j)) i ^ 2 := by
    intro f
    rw [← wsum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by
      rw [cells_field L bl S f (mem_range.1 hi)]
  have hz : ∑ i ∈ range R,
      ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + nF * L.df + nBc + i) a ^ 2 = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun a _ => by rw [cells_zero]; ring
  simp only [hr, hf, hz, cells_bin, add_zero]
  rfl

end Cells

/-! ### The field part in `FieldDigits.fE` units -/

/-- The weight of the field unit at coefficient `i.2` of field element `i.1`. -/
def cW {n : ℕ} (i : Fin n × Fin 128) : ℝ := (wLog i.2.val : ℝ)

/-- The field part of the energy is `Σ c_i · fE(v_i)` over the field coefficients, with
`c = cW`. -/
theorem fieldZ_eq (L : Lay) {nF : ℕ} (fld : Fin nF → Fin 128 → Zq) :
    (fieldZ L fld : ℝ) = ∑ i : Fin nF × Fin 128, cW i * FieldDigits.fE L.bf L.df (fld i.1 i.2) := by
  rw [Fintype.sum_prod_type]
  unfold fieldZ cW FieldDigits.fE
  push_cast
  rfl

theorem cW_sum (n : ℕ) : ∑ i : Fin n × Fin 128, cW i = n * 224 := by
  rw [Fintype.sum_prod_type]
  have h : ∑ j : Fin 128, cW ((0 : Fin 1), j) = 224 := by
    unfold cW
    exact_mod_cast wLog_sum
  unfold cW at h ⊢
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cW_sq_sum (n : ℕ) : ∑ i : Fin n × Fin 128, cW i ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  have h : ∑ j : Fin 128, cW ((0 : Fin 1), j) ^ 2 = 416 := by
    unfold cW
    exact_mod_cast wLog_sq_sum
  unfold cW at h ⊢
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cW_mem {n : ℕ} (i : Fin n × Fin 128) : 0 ≤ cW i ∧ cW i ≤ 2 := by
  unfold cW
  have h1 := wLog_pos i.2.val
  have h2 := wLog_le i.2.val
  constructor
  · exact_mod_cast (by omega : (0 : ℤ) ≤ wLog i.2.val)
  · exact_mod_cast h2

/-! ### `E4`, `E5`, `ET` -/

/-- `E(S_4)`: response digits of `y_3` (base 32, depth 2), the 108 × 128 field units
`c · fE 32 7`, and the binary cells. -/
theorem E4_eq (bl : BinLay) (s : St 4) :
    E4 bl s = (respZ lay4 s.y : ℝ)
      + ∑ i : Fin (12 + 96) × Fin 128, cW i * FieldDigits.fE 32 7 (s.fld i.1 i.2)
      + (binZ bl s.bin : ℝ) := by
  unfold E4
  rw [energy_cells lay4 bl s (by norm_num [lay4]), Int.cast_add, Int.cast_add, fieldZ_eq]
  rfl

/-- `E(S_5)`: response digits (base 64, depth 2) and the 64 × 128 field units `c · fE 64 6`. -/
theorem E5_eq (s : St 5) :
    E5 s = (respZ lay5 s.y : ℝ)
      + ∑ i : Fin (8 + 56) × Fin 128, cW i * FieldDigits.fE 64 6 (s.fld i.1 i.2) := by
  unfold E5
  rw [energy_cells lay5 noBin s (by norm_num [lay5]), Int.cast_add, Int.cast_add, fieldZ_eq]
  simp [binZ, lay5]

/-- `E(S_T)`: response digits (base 64, depth 2) and the 63 × 128 field units `c · fE 64 6`. -/
theorem ET_eq (s : St 6) :
    ET s = (respZ lay5 s.y : ℝ)
      + ∑ i : Fin (7 + 56) × Fin 128, cW i * FieldDigits.fE 64 6 (s.fld i.1 i.2) := by
  unfold ET
  rw [energy_cells lay5 noBin s (by norm_num [lay5]), Int.cast_add, Int.cast_add, fieldZ_eq]
  simp [binZ, lay5]

/-- `Σ c_j` and `Σ c_j²` over the field units of `S_4`, `S_5` and `S_T`. -/
theorem cW_sums_C1 :
    (∑ i : Fin (12 + 96) × Fin 128, cW i = 24192 ∧ ∑ i : Fin (12 + 96) × Fin 128, cW i ^ 2 = 44928) ∧
    (∑ i : Fin (8 + 56) × Fin 128, cW i = 14336 ∧ ∑ i : Fin (8 + 56) × Fin 128, cW i ^ 2 = 26624) ∧
    (∑ i : Fin (7 + 56) × Fin 128, cW i = 14112 ∧ ∑ i : Fin (7 + 56) × Fin 128, cW i ^ 2 = 26208) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (first | rw [cW_sum] | rw [cW_sq_sum]) <;> norm_num

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.pc_gram
#print axioms AkitaOffset.C1.pc_gram_phys
#print axioms AkitaOffset.C1.pack_sq_sum
#print axioms AkitaOffset.C1.packT_sq_sum
#print axioms AkitaOffset.C1.wLog_sum
#print axioms AkitaOffset.C1.wLog_sq_sum
#print axioms AkitaOffset.C1.wPhys_sum
#print axioms AkitaOffset.C1.wPhys_sq_sum
#print axioms AkitaOffset.C1.energy_eq
#print axioms AkitaOffset.C1.pack128_pack
#print axioms AkitaOffset.C1.pack128_w
#print axioms AkitaOffset.C1.energy_cells
#print axioms AkitaOffset.C1.fieldZ_eq
#print axioms AkitaOffset.C1.cW_sum
#print axioms AkitaOffset.C1.cW_sq_sum
#print axioms AkitaOffset.C1.cW_mem
#print axioms AkitaOffset.C1.E4_eq
#print axioms AkitaOffset.C1.E5_eq
#print axioms AkitaOffset.C1.ET_eq
#print axioms AkitaOffset.C1.cW_sums_C1
