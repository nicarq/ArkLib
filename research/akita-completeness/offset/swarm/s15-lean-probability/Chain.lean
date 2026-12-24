import Mathlib

/-! Probability skeleton of `offset/completeness-final.md` (Theorem 8.1) and of the parts of
`offset/completeness-v2.md` it cites (Lemma 4.1, Corollary 4.3, Lemma 4.4, Lemma 5.3, Section 7),
over finite probability spaces given by nonnegative weights that sum to one.

Conditioning on a σ-algebra is modelled by a product with a kernel: `FinProb.prod P Q` draws
`a` from `P` and then `b` from `Q a`. Conditional independence of the 256 chains given `𝒢` is
`chainSpace`, where the chain coordinates are drawn independently once `g` is fixed. -/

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

end

#print axioms Chain.FinProb.Pr_exists_le
#print axioms Chain.FinProb.Pr_le_sum_of_cover
#print axioms Chain.FinProb.Pr_le_card_mul_of_cover
#print axioms Chain.FinProb.abs_Pr_sub_le_bad
#print axioms Chain.FinProb.markov
#print axioms Chain.FinProb.cantelli
#print axioms Chain.FinProb.cantelli_strict
#print axioms Chain.FinProb.Pr_pi_forall
#print axioms Chain.Pr_all_chains_fail_le
#print axioms Chain.transfer
#print axioms Chain.epsilon_bound
#print axioms Chain.epsilon_bound_256
#print axioms Chain.sel_of_first
#print axioms Chain.sel_of_none
#print axioms Chain.E_sel
#print axioms Chain.Pr_exhaust
#print axioms Chain.Pr_exhaust_le_exp
#print axioms Chain.first_admitted
#print axioms Chain.first_admitted_ratio
#print axioms Chain.first_admitted_ratio_bound
#print axioms Chain.cond_le_of_forall_masks
#print axioms Chain.first_admitted_no_ratio
#print axioms Chain.exhaustion_row
#print axioms Chain.entry_row
#print axioms Chain.entry_row_no_ratio
#print axioms Chain.range_state_row
#print axioms Chain.rows_sum
#print axioms Chain.B_pow_256_le
#print axioms Chain.B_pow_112
