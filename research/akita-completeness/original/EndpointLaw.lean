import OutputLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

abbrev Endpoint := Fin 26 → Fin 4 → Word
abbrev FreshDraw := Tape × Points × Attempt 0 × Attempt 1 × Attempt 2

structure BeforeOpening where
  setup : Tape
  input : Vector
  mask : Mask

def beforeOpening (f : Coefficients) (r : Query) (d : FreshDraw) :
    Option BeforeOpening := do
  let m₀ ← trial (native f) d.2.2.1
  let x₁ := next d.1 (level 0) (extend r) (native f) m₀
  let m₁ ← trial x₁ d.2.2.2.1
  let x₂ := next d.1 (level 1) (extend (d.2.1 0)) x₁ m₁
  let m₂ ← trial x₂ d.2.2.2.2
  some ⟨d.1, x₂, m₂⟩

def BeforeOpening.output (b : BeforeOpening) (p : Endpoint) : Vector :=
  next b.setup (level 2) (extend p) b.input b.mask

def miss (P : Vector → Prop) (x : Vector) : ℝ := if P x then 0 else 1

def exchangeEndpoint (d : FreshDraw × Endpoint) : FreshDraw × Endpoint :=
  ((d.1.1, Function.update d.1.2.1 1 d.2, d.1.2.2), d.1.2.1 1)

theorem exchangeEndpoint_twice : Function.Involutive exchangeEndpoint := by
  intro d
  simp [exchangeEndpoint, Function.update_idem]

def beforeMiss (f : Coefficients) (r : Query) (P : Vector → Prop)
    (d : FreshDraw) (p : Endpoint) : ℝ :=
  paid (fun b : BeforeOpening => miss P (b.output p)) (beforeOpening f r d)

theorem firstThree_miss (f : Coefficients) (r : Query) (P : Vector → Prop) :
    firstThree f r (outsideTest P) = mean fun d : FreshDraw => beforeMiss f r P d (d.2.1 1) := by
  rw [fresh_integral]
  simp only [FreshDraw, mean_prod_left]
  refine congrArg (@mean Tape _) (funext fun u => ?_)
  refine congrArg (@mean Points _) (funext fun p => ?_)
  unfold freshStep
  refine congrArg (@mean (Attempt 0) _) (funext fun a => ?_)
  unfold beforeMiss beforeOpening
  have hp₀ : point r p 0 = extend r := rfl
  have hp₁ : point r p 1 = extend (p 0) := rfl
  have hp₂ : point r p 2 = extend (p 1) := rfl
  simp only [hp₀, hp₁, hp₂]
  cases h₀ : trial (native f) a with
  | none => simp [paid, mean_const]
  | some m₀ =>
    simp only [paid, Option.bind_eq_bind, Option.bind_some]
    refine congrArg (@mean (Attempt 1) _) (funext fun b => ?_)
    cases h₁ : trial (next u (level 0) (extend r) (native f) m₀) b with
    | none => simp [mean_const]
    | some m₁ =>
      simp only [Option.bind_some]
      refine congrArg (@mean (Attempt 2) _) (funext fun c => ?_)
      cases trial (next u (level 1) (extend (p 0))
        (next u (level 0) (extend r) (native f) m₀) m₁) c <;> rfl

theorem conditional_endpoint (f : Coefficients) (r : Query) (P : Vector → Prop) :
    firstThree f r (outsideTest P) =
      mean fun d : FreshDraw => mean fun p : Endpoint => beforeMiss f r P d p := by
  rw [firstThree_miss]
  have h := mean_reindex exchangeEndpoint_twice.toPerm
    (fun z : FreshDraw × Endpoint => beforeMiss f r P z.1 (z.1.2.1 1))
  rw [mean_prod_left, mean_prod_left (α := FreshDraw) (β := Endpoint)] at h
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  simp only [mean_const] at h
  rw [h]
  refine congrArg (@mean FreshDraw _) (funext fun d => ?_)
  refine congrArg (@mean Endpoint _) (funext fun p => ?_)
  change beforeMiss f r P (exchangeEndpoint (d,p)).1 ((exchangeEndpoint (d,p)).1.2.1 1) = _
  simp [exchangeEndpoint, beforeMiss, beforeOpening]


def flag (A : Prop) : ℝ := if A then 1 else 0

def priorEvent (f : Coefficients) (r : Query) (A : BeforeOpening → Prop) (d : FreshDraw) : ℝ :=
  paid (fun b => flag (A b)) (beforeOpening f r d)

def priorMass (f : Coefficients) (r : Query) (A : BeforeOpening → Prop) :=
  mean (priorEvent f r A)

theorem flag_nonneg (A : Prop) : 0 ≤ flag A := by
  unfold flag
  split <;> norm_num

theorem miss_le_one (P : Vector → Prop) (x : Vector) : miss P x ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem mean_miss_le (P : Vector → Prop) (b : BeforeOpening)
    (A B : Endpoint → Prop)
    (h : ∀ p, ¬A p → ¬B p → P (b.output p)) :
    (mean fun p => miss P (b.output p)) ≤
      (mean fun p => flag (A p)) + mean fun p => flag (B p) := by
  rw [← mean_add]
  apply mean_mono
  intro p
  by_cases ha : A p
  · exact (miss_le_one _ _).trans ((show 1 = flag (A p) by simp [flag, ha]).le.trans
      (le_add_of_nonneg_right (flag_nonneg _)))
  by_cases hb : B p
  · exact (miss_le_one _ _).trans ((show 1 = flag (B p) by simp [flag, hb]).le.trans
      (le_add_of_nonneg_left (flag_nonneg _)))
  simp [flag, ha, hb, miss, h p ha hb]


structure OpeningTests where
  irregular : BeforeOpening → Prop
  ordinaryMiss : BeforeOpening → Prop
  cappedMiss : BeforeOpening → Prop
  critical : BeforeOpening → Endpoint → Prop
  excess : BeforeOpening → Endpoint → Prop

def OpeningTests.valid (s : OpeningTests) (P : Vector → Prop) (b : BeforeOpening) : Prop :=
  (¬s.cappedMiss b → ∀ p, P (b.output p)) ∧
  (¬s.irregular b → ¬s.ordinaryMiss b →
    (mean fun p => flag (s.critical b p)) ≤ 1 / 2 ^ 116 ∧
    (mean fun p => flag (s.excess b p)) ≤ 1 / 2 ^ 146 ∧
    (∀ p, ¬s.critical b p → ¬s.excess b p → P (b.output p)))

theorem OpeningTests.pointwise (s : OpeningTests) (P : Vector → Prop) (b : BeforeOpening)
    (hv : s.valid P b) :
    (mean fun p => miss P (b.output p)) ≤
      flag (s.irregular b) + flag (s.ordinaryMiss b) +
        (1 / 2 ^ 116) * flag (s.cappedMiss b) + 1 / 2 ^ 146 := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  have hu : (mean fun p => miss P (b.output p)) ≤ 1 := by
    rw [← mean_const (α := Endpoint) (1 : ℝ)]
    exact mean_mono fun _ => miss_le_one _ _
  have hi := flag_nonneg (s.irregular b)
  have ho := flag_nonneg (s.ordinaryMiss b)
  have hc := flag_nonneg (s.cappedMiss b)
  by_cases i : s.irregular b
  · rw [show flag (s.irregular b) = 1 by simp [flag, i]]
    linarith only [hu, ho, hc]
  by_cases o : s.ordinaryMiss b
  · rw [show flag (s.ordinaryMiss b) = 1 by simp [flag, o]]
    linarith only [hu, hi, hc]
  by_cases c : s.cappedMiss b
  · obtain ⟨ha, hb, h⟩ := hv.2 i o
    have hle := (mean_miss_le P b _ _ h).trans (add_le_add ha hb)
    rw [show flag (s.cappedMiss b) = 1 by simp [flag, c]]
    linarith only [hle, hi, ho]
  · have hpass := hv.1 c
    simp [miss, hpass, mean_const, flag, i, o, c]

theorem OpeningTests.price (s : OpeningTests) (f : Coefficients) (r : Query) (P : Vector → Prop)
    (hv : ∀ d b, beforeOpening f r d = some b → s.valid P b) :
    firstThree f r (outsideTest P) ≤
      priorMass f r s.irregular + priorMass f r s.ordinaryMiss +
        (1 / 2 ^ 116) * priorMass f r s.cappedMiss + 1 / 2 ^ 146 := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  let : Nonempty FreshDraw := ⟨(fun _ => ⟨0, by decide⟩, fun _ _ _ => ⟨0, by decide⟩,
    fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)⟩
  unfold priorMass
  rw [conditional_endpoint, ← mean_const (α := FreshDraw) (1 / 2 ^ 146 : ℝ),
    ← mean_scale, ← mean_add, ← mean_add, ← mean_add]
  apply mean_mono
  intro d
  unfold beforeMiss priorEvent
  cases ht : beforeOpening f r d with
  | none => norm_num [paid, mean_const]
  | some b => exact s.pointwise P b (hv d b ht)

theorem third_before_opening (f : Coefficients) (r : Query) (P : Vector → Prop)
    (s : OpeningTests)
    (covered : outputMean f r 3 (insideFailure P) ≤ 1 / 2 ^ 143)
    (hv : ∀ d b, beforeOpening f r d = some b → s.valid P b)
    (irregular : priorMass f r s.irregular ≤ 1 / 2 ^ 319)
    (ordinary : priorMass f r s.ordinaryMiss ≤ 0.85 / 2 ^ 136)
    (capped : priorMass f r s.cappedMiss ≤ 1 / 2 ^ 23) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_of_fresh_output f r P covered
  apply (s.price f r P hv).trans
  apply (add_le_add (add_le_add (add_le_add irregular ordinary)
    (mul_le_mul_of_nonneg_left capped (by positivity))) (le_refl _)).trans
  rw [show (319 : ℕ) = 160 + 159 by decide, pow_add]
  norm_num

def jointMiss (f : Coefficients) (r : Query) (P : Vector → Prop)
    (A : BeforeOpening → Prop) :=
  mean fun d : FreshDraw => mean fun p : Endpoint =>
    paid (fun b : BeforeOpening => if A b then miss P (b.output p) else 0)
      (beforeOpening f r d)

theorem firstThree_le_prior_add_joint (f : Coefficients) (r : Query) (P : Vector → Prop)
    (A : BeforeOpening → Prop) :
    firstThree f r (outsideTest P) ≤
      priorMass f r (fun b => ¬A b) + jointMiss f r P A := by
  let : Nonempty Endpoint := ⟨fun _ _ => ⟨0, by decide⟩⟩
  unfold priorMass jointMiss
  rw [conditional_endpoint, ← mean_add]
  apply mean_mono
  intro d
  unfold beforeMiss priorEvent
  cases beforeOpening f r d with
  | none => simp [paid, mean_const]
  | some b =>
    by_cases h : A b
    · simp [paid, flag, h]
    simp only [paid, h, not_false_eq_true, flag, ite_true, ite_false, mean_const, add_zero]
    rw [← mean_const (α := Endpoint) (1 : ℝ)]
    exact mean_mono fun _ => miss_le_one _ _

theorem third_of_prepoint (f : Coefficients) (r : Query) (P : Vector → Prop)
    (A : BeforeOpening → Prop)
    (covered : outputMean f r 3 (insideFailure P) ≤ 1 / 2 ^ 143)
    (ordinary : priorMass f r (fun b => ¬A b) ≤ 0.967 / 2 ^ 136)
    (opening : jointMiss f r P A ≤ 1 / 2 ^ 142 + 1 / 2 ^ 150) :
    exceptional f r 3 ≤ 1 / 2 ^ 136 := by
  apply third_of_fresh_output f r P covered
  apply (firstThree_le_prior_add_joint f r P A).trans
  apply (add_le_add ordinary opening).trans
  norm_num

end AkitaOriginal.Stock
