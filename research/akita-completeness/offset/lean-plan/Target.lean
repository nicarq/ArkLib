import Mathlib

/-! Target statement of scope S1 for `offset/completeness-final.md` Theorem 8.1, and the final
numeric step of that theorem.

`FoldChainModel` is a PLACEHOLDER. Its fields are the objects that slice M1 of
`offset/lean-plan/PLAN.md` must define. The statements below are definitions of propositions, not
theorems, except `eps_le` and `eps_le_rpow`, which are proved here. -/

open Finset

noncomputable section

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

/-! ## The final numeric step -/

theorem exp_neg_128_le : Real.exp (-128) ≤ 1 / (2.7182818283 : ℝ) ^ 128 := by
  have h : Real.exp 1 ^ 128 = Real.exp 128 := mod_cast Real.exp_one_pow 128
  have hpow : (2.7182818283 : ℝ) ^ 128 ≤ Real.exp 128 := by
    rw [← h]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 128
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hpow

set_option exponentiation.threshold 300 in
/-- `ε(0)` is at most `1.93187 * 2^-163`. -/
theorem eps_le : B ^ 256 + epsPow + epsSamp + epsColl ≤ 1.93187 / 2 ^ 163 := by
  have h := exp_neg_128_le
  have hpow : epsPow ≤ 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hrest : (0.451487605665 : ℝ) ^ 256 + 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) +
      91652480 * (99 / 2 ^ 32) ^ 8 + 4465382391808 ^ 2 / 2 ^ 257 ≤ 1.93187 / 2 ^ 163 := by
    norm_num
  unfold B epsSamp epsColl
  linarith

theorem const_pow_le : (1.93187 : ℝ) ^ 100 ≤ 2 ^ 95 := by norm_num

/-- **`ε(0) ≤ 2^-162.05`**, the headline figure of Theorem 8.1 at the count of Lemma 1.2(c). -/
theorem eps_le_rpow : B ^ 256 + epsPow + epsSamp + epsColl ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100) := by
  refine eps_le.trans ?_
  have h1 : (1.93187 : ℝ) ≤ (2 : ℝ) ^ ((95 : ℝ) / 100) := by
    have h := Real.rpow_le_rpow (by positivity) const_pow_le (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    calc (1.93187 : ℝ) = 193187 / 100000 := by norm_num
      _ ≤ (2 : ℝ) ^ ((19 : ℝ) / 20) := h
      _ = (2 : ℝ) ^ ((95 : ℝ) / 100) := by norm_num
  have h2 : (2 : ℝ) ^ (-(16205 : ℝ) / 100) = (2 : ℝ) ^ ((95 : ℝ) / 100) / 2 ^ 163 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    norm_num
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (by positivity)

end AkitaOffset

#print axioms AkitaOffset.eps_le
#print axioms AkitaOffset.eps_le_rpow
