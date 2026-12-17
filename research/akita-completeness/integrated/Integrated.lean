import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Profile
import Endpoint
import ColexSupport
import ColumnTail
import FormalConjecturesForMathlib.Probability.FiniteMethod

open MeasureTheory ProbabilityTheory Finset Real

namespace AkitaInputs

variable {Ω Ξ α : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [mΞ : MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {prior : MeasurableSpace Ξ}

noncomputable def tableProcess (n : ℕ) (cost : ℕ → Ω → ℝ)
    (d : ∀ i, PriceTable μ (cost i)) (h : iIndepFun cost μ) : PriceProcess μ n 40 :=
  finitePrices cost (fun i => (d i).cap)
    (fun i _ => (h.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _)
      (notMem_range_self (n := i))).symm)
    (fun i _ => tableCap (d i))

theorem tableCost (n j : ℕ) (cost : ℕ → Ω → ℝ)
    (d : ∀ i, PriceTable μ (cost i)) (h : iIndepFun cost μ) :
    (tableProcess n cost d h).cumulative j = ∑ k ∈ range j, cost k := rfl

theorem tableProduct (n : ℕ) (cost : ℕ → Ω → ℝ)
    (d : ∀ i, PriceTable μ (cost i)) (h : iIndepFun cost μ) :
    (tableProcess n cost d h).cap = fun i => (d i).cap := rfl

noncomputable def exhausted (law : Ω → PMF (Option α)) (w : Ω → ℝ) (x : Ω) : ℝ :=
  retained law w x * (firstSuccess (law x) 4096 none).toReal

theorem exhaustionCost (law : Ω → PMF (Option α)) {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1001/1000) :
    (∫ x, exhausted law w x ∂μ) ≤ 1/200000000 := by
  have bound : exhausted law w ≤ fun _ => (1001/1000 : ℝ) * (1/2)^30 := by
    intro x
    unfold exhausted retained
    by_cases hx : x ∈ (exceptional law)ᶜ
    · rw [Set.indicator_of_mem hx]
      have small := tries4096 (law x) (le_of_not_gt hx)
      exact mul_le_mul (hw x).2
        (small.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)))
        ENNReal.toReal_nonneg (by norm_num)
    · rw [Set.indicator_of_notMem hx, zero_mul]
      positivity
  apply (integral_mono Integrable.of_finite (integrable_const _) bound).trans
  rw [integral_const, probReal_univ, one_smul]
  norm_num

def Overshoot (trace response residual : ℝ) : Prop :=
  ∃ w h x p m binary e : ℝ, response = max 0 (w-h) ∧ residual = p-m ∧
    h ≤ trace ∧ x ≤ 20680794 + 470000 ∧ m ≤ 1267730 ∧ binary ≤ 49152 ∧
    e ≤ x + 12/(11*1024)*w + p + binary ∧ 24900000 < e

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem clippedColumns (clip : ℕ → Set Ω) (rare : ∀ i < 512, μ.real (clip i) ≤ 1/2^42) :
    μ.real (⋃ i ∈ range 512, clip i) ≤ 512/2^42 := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range 512, (1/2^42 : ℝ) := sum_le_sum fun i hi => rare i (mem_range.mp hi)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

theorem sharedNonce {κ : Type} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (nonce : PMF κ) (attempt : κ → Option α) (reject : ℕ → Set κ)
    (covers : ∀ k, attempt k = none → ∃ i < 512, k ∈ reject i)
    (cost : ℕ → ℝ) (perColumn : ∀ i < 512, 512 * nonce.toMeasure.real (reject i) ≤ cost i) :
    512*((nonce.map attempt) none).toReal ≤ ∑ i ∈ range 512, cost i := by
  have sub : attempt ⁻¹' {none} ⊆ ⋃ i ∈ range 512, reject i := by
    intro k hk
    obtain ⟨i,hi,hk'⟩ := covers k hk
    exact Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,hk'⟩
  have mass : ((nonce.map attempt) none).toReal =
      nonce.toMeasure.real (attempt ⁻¹' {none}) := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure,
      ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  rw [mass]
  apply (mul_le_mul_of_nonneg_left ((measureReal_mono (μ := nonce.toMeasure) sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) (by norm_num : (0:ℝ) ≤ 512)).trans
  rw [mul_sum]
  exact sum_le_sum fun i hi => perColumn i (mem_range.mp hi)

theorem fromColumnTables {κ : Type} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {law : Ω → PMF (Option α)} {w : Ω → ℝ}
    {s : Finset α} {raw plane : Ω → α → ℝ}
    (p : ℕ → ColumnLimit) (digits energy : ℕ → Ω → ℝ) (hind : iIndepFun digits μ)
    (d : ∀ i, PriceTable μ (priced p digits i))
    (matchEnergy : ∀ i < 512, ∀ x, energy i x ≤ (p i).fixed + digits i x)
    (rare : ∀ i < 512, μ.real (clipped p digits i) ≤ 1/2^42)
    (nonce : PMF κ) (attempt : Ω → κ → Option α) (reject : Ω → ℕ → Set κ)
    (sampler : ∀ x, law x = nonce.map (attempt x))
    (covers : ∀ x k, attempt x k = none → ∃ i < 512, k ∈ reject x i)
    (perColumn : ∀ i < 512, ∀ x, energy i x ≤ (p i).edge →
      512 * nonce.toMeasure.real (reject x i) ≤ (p i).price (energy i x))
    (cap : (∏ i ∈ range 512, (d i).cap) ≤ exp (40*(512*(19/1000))-20))
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1001/1000)
    {trace rawVariance distance : ℝ} (bound : EnergyBudget trace rawVariance distance)
    (hr : OneDraw μ law w s raw rawVariance)
    (hp : OneDraw μ law w s plane (292/100000000))
    (response residual : Ξ → ℝ) (event : Set Ξ)
    (sub : prior ≤ mΞ) (past : StronglyMeasurable[prior] response)
    (centered : ν[residual | prior] =ᵐ[ν] 0)
    (overflowEnergy : ∀ z ∈ event, Overshoot trace (response z) (residual z))
    (variance : (∫ z, (residual z)^2 ∂ν) ≤ 161513356)
    (couple : (∫ z, (response z)^2 ∂ν) ≤ ∫ x, selected law w s raw x ∂μ)
    (retry rest bad : ℝ) (l4 : retry ≤ 3/1000000) (other : rest ≤ 1/200000000)
    (union : bad ≤ ν.real event + (∫ x, selected law w s plane x ∂μ) +
      retry + (rest + ∫ x, exhausted law w x ∂μ) + (1001/1000)*μ.real (exceptional law)) :
    1-bad ≥ 999893/1000000 := by
  have gap : ∀ z ∈ event, distance < 12/(11*1024) * response z + residual z := by
    intro z hz
    obtain ⟨u,h,x,p,m,b,e,hr',hs',hu,hx,hm,hb,he,ho⟩ := overflowEnergy z hz
    rw [hr', hs']
    exact energyGap bound u h x p m b e hu hx hm hb he ho
  have sq := endpointRisk (m := mΞ) (ν := ν) (prior := prior) response residual event sub past centered
    bound.positive gap variance
  refine jointAdmission (tableProcess 512 _ d (independentPrices p digits hind)) _
    (clippedColumns _ rare) ?_ ?_ hw bound hr hp
    (ν.real event) retry (rest + ∫ x, exhausted law w x ∂μ) bad ?_ l4 ?_ union
  · rw [tableCost]
    intro x hx
    rw [sampler, Finset.sum_apply]
    apply sharedNonce nonce (attempt x) (reject x) (covers x)
    intro i hi
    refine belowLimit (p i) (digits i x) _ _ (matchEnergy i hi x) ?_ (perColumn i hi x)
    exact fun h => hx (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi,h⟩)
  · rw [tableProduct]
    exact cap
  · exact sq.trans (add_le_add (mul_le_mul_of_nonneg_left couple (sq_nonneg _)) le_rfl)
  · linarith [exhaustionCost (μ := μ) law hw]

theorem existsInSlice {γ : Type*} (tapes slice : Finset γ) (fail : γ → ℕ)
    (sub : slice ⊆ tapes) (bound : (∑ x ∈ tapes, (fail x : ℝ)) ≤ (107/1000000)*tapes.card)
    (large : (107/1000000 : ℝ)*tapes.card < slice.card) : ∃ x ∈ slice, fail x = 0 := by
  apply FormalConjecturesForMathlib.Probability.Finset.exists_eq_zero_of_real_sum_lt_card
  exact (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Nat.cast_nonneg (fail x))).trans_lt
    (bound.trans_lt large)

#print axioms fromColumnTables
#print axioms existsInSlice

end AkitaInputs
