import Mathlib

/-! The two top rows and the binary row of the L3 range bound: `offset/hr.md` Section 3,
Lemmas 3.1, 3.4 and 3.5, with the values `Ψ(h)` and `Bin_k(h)` of `offset/hr/params.txt` at
`h = 0.043, 0.046, 0.047`.

Main statements: `top_rows_bound` (Lemma 3.4 with the numbers), `top_rows_mgf` (Lemma 3.4 for
every `h`), `binary_row_bound` and `binary_row_mgf` (Lemma 3.5), `low_digits_unbiased`
(Lemma 3.1), `esym_le` (Maclaurin's inequality) and `rademacher_quadratic_mgf` (the Gaussian
step).

Where this file departs from the written proof of hr.md Lemma 3.4, with the same `Ψ`:
* Step 4 is proved in the trace form directly. Jensen's inequality over the rows of `B`, weighted
  by their squared norms, reduces `E exp (θ ‖Bε‖²)` to one Rademacher sum, and a one-dimensional
  Gaussian integral bounds that by `(1 - 2θ tr BᵀB)^(-1/2)`. The determinant form and the
  inequality `Π (1 - a_j) ≥ 1 - Σ a_j` are not used.
* `(1 - x)^(-1/2) ≤ r` is checked as `1 ≤ r² (1 - x)`, not through the series of `-log (1 - x) / 2`.

The support law is the uniform law on the union of the 30 colex cylinders `cyls`. That this is
the law of the first `2^98` colex ranks is `range.md` H1, outside this file. The L2 supports are
arbitrary sets of at most 31 positions. -/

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

#print axioms TopRows.esym_le
#print axioms TopRows.rademacher_quadratic_mgf
#print axioms TopRows.top_digit_mgf
#print axioms TopRows.mask_row_mgf
#print axioms TopRows.top_rows_mgf
#print axioms TopRows.cert_43
#print axioms TopRows.cert_46
#print axioms TopRows.cert_47
#print axioms TopRows.Psi_le_of_cert
#print axioms TopRows.suppE_one
#print axioms TopRows.pack128
#print axioms TopRows.top_rows_bound
#print axioms TopRows.sum_lowPart
#print axioms TopRows.low_digits_unbiased
#print axioms TopRows.bounded_row_mgf
#print axioms TopRows.binary_row_mgf
#print axioms TopRows.binCert_43
#print axioms TopRows.binCert_46
#print axioms TopRows.binCert_47
#print axioms TopRows.binary_row_bound
